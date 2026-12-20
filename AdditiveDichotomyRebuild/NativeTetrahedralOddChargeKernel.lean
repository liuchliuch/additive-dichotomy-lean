import AdditiveDichotomyRebuild.NativeTetrahedralOddChargeRepresentation
import AdditiveDichotomyRebuild.NativeWeilSectorSubdirectGraph

/-! The three cubic charges exhaust the faithful odd logical action.
Their simultaneous projective kernel is central in the physical source. -/
namespace AdditiveDichotomyRebuild.NativeTetrahedral

open GateSemantics ProjectiveTower NativeParityTranspositionTrace
open NativeCanonicalWeilCenter NativeWeilSectorSubdirectGraph NativeWeilFusionCapacity
open Representation Module CFSG.RankThreeCoreUniqueness.Helpers

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

private theorem cubic_roots_sum (w : ℂ) (hw : IsPrimitiveRoot w 3) :
    (1+w+w^2=0) ∧ (1+w^2+(w^2)^2=0) := by
  have hw1 : w≠1 := by
    intro h
    have he := hw.pow_inj (i:=0) (j:=1) (by decide) (by decide) (by simp [h])
    omega
  have h₀ : (w-1)*(1+w+w^2)=0 := by linear_combination hw.pow_eq_one
  have h₁ := (mul_eq_zero.mp h₀).resolve_left (sub_ne_zero.mpr hw1)
  have h₄ : (w^2)^2=w := by
    rw [←pow_mul,show 2*2=3+1 by decide,pow_succ,hw.pow_eq_one,one_mul]
  refine ⟨h₁,?_⟩
  rw [h₄,add_right_comm]
  exact h₁

theorem cubicProjection_sum_primitive {V : Type*} [AddCommGroup V] [Module ℂ V]
    (T : Module.End ℂ V) (w : ℂ) (hw : IsPrimitiveRoot w 3) :
    cubicProjection T 1+cubicProjection T w+cubicProjection T (w^2)=1 := by
  let p := cubicProjection T
  obtain ⟨hs₁,hs₂⟩ := cubic_roots_sum w hw
  calc
    _ = (3:ℂ)⁻¹ • ((1+1+1 : Module.End ℂ V) +
        (1+w^2+(w^2)^2) • T + (1+w+w^2) • T^2) := by
      simp only [p,cubicProjection,one_pow,one_smul,smul_add,add_smul]
      abel
    _ = _ := by
      rw [hs₁,hs₂,zero_smul,zero_smul,add_zero,add_zero]
      rw [show (1+1+1 : Module.End ℂ V) = (3:ℂ) • (1 : Module.End ℂ V) by
        rw [show (3:ℂ)=1+1+1 by norm_num,add_smul,add_smul,one_smul]]
      rw [smul_smul,inv_mul_cancel₀ (by norm_num : (3:ℂ)≠0),one_smul]

theorem oddLogicalCubic_euclidean_cube {n : ℕ} (hn : Odd n) :
    (Matrix.toEuclideanLin (oddLogicalCubic hn))^3=1 := by
  have he := congrArg (fun B : OddLogicalMatrix n => B.toEuclideanLin) (oddLogicalCubic_cube hn)
  simpa only [Matrix.toEuclideanLin,Matrix.toLpLin_pow,Matrix.toLpLin_one,
    Module.End.one_eq_id] using he

/-- The three genuine charge inclusions have spanning image. -/
theorem oddLogicalChargeEvaluation_span (G : GateLibrary) {n : ℕ} (hn : Odd n)
    (hG : ∀ g, Fixed (G.matrix g)) (w : ℂ) (hw : IsPrimitiveRoot w 3) :
    Submodule.span ℂ (⋃ j : Fin 3, Set.range (oddLogicalChargeEvaluation G hn hG (w^j.val))) = ⊤ := by
  let V := EuclideanSpace ℂ (parityLabels n 0)
  let P := Submodule.span ℂ (⋃ j : Fin 3, Set.range (oddLogicalChargeEvaluation G hn hG (w^j.val)))
  let T : Module.End ℂ V := Matrix.toEuclideanLin (oddLogicalCubic hn)
  let p (ζ : ℂ) := cubicProjection T ζ
  have h₀ := oddLogicalCubic_euclidean_cube hn
  have hw2 : (w^2)^3=1 := by rw [pow_right_comm,hw.pow_eq_one,one_pow]
  have hs := cubicProjection_sum_primitive T w hw
  have hv (x : V) (j : Fin 3) : p (w^j.val) x ∈ P := by
    apply Submodule.subset_span
    apply Set.mem_iUnion.mpr
    refine ⟨j,?_⟩
    rw [range_oddLogicalChargeEvaluation]
    apply (cubicProjection_isProj T (w^j.val) h₀ ?_).map_mem
    rw [pow_right_comm,hw.pow_eq_one,one_pow]
  apply top_unique
  intro x _
  change x ∈ P
  have h := congrArg (fun f : Module.End ℂ V => f x) hs
  change p 1 x+p w x+p (w^2) x=x at h
  rw [←h]
  exact P.add_mem (P.add_mem (by simpa using hv x 0) (by simpa using hv x 1)) (hv x 2)

/-- The common projective kernel on the three actual local charges
consists of central elements of the original width group. -/
theorem oddCharge_projective_kernel_central (G : GateLibrary) {n : ℕ} (hn : Odd n)
    (hG : ∀ g, Fixed (G.matrix g)) (w : ℂ) (hw : IsPrimitiveRoot w 3)
    (a : widthGroup G n)
    (ha : ∀ j : Fin 3, NativeWeilFusionCapacity.projectivize
      (MultiplicityBellForms.representation (oddLogicalActualChargeUnitary G hn hG (w^j.val))) a = 1) :
    a ∈ Subgroup.center (widthGroup G n) :=
  central_of_projectively_scalar_on_spanning_slices
    (I := Fin 3)
    (V := fun j : Fin 3 => Fin (Module.finrank ℂ (oddLogicalChargeSpace hn (w^j.val))) → ℂ)
    (oddLogicalEuclideanAction G n hG)
    (oddLogicalEuclideanAction_injective G hn hG)
    (fun j => MultiplicityBellForms.representation (oddLogicalActualChargeUnitary G hn hG (w^j.val)))
    (fun j => oddLogicalChargeEvaluation G hn hG (w^j.val))
    (oddLogicalChargeEvaluation_span G hn hG w hw) a ha

theorem oddCharge_terminal_projective_kernel_central (G : GateLibrary) {n : ℕ} (hn : Odd n)
    (hG : ∀ g, Fixed (G.matrix g)) (w : ℂ) (hw : IsPrimitiveRoot w 3)
    (a : perfectResidual (widthGroup G n))
    (ha : ∀ j : Fin 3, NativeWeilFusionCapacity.projectivize
      (MultiplicityBellForms.representation (oddLogicalActualChargeUnitary G hn hG (w^j.val))) a.val = 1) :
    a ∈ Subgroup.center (perfectResidual (widthGroup G n)) := by
  have hz := oddCharge_projective_kernel_central G hn hG w hw a.val ha
  exact Subgroup.mem_center_iff.mpr fun b => Subtype.ext (Subgroup.mem_center_iff.mp hz b.val)

end
end AdditiveDichotomyRebuild.NativeTetrahedral
