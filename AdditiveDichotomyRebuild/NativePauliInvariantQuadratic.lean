import AdditiveDichotomyRebuild.NativeParityActualRankThree
import AdditiveDichotomyRebuild.NativeParityLabelIrreducibility
import AdditiveDichotomyRebuild.NativeMultiplicityMoments
import AdditiveDichotomyRebuild.NativePauliBilinearAdjointTrace

/-! The binary commutator form refines canonically when the actual
operators are bilinear similitudes. -/
namespace AdditiveDichotomyRebuild.NativeParitySubdirect

open NativeBinaryGLCocycle NativeParityOrthogonalGraph NativeExtraspecialOperatorBasis
open NativeExtraspecialPauliFrameProjective NativeExtraspecialPauliFrameBilinear
open NativeSymplecticPauliNormalization
open NativePauliNormalizerTrace QuadraticMap
open CFSG.HardMathSupport.Timmesfeld.OrthogonalGeneration (zero_or_one_zmod)
open CFSG.ClassicalGroups.Orthogonal CFSG.HardMathSupport.Timmesfeld.OrthogonalGeneration
open CFSG.LocalAnalysis.GLTheoremB NativeMultiplicityMoments Representation
open scoped BigOperators

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 250000
set_option linter.unusedSectionVars false

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]

private theorem unitary_toUnits_val (V : Matrix.unitaryGroup ι ℂ) :
    (Unitary.toUnits V : MatUnit ι).val = V.val := rfl

private def pullback (A B : Mat ι) : Mat ι := A.transpose * B * A

private theorem pullback_mul (A C B : Mat ι) :
    pullback (A*C) B = pullback C (pullback A B) := by
  simp only [pullback, Matrix.transpose_mul, mul_assoc]

private theorem pullback_smul (A B : Mat ι) (c : ℂ) :
    pullback (c • A) B = (c*c) • pullback A B := by
  simp only [pullback, Matrix.transpose_smul, smul_mul_assoc, mul_smul_comm, smul_smul]

private theorem pullback_form_smul (A B : Mat ι) (c : ℂ) :
    pullback A (c • B) = c • pullback A B := by
  simp only [pullback, mul_smul_comm, smul_mul_assoc]

private theorem pullback_one (B : Mat ι) : pullback (1 : Mat ι) B = B := by
  simp [pullback]

private theorem pullback_conjugate_similitude (U : MatUnit ι) (A B : Mat ι) (c d : ℂ)
    (hU : pullback (U : Mat ι) B = c • B)
    (hA : pullback A B = d • B) :
    pullback ((U : Mat ι) * A * (U⁻¹ : MatUnit ι).val) B = d • B := by
  have he : pullback (U⁻¹ : MatUnit ι).val (pullback (U : Mat ι) B) = B := by
    rw [← pullback_mul, U.mul_inv, pullback_one]
  rw [pullback_mul, pullback_mul, hU, pullback_form_smul, hA, smul_comm c d,
    pullback_form_smul, ← hU, he]

variable {P : Type} [CommGroup P] [Fintype P] [DecidableEq P]
variable [Fact (∀ p : P, p * p = 1)]

/-- The same projective image of bilinear similitudes determines a
quadratic refinement of the actual binary Pauli form. -/
theorem exists_invariant_pauli_refinement {Γ : Type} [Group Γ]
    (s : System P ι) (u : Γ →* MatUnit ι) (a : Γ →* MulAut P)
    (ha : ∀ g, RealizesAction s (u g) (a g))
    (hs : ∀ p, ∃ g, project (u g) = labelProjective s p)
    (B₀ : MatUnit ι)
    (hU : ∀ g, ∃ c : ℂ, FiniteMoment.PreservesBilinearFormUpToScalar B₀.val (u g : Mat ι) c) :
    ∃ Q : QuadraticForm (ZMod 2) (Additive P),
      polarBilin Q = form s ∧
      (∀ g p, Q (Additive.ofMul (a g p)) = Q (Additive.ofMul p)) ∧
      LinearMap.trace ℂ (Mat ι) (bilinearAdjoint B₀) = ∑ p : P, sign (Q (Additive.ofMul p)) := by
  let B := B₀.val
  have hB : B ≠ 0 := Units.ne_zero B₀
  obtain ⟨R,hR,hproj,hcomm⟩ := exists_involution_representatives s
    (Fact.out : ∀ p : P, p * p = 1)
  have hscalar {c d : ℂ} (h : c • B = d • B) : c = d :=
    FormMultiplierCharacter.scalar_smul_injective hB h
  have hsim (p : P) : ∃ c : ℂ, pullback (R p).val B = c • B := by
    obtain ⟨g,hg⟩ := hs p
    obtain ⟨d,hd⟩ := hU g
    have hp : project (Unitary.toUnits (R p)) = project (u g) :=
      (hproj p).trans hg.symm
    obtain ⟨t,ht⟩ := (project_eq_iff _ _).mp hp
    have ht' : (R p).val = (t : ℂ) • (u g : Mat ι) := by
      simpa only [Units.val_mul,unitary_toUnits_val, scalarHom_val, smul_mul_assoc, one_mul] using
        congrArg (fun V : MatUnit ι => (V : Mat ι)) ht
    exact ⟨(t : ℂ) * t * d, by rw [ht',pullback_smul,show pullback (u g : Mat ι) B = d • B from hd.2,smul_smul]⟩
  choose c hc using hsim
  have hc₂ (p : P) : c p * c p = 1 := by
    apply hscalar
    calc
      (c p * c p) • B = pullback (R p).val (pullback (R p).val B) := by
        rw [hc p,pullback_form_smul,hc p,smul_smul]
      _ = pullback ((R p).val * (R p).val) B := (pullback_mul _ _ _).symm
      _ = (1 : ℂ) • B := by rw [hR p,pullback_one,one_smul]
  let q : Additive P → ZMod 2 := fun p => if c p.toMul = 1 then 0 else 1
  have hq (p : P) : sign (q (Additive.ofMul p)) = c p := by
    rcases mul_self_eq_one_iff.mp (hc₂ p) with h | h
    · simp [q,h]
    · norm_num [q,h]
  have hsquare_phase {X Y : Mat ι} {t e : ℂ}
      (h : X = t • Y) (hX : X * X = e • (1 : Mat ι)) (hY : Y * Y = 1) :
      t*t = e := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    have he := congrArg (fun M : Mat ι => M i i) (hX.symm.trans (show X * X = (t*t) • 1 from by
      rw [h,smul_mul_assoc,mul_smul_comm,hY,smul_smul]))
    simpa using he.symm
  have hmul (p r : P) : q (Additive.ofMul (p*r)) =
      q (Additive.ofMul p) + q (Additive.ofMul r) + binaryValue s r p := by
    have hpr : project (Unitary.toUnits (R p) * Unitary.toUnits (R r)) =
        project (Unitary.toUnits (R (p*r))) := by
      rw [map_mul,hproj,hproj,hproj]
      exact (project_representative_mul s p r).symm
    obtain ⟨t,ht⟩ := (project_eq_iff _ _).mp hpr
    have he : (R p).val * (R r).val = (t : ℂ) • (R (p*r)).val := by
      simpa only [Units.val_mul,unitary_toUnits_val,scalarHom_val,smul_mul_assoc,one_mul] using
        congrArg (fun V : MatUnit ι => (V : Mat ι)) ht
    have hsq : ((R p).val * (R r).val) * ((R p).val * (R r).val) =
        (s.pairing r p : ℂ) • (1 : Mat ι) := by
      calc
        _ = ((s.pairing r p : ℂ) • ((R r).val * (R p).val)) *
            ((R p).val * (R r).val) :=
          congrArg (fun M : Mat ι => M * ((R p).val * (R r).val)) (hcomm p r)
        _ = (s.pairing r p : ℂ) • ((R r).val * ((R p).val * (R p).val) * (R r).val) := by
          simp only [smul_mul_assoc,mul_assoc]
        _ = _ := by rw [hR p,mul_one,hR r]
    have ht₂ := hsquare_phase he hsq (hR (p*r))
    have hf : c p * c r = (s.pairing r p : ℂ) * c (p*r) := by
      apply hscalar
      calc
        _ = pullback ((R p).val * (R r).val) B := by
          rw [pullback_mul,hc,pullback_form_smul,hc,smul_smul]
        _ = _ := by rw [he,pullback_smul,hc,smul_smul,ht₂]
    have hσ : (s.pairing r p : ℂ) * (s.pairing r p : ℂ) = 1 :=
      congrArg (fun t : ℂˣ => (t : ℂ)) (pairing_square s Fact.out r p)
    apply sign_injective
    simp only [sign_add,hq,sign_binaryValue]
    rw [hf,mul_right_comm (s.pairing r p : ℂ) (c (p*r)),hσ,one_mul]
  have hpolar (x y : Additive P) : polar q x y = form s x y := by
    have h := hmul y.toMul x.toMul
    change q (y+x) = q y + q x + form s x y at h
    rw [add_comm y x,add_comm (q y) (q x)] at h
    simp only [polar,h]
    abel
  have hq₀ : q 0 = 0 := by
    have h := hpolar 0 0
    simpa only [polar,zero_add,sub_self,zero_sub,map_zero,LinearMap.zero_apply,neg_eq_zero] using h
  let Q := QuadraticMap.ofPolar q
    (fun a x => by rcases zero_or_one_zmod a with rfl | rfl <;> simp [hq₀])
    (fun x y z => by simp only [hpolar,map_add,LinearMap.add_apply])
    (fun a x y => by simp only [hpolar,map_smul,LinearMap.smul_apply,smul_eq_mul])
  refine ⟨Q,LinearMap.ext₂ fun x y => ?_,(fun g p => ?_),?_⟩
  · rw [polarBilin_apply_apply]
    exact hpolar x y
  · obtain ⟨d,_,hg⟩ := hU g
    let U := u g
    let A := (R p).val
    let C := (R (a g p)).val
    have hpa : project (U * Unitary.toUnits (R p) * U⁻¹) =
        project (Unitary.toUnits (R (a g p))) := by
      simp only [map_mul,map_inv,hproj]
      simpa only [map_mul,map_inv] using ha g p
    obtain ⟨t,ht⟩ := (project_eq_iff _ _).mp hpa
    have ht' : (U : Mat ι) * A * (U⁻¹ : MatUnit ι).val = (t : ℂ) • C := by
      simpa only [Units.val_mul,unitary_toUnits_val,scalarHom_val,smul_mul_assoc,one_mul] using
        congrArg (fun V : MatUnit ι => (V : Mat ι)) ht
    have hconjsq : ((U : Mat ι) * A * (U⁻¹ : MatUnit ι).val) *
        ((U : Mat ι) * A * (U⁻¹ : MatUnit ι).val) = (1 : ℂ) • 1 := by
      calc
        _ = (U : Mat ι) * A * ((U⁻¹ : MatUnit ι).val * U.val) *
            A * (U⁻¹ : MatUnit ι).val := by simp only [mul_assoc]
        _ = U.val * (A*A) * (U⁻¹ : MatUnit ι).val := by
          rw [U.inv_mul,mul_one,mul_assoc U.val A A]
        _ = _ := by rw [show A*A = 1 from hR p,mul_one,U.mul_inv,one_smul]
    have ht₂ := hsquare_phase ht' hconjsq (hR (a g p))
    have he := pullback_conjugate_similitude U A B d (c p) hg (hc p)
    rw [ht',pullback_smul,ht₂,one_smul] at he
    change q (Additive.ofMul (a g p)) = q (Additive.ofMul p)
    apply sign_injective
    rw [hq,hq]
    exact hscalar ((hc (a g p)).symm.trans he)
  · apply bilinearAdjoint_trace_of_operatorBasis
    intro p
    change bilinearAdjoint B₀ (s.representative p : Mat ι) = sign (q (Additive.ofMul p)) • _
    rw [hq]
    have he := bilinearAdjoint_of_involution B₀ (R p).val (c p) (hR p) (hc p)
    obtain ⟨t,ht⟩ := (project_eq_iff _ _).mp (hproj p).symm
    have ht' : (s.representative p : Mat ι) = (t : ℂ) • (R p).val := by
      simpa only [Units.val_mul,unitary_toUnits_val,scalarHom_val,smul_mul_assoc,one_mul] using
        congrArg (fun U : MatUnit ι => (U : Mat ι)) ht
    rw [ht',map_smul,he,smul_comm]

end
end AdditiveDichotomyRebuild.NativeParitySubdirect
