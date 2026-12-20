import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSUOddHigherOriginal
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSUOddHigherLineRoots
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSUOddHigherGeometricRoots

/-! Identification of the antidiagonal radical center with a full root at a geometric line. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple.PSUOddHigher

open Matrix Module
open CFSG.ClassicalGroups.UnitaryFlag CFSG.LocalAnalysis.ComponentInitial
open CFSG.LinearGroups
open CFSG.LocalAnalysis.ComponentInitial.UnitaryHigher
open CFSG.LieType.BorelTits CFSG.LieType.Universal.Unitary CFSG.LieType.Steinberg
open CFSG.LieType.Universal.Unitary.SUExtras
open CFSG.LieType.Steinberg.CentralExt.SUOddFieldThree
open scoped MatrixGroups Pointwise
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

variable {F : Type} [Field F] [Finite F] {p f m r ε : ℕ} [Fact p.Prime] [CharP F p]
variable (hF : Nat.card F = (p^f)^2) (h : UnitaryFieldData p f F)
local notation "σ" => unitaryInvolution F p f
local notation "V" => (HypIndex r ε → F)
local notation "S" => SU σ (m+2)
local notation "Z" => center0 σ (unitaryInvolution_involutive hF) (m := m)

/-- Axiom's Witt matrix is an isometry from the antidiagonal model to
the ordinary Hermitian form used in the projective geometry. -/
theorem wittMatrix_isometry {n : ℕ} (P : GL (Fin n) F)
    (hP : conjTr σ (P : Matrix (Fin n) (Fin n) F) * (P : Matrix (Fin n) (Fin n) F) =
      antidiag n) (x y : Fin n → F) :
    stdHermForm h n (P.val *ᵥ x) (P.val *ᵥ y) = aform σ x y := by
  have hbar (z : F) : h.bar z = σ z := rfl
  rw [stdHermForm_eq_gramForm,gramForm_mulVec]
  have he : (((P : Matrix (Fin n) (Fin n) F).map h.bar)ᵀ) = conjTr σ P.val := by
    ext a b
    exact hbar _
  rw [he,Matrix.mul_one,hP]
  rfl

theorem wittMatrix_intertwines {n : ℕ} (P : GL (Fin n) F)
    (hP : conjTr σ (P : Matrix (Fin n) (Fin n) F) * (P : Matrix (Fin n) (Fin n) F) =
      antidiag n) (g : SU σ n) (x : Fin n → F) :
    ((((conjEquiv P hP g : SUid σ n) : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) *ᵥ
      (P.val *ᵥ x)) = P.val *ᵥ (mat σ n g *ᵥ x) := by
  rw [coe_conjEquiv,mulVec_mulVec]
  change (((P*g.val*P⁻¹)*P : GL (Fin n) F).val *ᵥ x) = _
  rw [inv_mul_cancel_right,Units.val_mul,mulVec_mulVec]
  rfl

theorem center0_action (z : Z) (x : Fin (m+2) → F) :
    mat σ (m+2) z.val *ᵥ x = x + (qc σ z.val * aform σ e0 x) • e0 := by
  rw [mat_of_mem_radical z.property.1,z.property.2,midExt_zero,eMat_mulVec,
    aform_zero_left,sub_zero,smul_zero,add_zero,aform_e0_left]

/-- An isometric coordinate change takes the entire actual center root
onto the line-root set, with the same trace-zero scalar. -/
theorem projective_root_image_of_isometry
    (T : (Fin (m+2) → F) ≃ₗ[F] V) (j : S ≃* hypSU h r ε)
    (hform : ∀ x y, hypForm h r ε (T x) (T y) = aform σ x y)
    (hact : ∀ (g : S) x, j g • T x = T (mat σ (m+2) g *ᵥ x))
    (L : hypIsotropicLines h r ε)
    (hL : (L : Submodule F V) = F ∙ T e0) :
    Set.range (fun z : Z => hypProj h r ε (j z.val)) = lineRootElements h L := by
  have hbar (x : F) : h.bar x = σ x := rfl
  have hv : (e0 : Fin (m+2) → F) ≠ 0 := by
    intro hh
    have he := congrFun hh (0 : Fin (m+2))
    simpa [e0] using he
  have hTv : T e0 ≠ 0 := fun he => hv (T.injective (he.trans T.map_zero.symm))
  have hh (z : Z) (x : V) :
      j z.val • x = x + (qc σ z.val * hypForm h r ε (T e0) x) • T e0 := by
    obtain ⟨w,rfl⟩ := T.surjective x
    rw [hact,center0_action hF,map_add,map_smul,hform]
  apply Set.Subset.antisymm
  · rintro _ ⟨z,rfl⟩
    exact ⟨j z.val,T e0,qc σ z.val,hTv,hL,(h.mem_traceZero).mpr (by
      rw [UnitaryFieldData.trace,hbar]
      exact trace_qc_of_mem_center0 z.property),hh z,rfl⟩
  · rintro _ ⟨g,v,c,hv₀,hLv,hc,hg,rfl⟩
    have hvs : v ∈ F ∙ T e0 :=
      (hLv.symm.trans hL) ▸ Submodule.mem_span_singleton_self v
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hvs
    let t := c * h.bar a * a
    have ht : t ∈ traceZero σ := by
      have hc₀ : c+σ c=0 := (h.mem_traceZero).mp hc
      rw [mem_traceZero]
      change c*h.bar a*a+σ (c*h.bar a*a)=0
      rw [hbar,map_mul,map_mul,unitaryInvolution_involutive hF]
      linear_combination (σ a*a)*hc₀
    let z : Z := (rootCoordinate (unitaryInvolution_involutive hF)).symm
      (Multiplicative.ofAdd ⟨t,ht⟩)
    have hz : qc σ z.val = t := by
      rw [← rootCoordinate_apply (unitaryInvolution_involutive hF) z]
      simp [z]
    have he : j z.val = g := by
      apply hypSU_eq_of_vector_action h
      intro x
      rw [hh z,hg,hz,LinearMap.map_smulₛₗ,LinearMap.smul_apply,smul_eq_mul,smul_smul]
      congr 2
      dsimp [t]
      ring
    exact ⟨z,congrArg (hypProj h r ε) he⟩

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple.PSUOddHigher
