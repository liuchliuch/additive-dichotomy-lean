import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSULineTransvection
import CFSG.LocalAnalysis.ComponentInitial.UnitaryHigherRankOneRoot

/-! All actual automorphisms of PSU over the binary base field preserve
the isotropic transvection orbit with its natural line parametrization. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open Matrix Module
open CFSG.ClassicalGroups.UnitaryFlag CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.UnitaryHigher
open CFSG.LocalAnalysis.GorensteinLyons.FourUnitary
open scoped MatrixGroups Pointwise
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {K : Type} [Field K] {r ε : ℕ}
variable {h : UnitaryFieldData 2 1 K}
local notation "V" => (HypIndex r ε → K)

private def semiVector (u : semilinearSimilitudes h r ε) (v : V) : V :=
  (u.val.left : Matrix (HypIndex r ε) (HypIndex r ε) K) *ᵥ fun x => u.val.right (v x)

private theorem semiVector_bijective (u : semilinearSimilitudes h r ε) :
    Function.Bijective (semiVector u) := by
  let c : V ≃ V := Equiv.piCongrRight fun _ => u.val.right.toEquiv
  let a := DistribMulAction.toLinearEquiv K V u.val.left
  exact (c.trans a.toEquiv).bijective

private theorem semiVector_hypForm (u : semilinearSimilitudes h r ε) (v w : V) :
    hypForm h r ε (semiVector u v) (semiVector u w) = u.val.right (hypForm h r ε v w) := by
  obtain ⟨μ, hμ0, hμ, hu⟩ := u.property
  have hμ1 : μ = 1 := by
    rw [bar_eq_sq h] at hμ
    have hz : μ*(μ-1) = 0 := by linear_combination hμ
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hμ0)
  rw [hμ1,one_smul] at hu
  change gramForm h (hypGram r ε K) _ _ = _
  unfold semiVector
  rw [gramForm_mulVec,hu]
  exact hypForm_coord (h := h) u.val.right v w

private theorem semiVector_span (u : semilinearSimilitudes h r ε)
    (L : hypIsotropicLines h r ε) (v : V)
    (hL : (L : Submodule K V) = K ∙ v) :
    (semilinearPointAction h r ε u L : Submodule K V) = K ∙ semiVector u v := by
  rw [semilinearPointAction_apply,hL,coordImage_span_singleton,gl_smul_span]
  rfl

private theorem semiVector_transvection (u : semilinearSimilitudes h r ε) (v x : V) :
    semiVector u (x + hypForm h r ε v x • v) =
      semiVector u x + hypForm h r ε (semiVector u v) (semiVector u x) • semiVector u v := by
  rw [semiVector_hypForm]
  unfold semiVector
  rw [show (fun i => u.val.right ((x + hypForm h r ε v x • v) i)) =
      (fun i => u.val.right (x i)) +
        u.val.right (hypForm h r ε v x) • (fun i => u.val.right (v i)) by
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul],
    mulVec_add,mulVec_smul]

private theorem semiVector_conj_apply (u : semilinearSimilitudes h r ε)
    (g : hypSU h r ε) (x : V) :
    ((⟨_,conj_mem_hypSU u.property g⟩ : hypSU h r ε) • semiVector u x) =
      semiVector u (g • x) := by
  let A := u.val.left
  let φ := u.val.right
  let M : Matrix (HypIndex r ε) (HypIndex r ε) K := (g : GL (HypIndex r ε) K)
  let y : V := fun i => φ (x i)
  have hc : (A⁻¹ : GL (HypIndex r ε) K).val *ᵥ (A.val *ᵥ y) = y := by
    rw [mulVec_mulVec,← Units.val_mul,inv_mul_cancel,Units.val_one,one_mulVec]
  have he : M.map φ *ᵥ y = fun i => φ ((M *ᵥ x) i) := by
    funext i
    exact ((φ : K →+* K).map_mulVec M x i).symm
  change ((A * glAut φ g.val * A⁻¹ : GL (HypIndex r ε) K).val) *ᵥ (A.val *ᵥ y) =
    A.val *ᵥ (fun i => φ ((M *ᵥ x) i))
  rw [Units.val_mul,Units.val_mul,← mulVec_mulVec,← mulVec_mulVec,hc,coe_glAut,he]

theorem hypProjectiveLineTransvection_equivariant
    (hr : 1 ≤ r) (hε : ε ≤ 1) (hn : 4 ≤ 2*r+ε)
    (α : MulAut (hypPSU h r ε)) (L : hypIsotropicLines h r ε) :
    α (hypProjectiveLineTransvection h (by omega) L) =
      hypProjectiveLineTransvection h (by omega) (linePerm h hr hε α L) := by
  obtain ⟨u,rfl⟩ := semilinearAutHom_surjective_of_admissible h hr hε (by omega) (by omega) α
  rw [linePerm_semilinearAutHom]
  unfold hypProjectiveLineTransvection
  rw [semilinearAutHom_apply]
  obtain ⟨v,hv0,hv,hvL⟩ := exists_eq_span_of_mem_hypIsotropicLines h L.property
  have hzero : semiVector u (0 : V) = 0 := by
    unfold semiVector
    simp only [Pi.zero_apply,map_zero]
    exact Matrix.mulVec_zero _
  have hw0 : semiVector u v ≠ 0 := fun hz => hv0
    ((semiVector_bijective u).injective (hz.trans hzero.symm))
  have hw : hypForm h r ε (semiVector u v) (semiVector u v) = 0 := by
    rw [semiVector_hypForm,hv,map_zero]
  have he : (⟨_,conj_mem_hypSU u.property (hypUnitaryLineTransvection h (by omega) L)⟩ : hypSU h r ε) =
      hypUnitaryLineTransvection h (by omega) (semilinearPointAction h r ε u L) := by
    apply hypUnitary_eq_of_action h
    intro y
    obtain ⟨x,rfl⟩ := (semiVector_bijective u).surjective y
    rw [semiVector_conj_apply,hypUnitaryLineTransvection_eq h (by omega) L v hv0 hv hvL,
      hypUnitaryLineTransvection_eq h (by omega) _ _ hw0 hw (semiVector_span u L v hvL),
      hypUnitaryVectorTransvection_action,hypUnitaryVectorTransvection_action,semiVector_transvection]
  rw [he]

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
