import AdditiveDichotomyRebuild.GateSemantics
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute

/-! An ordinary complex equivalence of simultaneous unitary actions can
be chosen unitary, including when a fixed collective operator is among
the actions. -/
namespace AdditiveDichotomyRebuild.NativeCyclicChargeNormalizer

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

noncomputable section

private theorem star_unit_eq_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : (Matrix ι ι ℂ)ˣ) (hU : GateSemantics.IsUnitary U.val) :
    star U = U⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  apply Units.ext
  exact hU.1

/-- Preserve every intertwining identity while unitarizing an invertible
complex intertwiner. The index may include symmetry operators in addition
to the elements of a group representation. -/
theorem exists_unitary_intertwiner {ι I : Type*} [Fintype ι] [DecidableEq ι]
    (U V : I → (Matrix ι ι ℂ)ˣ)
    (hU : ∀ i, GateSemantics.IsUnitary (U i).val)
    (hV : ∀ i, GateSemantics.IsUnitary (V i).val)
    (A : (Matrix ι ι ℂ)ˣ)
    (hA : ∀ i, A * U i = V i * A) :
    ∃ C : (Matrix ι ι ℂ)ˣ, GateSemantics.IsUnitary C.val ∧
      ∀ i, C * U i = V i * C := by
  let H : Matrix ι ι ℂ := (star A * A).val
  have hH : 0 ≤ H := Matrix.PosSemidef.nonneg
    (Matrix.posSemidef_conjTranspose_mul_self A.val)
  let S := CFC.sqrt H
  have hS : S * S = H := CFC.sqrt_mul_sqrt_self H hH
  have hSunit : IsUnit S := by
    apply isUnit_iff_exists_and_exists.mpr
    let Hunit := star A * A
    have h₁ : H * (Hunit⁻¹).val = 1 := Hunit.val_inv
    have h₂ : (Hunit⁻¹).val * H = 1 := Hunit.inv_val
    exact ⟨⟨S * (Hunit⁻¹).val, by rwa [← mul_assoc,hS]⟩,
      ⟨(Hunit⁻¹).val * S, by rwa [mul_assoc,hS]⟩⟩
  let B := hSunit.unit
  have hBval : B.val = S := hSunit.unit_spec
  have hBstar : star B = B := by
    apply Units.ext
    change star B.val = B.val
    rw [hBval]
    exact (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg H)).star_eq
  have hGram : star A * A = B * B := by
    apply Units.ext
    change H = B.val * B.val
    rw [hBval,hS]
  let C := A * B⁻¹
  have hC : star C * C = 1 := by
    change star (A * B⁻¹) * (A * B⁻¹) = 1
    rw [star_mul,star_inv,hBstar]
    calc
      _ = B⁻¹ * ((star A * A) * B⁻¹) := by simp only [mul_assoc]
      _ = 1 := by rw [hGram,mul_inv_cancel_right,inv_mul_cancel]
  have hC' : C * star C = 1 := by
    rw [eq_inv_of_mul_eq_one_left hC,mul_inv_cancel]
  refine ⟨C,⟨congrArg Units.val hC,congrArg Units.val hC'⟩,?_⟩
  intro i
  have hAdj := congrArg star (hA i)
  rw [star_mul,star_mul,star_unit_eq_inv (U i) (hU i),star_unit_eq_inv (V i) (hV i)] at hAdj
  have hAdj' : star A * V i = U i * star A := by
    calc
      _ = U i * ((U i)⁻¹ * star A) * V i := by rw [mul_inv_cancel_left]
      _ = _ := by rw [hAdj,mul_assoc,inv_mul_cancel_right]
  have hComm : Commute (star A * A) (U i) := by
    change (star A * A) * U i = U i * (star A * A)
    rw [mul_assoc,hA i,← mul_assoc,hAdj',mul_assoc]
  have hCommV : Commute H (U i).val := congrArg Units.val hComm.eq
  have hCommS : Commute S (U i).val := hCommV.cfcₙ_nnreal NNReal.sqrt
  have hCommB : Commute B (U i) := by
    apply Units.ext
    change B.val * (U i).val = (U i).val * B.val
    rw [hBval]
    exact hCommS.eq
  change (A * B⁻¹) * U i = V i * (A * B⁻¹)
  rw [mul_assoc,hCommB.inv_left.eq,← mul_assoc,hA i,mul_assoc]

end
end AdditiveDichotomyRebuild.NativeCyclicChargeNormalizer
