import AdditiveDichotomyRebuild.NativeIsotypicUnitaryEvaluation
import Mathlib.LinearAlgebra.Matrix.Kronecker

namespace AdditiveDichotomyRebuild.NativeIsotypicUnitaryEvaluation
noncomputable section
open Representation Matrix NormalizedMultiplicityEvaluation
open scoped BigOperators ComplexConjugate TensorProduct Kronecker MonoidAlgebra
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {P n v : Type*} [Group P]
  [Fintype n] [Fintype v] [DecidableEq n] [DecidableEq v]
  (σ : P →* Matrix.unitaryGroup n ℂ) (τ : P →* Matrix.unitaryGroup v ℂ)
  [Nonempty v] [IsIrreducible (MultiplicityBellForms.representation τ)]
  (hsurj : Function.Surjective (FiniteMultiplicityEvaluation.tensorEvaluation
    (MultiplicityBellForms.representation σ) (MultiplicityBellForms.representation τ)))

/-- Every column of the constructed unitary is literally a normalized intertwiner column. -/
theorem unitaryMatrix_apply (i : n) (p : v × MultiplicityIndex σ τ) :
    unitaryMatrix σ τ hsurj i p = homMatrix (normalizedIntertwiner σ τ p.2) i p.1 := by
  change (evaluationBasis σ τ hsurj p) i = _
  rw [evaluationBasis_apply]
  simp [evaluationColumn, normalizedEvaluation, evaluation, normalizedIntertwiner,
    EuclideanSpace.basisFun_apply, Matrix.toLpLin_apply, EuclideanSpace.single,
    homMatrix_smul]

/-- The actual evaluation intertwines P with the simple factor tensored with identity. -/
theorem unitaryMatrix_intertwines (a : P) :
    (σ a).val * unitaryMatrix σ τ hsurj =
      unitaryMatrix σ τ hsurj * ((τ a).val ⊗ₖ (1 : Matrix
        (MultiplicityIndex σ τ) (MultiplicityIndex σ τ) ℂ)) := by
  ext i p
  have h := congrArg (fun M : Matrix n v ℂ => M i p.1)
    ((normalizedIntertwiner σ τ p.2).property a)
  simpa only [Matrix.mul_apply, unitaryMatrix_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] using h.symm

/-- Actual unitary tensor coordinates, with both adjoint identities proved internally. -/
theorem unitaryMatrix_conjugation (a : P) :
    (σ a).val = unitaryMatrix σ τ hsurj *
      ((τ a).val ⊗ₖ (1 : Matrix (MultiplicityIndex σ τ) (MultiplicityIndex σ τ) ℂ)) *
      (unitaryMatrix σ τ hsurj).conjTranspose := by
  rw [← unitaryMatrix_intertwines, Matrix.mul_assoc, unitaryMatrix_mul_adjoint, mul_one]

/-- A source-level complete simple type supplies the required surjectivity; no
unitary matrix or normalized intertwiner family is assumed. -/
theorem exists_unitary_tensor_evaluation
    [IsSemisimpleModule ℂ[P] (MultiplicityBellForms.representation σ).asModule]
    (hc : ∀ S : Subrepresentation (MultiplicityBellForms.representation σ),
      IsIrreducible S.toRepresentation →
        Nonempty (Representation.Equiv (MultiplicityBellForms.representation τ)
          S.toRepresentation)) :
    ∃ W : Matrix n (v × MultiplicityIndex σ τ) ℂ,
      W.conjTranspose * W = 1 ∧ W * W.conjTranspose = 1 ∧
      (∀ i p, W i p = homMatrix (normalizedIntertwiner σ τ p.2) i p.1) ∧
      ∀ a : P, (σ a).val = W * ((τ a).val ⊗ₖ
        (1 : Matrix (MultiplicityIndex σ τ) (MultiplicityIndex σ τ) ℂ)) *
          W.conjTranspose := by
  let hs := (NativeNormalPRestrictionTensor.tensorEvaluation_bijective
    (MultiplicityBellForms.representation τ) (MultiplicityBellForms.representation σ) hc).2
  exact ⟨unitaryMatrix σ τ hs, unitaryMatrix_adjoint_mul σ τ hs,
    unitaryMatrix_mul_adjoint σ τ hs, unitaryMatrix_apply σ τ hs,
    unitaryMatrix_conjugation σ τ hs⟩

end
end AdditiveDichotomyRebuild.NativeIsotypicUnitaryEvaluation
