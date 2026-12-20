import AdditiveDichotomyRebuild.NormalizedMultiplicityEvaluation
import AdditiveDichotomyRebuild.NativeNormalPRestrictionTensor

/-! Actual unitary isotypic evaluation. The multiplicity vectors and their
orthogonality are selected internally from the genuine intertwiner space. -/
namespace AdditiveDichotomyRebuild.NativeIsotypicUnitaryEvaluation

noncomputable section
open Representation Matrix
open NormalizedMultiplicityEvaluation
open scoped BigOperators ComplexConjugate TensorProduct
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {P n v : Type*} [Group P]
  [Fintype n] [Fintype v] [DecidableEq n] [DecidableEq v]
  (σ : P →* Matrix.unitaryGroup n ℂ) (τ : P →* Matrix.unitaryGroup v ℂ)

abbrev MultiplicityIndex := Fin (Module.finrank ℂ (Hom σ τ))

def multiplicityBasis : OrthonormalBasis (MultiplicityIndex σ τ) ℂ (Hom σ τ) :=
  stdOrthonormalBasis ℂ (Hom σ τ)

/-- Intertwiners normalized for the inner product `tr(f†g)/dim τ`. -/
def normalizedIntertwiner (j : MultiplicityIndex σ τ) : Hom σ τ :=
  normalization v • multiplicityBasis σ τ j

theorem normalizedIntertwiner_gram [Nonempty v]
    [IsIrreducible (MultiplicityBellForms.representation τ)]
    (i j : MultiplicityIndex σ τ) :
    (homMatrix (normalizedIntertwiner σ τ i)).conjTranspose *
      homMatrix (normalizedIntertwiner σ τ j) =
      (if i = j then 1 else 0 : ℂ) • (1 : Matrix v v ℂ) := by
  rw [normalizedIntertwiner, normalizedIntertwiner, homMatrix_smul, homMatrix_smul,
    Matrix.conjTranspose_smul, star_normalization, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, normalization_sq, gram_eq_inner]
  rw [orthonormal_iff_ite.mp (multiplicityBasis σ τ).orthonormal]
  have hd : (Fintype.card v : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [smul_smul]
  congr 1
  field_simp

/-- The concrete evaluation columns, ordered by simple coordinate and multiplicity. -/
def evaluationColumn (p : v × MultiplicityIndex σ τ) : EuclideanSpace ℂ n :=
  normalizedEvaluation σ τ (EuclideanSpace.basisFun v ℂ p.1)
    (multiplicityBasis σ τ p.2)

theorem evaluationColumn_orthonormal [Nonempty v]
    [IsIrreducible (MultiplicityBellForms.representation τ)] :
    Orthonormal ℂ (evaluationColumn σ τ) := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  simp only [evaluationColumn, normalizedEvaluation, LinearMap.smul_apply,
    inner_smul_left, inner_smul_right, starRingEnd_apply, star_normalization,
    ← mul_assoc, normalization_sq, inner_evaluation]
  rw [orthonormal_iff_ite.mp (multiplicityBasis σ τ).orthonormal,
    orthonormal_iff_ite.mp (EuclideanSpace.basisFun v ℂ).orthonormal]
  have hd : (Fintype.card v : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  by_cases h₁ : i.1 = j.1 <;> by_cases h₂ : i.2 = j.2 <;>
    simp [h₁, h₂, Prod.ext_iff, hd]

/-- Surjectivity of tensor evaluation makes the number of orthonormal
evaluation columns equal to the dimension of the ambient space. -/
theorem evaluationColumn_card [Nonempty v]
    [IsIrreducible (MultiplicityBellForms.representation τ)]
    (hsurj : Function.Surjective (FiniteMultiplicityEvaluation.tensorEvaluation
      (MultiplicityBellForms.representation σ) (MultiplicityBellForms.representation τ))) :
    Fintype.card (v × MultiplicityIndex σ τ) =
      Module.finrank ℂ (EuclideanSpace ℂ n) := by
  apply Nat.le_antisymm (evaluationColumn_orthonormal σ τ).linearIndependent.fintype_card_le_finrank
  have h := LinearMap.finrank_le_finrank_of_surjective hsurj
  have he := (homEquiv σ τ).finrank_eq
  simpa only [Module.finrank_tensorProduct, Module.finrank_fintype_fun_eq_card,
    ← he, Fintype.card_prod, Fintype.card_fin, finrank_euclideanSpace,
    MultiplicityIndex] using h

/-- The complete physical orthonormal basis is derived from evaluation surjectivity. -/
def evaluationBasis [Nonempty v]
    [IsIrreducible (MultiplicityBellForms.representation τ)]
    (hsurj : Function.Surjective (FiniteMultiplicityEvaluation.tensorEvaluation
      (MultiplicityBellForms.representation σ) (MultiplicityBellForms.representation τ))) :
    OrthonormalBasis (v × MultiplicityIndex σ τ) ℂ (EuclideanSpace ℂ n) :=
  OrthonormalBasis.mk (evaluationColumn_orthonormal σ τ)
    ((evaluationColumn_orthonormal σ τ).linearIndependent.span_eq_top_of_card_eq_finrank'
      (evaluationColumn_card σ τ hsurj)).ge

@[simp] theorem evaluationBasis_apply [Nonempty v]
    [IsIrreducible (MultiplicityBellForms.representation τ)]
    (hsurj : Function.Surjective (FiniteMultiplicityEvaluation.tensorEvaluation
      (MultiplicityBellForms.representation σ) (MultiplicityBellForms.representation τ)))
    (p : v × MultiplicityIndex σ τ) :
    evaluationBasis σ τ hsurj p = evaluationColumn σ τ p := by
  simp [evaluationBasis]

/-- The actual unitary evaluation, including surjectivity rather than merely isometry. -/
def unitaryEvaluation [Nonempty v]
    [IsIrreducible (MultiplicityBellForms.representation τ)]
    (hsurj : Function.Surjective (FiniteMultiplicityEvaluation.tensorEvaluation
      (MultiplicityBellForms.representation σ) (MultiplicityBellForms.representation τ))) :
    EuclideanSpace ℂ (v × MultiplicityIndex σ τ) ≃ₗᵢ[ℂ] EuclideanSpace ℂ n :=
  (evaluationBasis σ τ hsurj).repr.symm

/-- The rectangular matrix is unitary between the actual two coordinate index types. -/
def unitaryMatrix [Nonempty v]
    [IsIrreducible (MultiplicityBellForms.representation τ)]
    (hsurj : Function.Surjective (FiniteMultiplicityEvaluation.tensorEvaluation
      (MultiplicityBellForms.representation σ) (MultiplicityBellForms.representation τ))) :
    Matrix n (v × MultiplicityIndex σ τ) ℂ :=
  (EuclideanSpace.basisFun n ℂ).toBasis.toMatrix (evaluationBasis σ τ hsurj)

theorem unitaryMatrix_adjoint_mul [Nonempty v]
    [IsIrreducible (MultiplicityBellForms.representation τ)]
    (hsurj : Function.Surjective (FiniteMultiplicityEvaluation.tensorEvaluation
      (MultiplicityBellForms.representation σ) (MultiplicityBellForms.representation τ))) :
    (unitaryMatrix σ τ hsurj).conjTranspose * unitaryMatrix σ τ hsurj = 1 :=
  (EuclideanSpace.basisFun n ℂ).toMatrix_orthonormalBasis_conjTranspose_mul_self _

theorem unitaryMatrix_mul_adjoint [Nonempty v]
    [IsIrreducible (MultiplicityBellForms.representation τ)]
    (hsurj : Function.Surjective (FiniteMultiplicityEvaluation.tensorEvaluation
      (MultiplicityBellForms.representation σ) (MultiplicityBellForms.representation τ))) :
    unitaryMatrix σ τ hsurj * (unitaryMatrix σ τ hsurj).conjTranspose = 1 :=
  (EuclideanSpace.basisFun n ℂ).toMatrix_orthonormalBasis_self_mul_conjTranspose _

end
end AdditiveDichotomyRebuild.NativeIsotypicUnitaryEvaluation
