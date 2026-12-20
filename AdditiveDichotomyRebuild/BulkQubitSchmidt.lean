import AdditiveDichotomyRebuild.BulkTensorGeometry

/-!
# Actual rank-two Schmidt coefficients and the bulk neighborhood estimate

The two squared Schmidt coefficients are the two spectral values of the
literal 2-by-2 reduced density. The arbitrary-width estimate is obtained by
using its actual eigenbasis on the row side, so no singular-value or Schatten
multiplicativity oracle is needed.
-/

namespace AdditiveDichotomyRebuild.BulkQubitSchmidt

open scoped BigOperators InnerProduct Matrix
open BulkMatrixDensity BulkFlatteningOverlap BulkTensorGeometry

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

variable {c α : Type*} [Fintype c] [DecidableEq c] [Fintype α] [DecidableEq α]

/-- These are the two actual eigenvalues of `A A†`, indexed without padding. -/
def schmidtSquares (A : Matrix (Fin 2) c ℂ) : Fin 2 → ℝ :=
  (reducedDensity_positive (flattening A)).isSymmetric.eigenvalues finrank_euclideanSpace_fin

def schmidtBasis (A : Matrix (Fin 2) c ℂ) :
    OrthonormalBasis (Fin 2) ℂ (EuclideanSpace ℂ (Fin 2)) :=
  (reducedDensity_positive (flattening A)).isSymmetric.eigenvectorBasis finrank_euclideanSpace_fin

/-- The smaller squared Schmidt coefficient, not a supplied numerical parameter. -/
def smallSchmidtSquare (A : Matrix (Fin 2) c ℂ) : ℝ :=
  min (schmidtSquares A 0) (schmidtSquares A 1)

def schmidtMass (A : Matrix (Fin 2) c ℂ) : ℝ :=
  Real.sqrt (schmidtSquares A 0) + Real.sqrt (schmidtSquares A 1)

theorem schmidtSquares_nonneg (A : Matrix (Fin 2) c ℂ) (i : Fin 2) :
    0 ≤ schmidtSquares A i :=
  (reducedDensity_positive (flattening A)).nonneg_eigenvalues finrank_euclideanSpace_fin i

/-- Unit coefficient normalization gives the sum of the actual squared
Schmidt coefficients, by the trace of the constructed reduced density. -/
theorem schmidtSquares_sum (A : Matrix (Fin 2) c ℂ)
    (hunit : ∑ j, ∑ i, ‖A i j‖ ^ 2 = 1) :
    schmidtSquares A 0 + schmidtSquares A 1 = 1 := by
  have hs := (reducedDensity_positive (flattening A)).isSymmetric.re_trace_eq_sum_eigenvalues
    finrank_euclideanSpace_fin
  have ht := reducedDensity_trace_one (flattening A) (EuclideanSpace.basisFun c ℂ)
    (by simpa only [flattening_column_norm_sq] using hunit)
  rw [ht] at hs
  simpa only [schmidtSquares, Fin.sum_univ_two, RCLike.one_re] using hs.symm

/-- Column lengths of the adjoint in the row-density eigenbasis are the
square roots of the actual squared Schmidt coefficients. -/
theorem adjoint_schmidtBasis_norm (A : Matrix (Fin 2) c ℂ) (i : Fin 2) :
    ‖flattening Aᴴ (schmidtBasis A i)‖ = Real.sqrt (schmidtSquares A i) := by
  let F := flattening A
  let b := schmidtBasis A
  have he := (reducedDensity_positive F).isSymmetric.apply_eigenvectorBasis
    finrank_euclideanSpace_fin i
  change (F ∘L F†) (b i) = (schmidtSquares A i : ℂ) • b i at he
  have hs := (F†).apply_norm_sq_eq_inner_adjoint_left (b i)
  rw [ContinuousLinearMap.adjoint_adjoint] at hs
  change ‖(F†) (b i)‖ ^ 2 = Complex.re (inner ℂ ((F ∘L F†) (b i)) (b i)) at hs
  rw [he] at hs
  simp only [inner_smul_left, Complex.conj_ofReal, inner_self_eq_norm_sq_to_K,
    b.norm_eq_one, one_pow, RCLike.ofReal_one, mul_one, Complex.ofReal_re] at hs
  rw [flattening_conjTranspose]
  change ‖(F†) (b i)‖ = Real.sqrt (schmidtSquares A i)
  rw [← hs, Real.sqrt_sq (norm_nonneg _)]

theorem schmidt_column_mass (A : Matrix (Fin 2) c ℂ) :
    ∑ i, ‖flattening Aᴴ (schmidtBasis A i)‖ = schmidtMass A := by
  simp only [adjoint_schmidtBasis_norm, Fin.sum_univ_two, schmidtMass]

theorem schmidtMass_nonneg (A : Matrix (Fin 2) c ℂ) : 0 ≤ schmidtMass A := by
  unfold schmidtMass
  positivity

/-- The precise rank-two numerical estimate in the manuscript, derived
from the actual spectrum and normalization. -/
theorem schmidtMass_sq_le (A : Matrix (Fin 2) c ℂ)
    (hunit : ∑ j, ∑ i, ‖A i j‖ ^ 2 = 1) (η : ℝ)
    (hsmall : smallSchmidtSquare A ≤ η) :
    schmidtMass A ^ 2 ≤ 1 + 2 * Real.sqrt η := by
  have h0 := schmidtSquares_nonneg A 0
  have h1 := schmidtSquares_nonneg A 1
  have hsum := schmidtSquares_sum A hunit
  have hs0 := Real.sq_sqrt h0
  have hs1 := Real.sq_sqrt h1
  have ht0 : Real.sqrt (schmidtSquares A 0) ≤ 1 := by
    apply (Real.sqrt_le_one).mpr
    linarith
  have ht1 : Real.sqrt (schmidtSquares A 1) ≤ 1 := by
    apply (Real.sqrt_le_one).mpr
    linarith
  have hp : Real.sqrt (schmidtSquares A 0) * Real.sqrt (schmidtSquares A 1) ≤
      Real.sqrt η := by
    rcases (min_le_iff.mp hsmall) with hh | hh
    · calc
        _ ≤ Real.sqrt (schmidtSquares A 0) * 1 :=
          mul_le_mul_of_nonneg_left ht1 (Real.sqrt_nonneg _)
        _ ≤ Real.sqrt η := by simpa using Real.sqrt_le_sqrt hh
    · calc
        _ ≤ 1 * Real.sqrt (schmidtSquares A 1) :=
          mul_le_mul_of_nonneg_right ht0 (Real.sqrt_nonneg _)
        _ ≤ Real.sqrt η := by simpa using Real.sqrt_le_sqrt hh
  unfold schmidtMass
  nlinarith

@[simp] theorem matrixPower_conjTranspose (n : ℕ) (A : Matrix (Fin 2) c ℂ) :
    matrixPower n Aᴴ = (matrixPower n A)ᴴ := by
  ext y x
  simp [matrixPower, Matrix.conjTranspose_apply]

/-- The two matrix pairings have equal absolute value by adjunction and
cyclicity of the actual trace, including rectangular matrices. -/
theorem trace_overlap_adjoint {r c : Type*} [Fintype r] [Fintype c]
    (X A : Matrix r c ℂ) : ‖(X * Aᴴ).trace‖ = ‖(Xᴴ * A).trace‖ := by
  rw [Matrix.trace_mul_comm]
  rw [← Matrix.conjTranspose_conjTranspose X]
  rw [← Matrix.conjTranspose_mul, Matrix.trace_conjTranspose, norm_star]
  simp only [Matrix.conjTranspose_conjTranspose]

/-- The complete n-fold trace estimate using only the two actual row
Schmidt coefficients. -/
theorem qubit_matrixPower_overlap (n : ℕ)
    (X : Matrix (Fin n → Fin 2) (Fin n → c) ℂ) (A : Matrix (Fin 2) c ℂ) :
    ‖(Xᴴ * matrixPower n A).trace‖ ≤ ‖flattening X‖ * schmidtMass A ^ n := by
  have ht := trace_overlap_le_columns (flattening Xᴴ) (flattening (matrixPower n Aᴴ))
    (productBasis n (schmidtBasis A))
  rw [← flattening_conjTranspose, ← flattening_mul, trace_flattening,
    matrixPower_column_mass, schmidt_column_mass] at ht
  rw [Matrix.conjTranspose_conjTranspose, matrixPower_conjTranspose,
    trace_overlap_adjoint, flattening_conjTranspose] at ht
  simpa only [LinearIsometryEquiv.norm_map] using ht

/-- The actual qubit-leg neighborhood pointwise bound, at arbitrary width. -/
theorem qubit_leg_overlap_sq_le (n : ℕ) (e : α ≃ Fin 2 × c)
    (x : EuclideanSpace ℂ (Fin n → α)) (a : EuclideanSpace ℂ α)
    (ha : ‖a‖ = 1) (η : ℝ) (hsmall : smallSchmidtSquare (legMatrix e a) ≤ η) :
    ‖inner ℂ x (productVector n (fun _ => a))‖ ^ 2 ≤
      ‖flattening (wholeLegMatrix n e x)‖ ^ 2 * (1 + 2 * Real.sqrt η) ^ n := by
  have hunit : ∑ j, ∑ i, ‖legMatrix e a i j‖ ^ 2 = 1 := by
    rw [legMatrix_norm_sq, ha, one_pow]
  have ht := qubit_matrixPower_overlap n (wholeLegMatrix n e x) (legMatrix e a)
  rw [← wholeLegMatrix_product] at ht
  simp only [wholeLegMatrix, legMatrix_inner] at ht
  have hs := pow_le_pow_left₀ (norm_nonneg _) ht 2
  rw [mul_pow, ← pow_mul, Nat.mul_comm n 2, pow_mul] at hs
  exact hs.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (sq_nonneg _) (schmidtMass_sq_le _ hunit η hsmall) n) (sq_nonneg _))

end
end AdditiveDichotomyRebuild.BulkQubitSchmidt
