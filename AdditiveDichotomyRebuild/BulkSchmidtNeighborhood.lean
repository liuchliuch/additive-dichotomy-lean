import AdditiveDichotomyRebuild.BulkPhysicalOverlap
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Topology.Instances.Matrix

/-!
# An actual open neighborhood of rank-one qubit flattenings

Rather than assume continuity of a chosen eigenbasis, use the determinant
of the literal 2-by-2 row density. On the unit sphere, its determinant is the
product of the two squared Schmidt coefficients, and twice this product
bounds the smaller coefficient. This constructs an open neighborhood of
the rank-one locus on which the preceding bulk estimate applies.
-/

namespace AdditiveDichotomyRebuild.BulkSchmidtNeighborhood

open scoped BigOperators Matrix
open BulkTensorGeometry BulkQubitSchmidt BulkPhysicalOverlap BulkReplicaCommutant
open BulkMatrixDensity BulkFlatteningOverlap

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

variable {α c : Type*} [Fintype α] [DecidableEq α] [Fintype c] [DecidableEq c]

/-- Determinant of the actual reduced density equals the product of the
actual squared Schmidt coefficients. -/
theorem density_det_eq_schmidt_product (A : Matrix (Fin 2) c ℂ) :
    Complex.re (A * Aᴴ).det = schmidtSquares A 0 * schmidtSquares A 1 := by
  have hh := (reducedDensity_positive (flattening A)).isSymmetric.det_eq_prod_eigenvalues
    finrank_euclideanSpace_fin
  change (reducedDensity (flattening A)).toLinearMap.det =
    ∏ i : Fin 2, (schmidtSquares A i : ℂ) at hh
  rw [matrix_reducedDensity] at hh
  change (Matrix.toLpLin 2 2 (A * Aᴴ)).det =
    ∏ i : Fin 2, (schmidtSquares A i : ℂ) at hh
  rw [LinearMap.det_toLpLin, Fin.prod_univ_two] at hh
  simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    using congrArg Complex.re hh

/-- For two nonnegative coefficients with sum one, the smaller is at most
twice their product. This estimate avoids any continuity oracle for roots. -/
theorem smallSchmidt_le_twice_det (A : Matrix (Fin 2) c ℂ)
    (hunit : ∑ j, ∑ i, ‖A i j‖ ^ 2 = 1) :
    smallSchmidtSquare A ≤ 2 * Complex.re (A * Aᴴ).det := by
  rw [density_det_eq_schmidt_product]
  have h0 := schmidtSquares_nonneg A 0
  have h1 := schmidtSquares_nonneg A 1
  have hs := schmidtSquares_sum A hunit
  unfold smallSchmidtSquare
  rcases le_total (schmidtSquares A 0) (schmidtSquares A 1) with h | h
  · rw [min_eq_left h]
    nlinarith [mul_nonneg h0 (show 0 ≤ schmidtSquares A 1 - 1 / 2 by linarith)]
  · rw [min_eq_right h]
    nlinarith [mul_nonneg h1 (show 0 ≤ schmidtSquares A 0 - 1 / 2 by linarith)]

/-- Rank at most one forces the literal row-density determinant to vanish. -/
theorem rankOne_density_det_zero (A : Matrix (Fin 2) c ℂ) (hA : Matrix.rank A ≤ 1) :
    (A * Aᴴ).det = 0 := by
  by_contra hd
  have hr := Matrix.rank_mul_le_left A Aᴴ
  rw [Matrix.rank_of_det_ne_zero hd] at hr
  norm_num at hr
  omega

/-- A strict determinant sublevel set is an open neighborhood of the
rank-one flattening locus. The factor 1/2 makes the Schmidt estimate uniform. -/
def legNeighborhood (e : α ≃ Fin 2 × c) (η : ℝ) : Set (EuclideanSpace ℂ α) :=
  {a | Complex.re ((legMatrix e a) * (legMatrix e a)ᴴ).det < η / 2}

theorem continuous_legMatrix (e : α ≃ Fin 2 × c) :
    Continuous (legMatrix e) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  exact PiLp.continuous_apply 2 (fun _ : α => ℂ) (e.symm (i, j))

theorem legNeighborhood_isOpen (e : α ≃ Fin 2 × c) (η : ℝ) :
    IsOpen (legNeighborhood e η) := by
  have hc := continuous_legMatrix e
  exact isOpen_lt (Complex.continuous_re.comp
    (hc.matrix_mul hc.matrix_conjTranspose).matrix_det) continuous_const

theorem rankOne_mem_legNeighborhood (e : α ≃ Fin 2 × c) (η : ℝ) (hη : 0 < η)
    (a : EuclideanSpace ℂ α) (hr : Matrix.rank (legMatrix e a) ≤ 1) :
    a ∈ legNeighborhood e η := by
  unfold legNeighborhood
  simp only [Set.mem_ofPred_eq, rankOne_density_det_zero _ hr, Complex.zero_re]
  positivity

/-- On the actual unit sphere this open neighborhood enforces the desired
bound on the actual smaller squared Schmidt coefficient. -/
theorem mem_legNeighborhood_small (e : α ≃ Fin 2 × c) (η : ℝ)
    (a : EuclideanSpace ℂ α) (ha : ‖a‖ = 1) (hN : a ∈ legNeighborhood e η) :
    smallSchmidtSquare (legMatrix e a) ≤ η := by
  have hunit : ∑ j, ∑ i, ‖legMatrix e a i j‖ ^ 2 = 1 := by
    rw [legMatrix_norm_sq, ha, one_pow]
  have hh := smallSchmidt_le_twice_det _ hunit
  change Complex.re ((legMatrix e a) * (legMatrix e a)ᴴ).det < η / 2 at hN
  linarith

/-- The finite union for all four physical qubit legs. -/
def twoReplicaNeighborhood (η : ℝ) : Set (EuclideanSpace ℂ (Four (Fin 2))) :=
  ⋃ leg : ReplicaLeg, legNeighborhood (fourLegEquiv leg) η

theorem twoReplicaNeighborhood_isOpen (η : ℝ) : IsOpen (twoReplicaNeighborhood η) :=
  isOpen_iUnion (fun leg => legNeighborhood_isOpen (fourLegEquiv leg) η)

theorem rankOne_mem_twoReplicaNeighborhood (η : ℝ) (hη : 0 < η)
    (a : EuclideanSpace ℂ (Four (Fin 2)))
    (hr : ∃ leg : ReplicaLeg, Matrix.rank (legMatrix (fourLegEquiv leg) a) ≤ 1) :
    a ∈ twoReplicaNeighborhood η := by
  obtain ⟨leg, hl⟩ := hr
  exact Set.mem_iUnion.mpr ⟨leg, rankOne_mem_legNeighborhood _ η hη a hl⟩

theorem mem_twoReplicaNeighborhood_small (η : ℝ)
    (a : EuclideanSpace ℂ (Four (Fin 2))) (ha : ‖a‖ = 1)
    (hN : a ∈ twoReplicaNeighborhood η) :
    ∃ leg : ReplicaLeg, smallSchmidtSquare (legMatrix (fourLegEquiv leg) a) ≤ η := by
  obtain ⟨leg, hl⟩ := Set.mem_iUnion.mp hN
  exact ⟨leg, mem_legNeighborhood_small _ η a ha hl⟩

end
end AdditiveDichotomyRebuild.BulkSchmidtNeighborhood
