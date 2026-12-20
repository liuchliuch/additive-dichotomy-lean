import AdditiveDichotomyRebuild.TwoReplicaUnitaryRigidity
import AdditiveDichotomyRebuild.TensorSpectralSeparation

/-!
# Spectrum of the Gram operator on traceless Hermitian matrices

For a unitary two-replica matrix, the Gram operator restricts to the
real space of traceless Hermitian one-qubit matrices. In Pauli
coordinates, Hilbert–Schmidt self-adjointness makes its real 3 × 3
matrix symmetric. Mathlib's spectral theorem gives an eigenbasis.
The eigenvalues lie in `[0, 1]`, and their maximum is attained.
-/

namespace AdditiveDichotomyRebuild.TwoReplicaGramSpectrum

open GateSemantics TwoReplicaUnitaryRigidity
open OneSitePauliAlgebra hiding UnaryMatrix
open LocalAdjointProductRigidity
open scoped BigOperators Matrix

noncomputable section

/-- A restriction of the constructed channel Gram map, not new operator data. -/
def tracelessGram (T : PairMatrix) (hT : IsUnitary T) :
    tracelessHermitian →ₗ[ℝ] tracelessHermitian where
  toFun X := ⟨channelGram T X,
    channelGram_hermitian T X.property.1,
    channelGram_traceless hT X.property.2⟩
  map_add' X Y := by
    apply Subtype.ext
    exact map_add (channelGram T) (X : UnaryMatrix) (Y : UnaryMatrix)
  map_smul' c X := by
    apply Subtype.ext
    exact map_smul ((channelGram T).restrictScalars ℝ) c (X : UnaryMatrix)

def gramCoordinates (T : PairMatrix) (hT : IsUnitary T) :
    (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
  tracelessHermitianCoordinates.toLinearMap.comp
    ((tracelessGram T hT).comp tracelessHermitianCoordinates.symm.toLinearMap)

def gramMatrix (T : PairMatrix) (hT : IsUnitary T) : Matrix (Fin 3) (Fin 3) ℝ :=
  LinearMap.toMatrix' (gramCoordinates T hT)

/-- This formula pins the coordinate matrix to the literal unary channel. -/
theorem coordinate_gram_apply (T : PairMatrix) (hT : IsUnitary T) (v : Fin 3 → ℝ) :
    channelGram T (coordinatesUnary v) = coordinatesUnary (gramCoordinates T hT v) := by
  change channelGram T (coordinatesUnary v) =
    coordinatesUnary (unaryCoordinates (channelGram T (coordinatesUnary v)))
  exact (coordinatesUnary_unaryCoordinates
    ⟨channelGram_hermitian T (matrix_hermitian _ _),
      channelGram_traceless hT (axis_mem_tracelessHermitian _).2⟩).symm

/-- Unnormalized Pauli axes have squared Hilbert–Schmidt length two. -/
theorem hsPair_coordinates (v w : Fin 3 → ℝ) :
    hsPair (coordinatesUnary v) (coordinatesUnary w) =
      ((2 * ∑ i : Fin 3, v i * w i : ℝ) : ℂ) := by
  apply Complex.ext <;>
    simp [hsPair, coordinatesUnary, axis, matrix, Matrix.trace, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fin.sum_univ_succ,
      Complex.mul_re, Complex.mul_im] <;> ring

theorem gramCoordinates_symmetric (T : PairMatrix) (hT : IsUnitary T)
    (v w : Fin 3 → ℝ) :
    (∑ i, v i * gramCoordinates T hT w i) =
      ∑ i, gramCoordinates T hT v i * w i := by
  have h := channelGram_selfAdjoint T (coordinatesUnary v) (coordinatesUnary w)
  rw [coordinate_gram_apply T hT, coordinate_gram_apply T hT,
    hsPair_coordinates, hsPair_coordinates] at h
  have hr := congrArg Complex.re h
  simp only [Complex.ofReal_re] at hr
  linarith

theorem gramMatrix_hermitian (T : PairMatrix) (hT : IsUnitary T) :
    (gramMatrix T hT).IsHermitian := by
  have hs (i j : Fin 3) : gramMatrix T hT i j = gramMatrix T hT j i := by
    have h := gramCoordinates_symmetric T hT (Pi.single i 1) (Pi.single j 1)
    simpa [gramMatrix, LinearMap.toMatrix'_apply, Pi.single_apply,
      ite_mul, mul_ite] using h
  change (gramMatrix T hT).conjTranspose = gramMatrix T hT
  ext i j
  change gramMatrix T hT j i = gramMatrix T hT i j
  exact hs j i

/-- These real eigenvalues come from Mathlib's theorem for the actual matrix. -/
def gramEigenvalues (T : PairMatrix) (hT : IsUnitary T) : Fin 3 → ℝ :=
  (gramMatrix_hermitian T hT).eigenvalues

def gramCoordinateEigenbasis (T : PairMatrix) (hT : IsUnitary T) :
    Module.Basis (Fin 3) ℝ (Fin 3 → ℝ) :=
  (gramMatrix_hermitian T hT).eigenvectorBasis.toBasis.map
    (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ))

def gramEigenbasis (T : PairMatrix) (hT : IsUnitary T) :
    Module.Basis (Fin 3) ℝ tracelessHermitian :=
  (gramCoordinateEigenbasis T hT).map tracelessHermitianCoordinates.symm

theorem gramCoordinateEigenbasis_eigen (T : PairMatrix) (hT : IsUnitary T)
    (j : Fin 3) :
    gramCoordinates T hT (gramCoordinateEigenbasis T hT j) =
      gramEigenvalues T hT j • gramCoordinateEigenbasis T hT j := by
  have h := (gramMatrix_hermitian T hT).mulVec_eigenvectorBasis j
  simpa only [gramCoordinateEigenbasis, Module.Basis.map_apply,
    OrthonormalBasis.coe_toBasis, WithLp.coe_linearEquiv, gramEigenvalues,
    gramMatrix, LinearMap.toMatrix'_mulVec] using h

theorem gramEigenbasis_eigen (T : PairMatrix) (hT : IsUnitary T) (j : Fin 3) :
    tracelessGram T hT (gramEigenbasis T hT j) =
      gramEigenvalues T hT j • gramEigenbasis T hT j := by
  apply tracelessHermitianCoordinates.injective
  change tracelessHermitianCoordinates
      (tracelessGram T hT
        (tracelessHermitianCoordinates.symm (gramCoordinateEigenbasis T hT j))) =
    tracelessHermitianCoordinates
      (gramEigenvalues T hT j •
        tracelessHermitianCoordinates.symm (gramCoordinateEigenbasis T hT j))
  rw [map_smul, LinearEquiv.apply_symm_apply]
  exact gramCoordinateEigenbasis_eigen T hT j

theorem gramEigenbasis_actual_eigen (T : PairMatrix) (hT : IsUnitary T) (j : Fin 3) :
    channelGram T (gramEigenbasis T hT j : UnaryMatrix) =
      (gramEigenvalues T hT j : ℂ) • (gramEigenbasis T hT j : UnaryMatrix) := by
  have h := congrArg (fun X : tracelessHermitian => (X : UnaryMatrix))
    (gramEigenbasis_eigen T hT j)
  change channelGram T (gramEigenbasis T hT j : UnaryMatrix) =
    (gramEigenvalues T hT j : ℝ) • (gramEigenbasis T hT j : UnaryMatrix) at h
  rwa [AxisLineNormalization.real_smul_unary_eq] at h

theorem gramEigenbasis_actual_ne_zero (T : PairMatrix) (hT : IsUnitary T) (j : Fin 3) :
    (gramEigenbasis T hT j : UnaryMatrix) ≠ 0 := by
  intro h
  exact (gramEigenbasis T hT).ne_zero j (Subtype.ext h)

theorem gramEigenvalues_bounds (T : PairMatrix) (hT : IsUnitary T) (j : Fin 3) :
    0 ≤ gramEigenvalues T hT j ∧ gramEigenvalues T hT j ≤ 1 :=
  channelGram_eigenvalue_bounds hT (gramEigenbasis_actual_ne_zero T hT j)
    (gramEigenbasis_actual_eigen T hT j)

/-- The actual nonempty three-dimensional spectrum has an attained maximum.
No maximal-eigenvalue witness is an input. -/
theorem exists_largest_gramEigenvalue (T : PairMatrix) (hT : IsUnitary T) :
    ∃ j : Fin 3, (0 ≤ gramEigenvalues T hT j ∧ gramEigenvalues T hT j ≤ 1) ∧
      ∀ k, gramEigenvalues T hT k ≤ gramEigenvalues T hT j := by
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image Finset.univ
    (gramEigenvalues T hT) (by simp : (Finset.univ : Finset (Fin 3)).Nonempty)
  exact ⟨j, gramEigenvalues_bounds T hT j, fun k => hmax k (Finset.mem_univ k)⟩

/-- When the actual maximum is zero, the actual entire traceless Gram
restriction vanishes. This supplies the zero branch used by the
correlation/common-factor module, without a separate diagonalization input. -/
theorem tracelessGram_zero_of_spectrum_zero (T : PairMatrix) (hT : IsUnitary T)
    (hz : ∀ j, gramEigenvalues T hT j = 0) : tracelessGram T hT = 0 := by
  ext X : 1
  conv_lhs => rw [← (gramEigenbasis T hT).sum_repr X]
  simp only [map_sum, map_smul, gramEigenbasis_eigen, hz, zero_smul, smul_zero,
    Finset.sum_const_zero, LinearMap.zero_apply]

theorem actual_gram_zero_of_maximum_zero (T : PairMatrix) (hT : IsUnitary T)
    (j : Fin 3) (hmax : ∀ k, gramEigenvalues T hT k ≤ gramEigenvalues T hT j)
    (hj : gramEigenvalues T hT j = 0) (v : Fin 3 → ℝ) :
    channelGram T (coordinatesUnary v) = 0 := by
  have hz (k : Fin 3) : gramEigenvalues T hT k = 0 := by
    exact le_antisymm (hj ▸ hmax k) (gramEigenvalues_bounds T hT k).1
  have he := congrArg (fun f : tracelessHermitian →ₗ[ℝ] tracelessHermitian =>
    (f (tracelessHermitianCoordinates.symm v) : UnaryMatrix))
    (tracelessGram_zero_of_spectrum_zero T hT hz)
  exact he

/-- If the largest eigenvalue on the traceless subspace is zero,
the correlation matrices of the conjugated Pauli axes share a left
factor or a right factor. -/
theorem zero_maximum_correlation_common_factor (T : PairMatrix) (hT : IsUnitary T)
    (j : Fin 3) (hmax : ∀ k, gramEigenvalues T hT k ≤ gramEigenvalues T hT j)
    (hj : gramEigenvalues T hT j = 0) :
    (∃ u : Fin 3 → ℝ, ∀ v : Fin 3 → ℝ, ∃ w : Fin 3 → ℝ,
      ∀ a b, correlation (conjugatedAxisLinear T v) a b = u a * w b) ∨
    (∃ w : Fin 3 → ℝ, ∀ v : Fin 3 → ℝ, ∃ u : Fin 3 → ℝ,
      ∀ a b, correlation (conjugatedAxisLinear T v) a b = u a * w b) := by
  apply zero_gram_correlation_common_factor hT
  intro v
  exact actual_gram_zero_of_maximum_zero T hT j hmax hj v

end
end AdditiveDichotomyRebuild.TwoReplicaGramSpectrum
