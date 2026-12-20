import AdditiveDichotomyRebuild.BulkFlatteningOverlap

/-!
# Literal matrix flattenings and reduced density matrices

This connects the operator results to the concrete coefficient array of a
bipartite tensor: the flattening acts by matrix multiplication and its density
is exactly `X * Xᴴ`. Unit normalization is a sum over the actual coefficients.
-/

namespace AdditiveDichotomyRebuild.BulkMatrixDensity

open scoped BigOperators Matrix InnerProduct ComplexOrder
open BulkDensitySpectrum BulkFlatteningOverlap

noncomputable section

variable {m n G : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- The operator of the literal rectangular flattening matrix. -/
def flattening (X : Matrix m n ℂ) : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ m :=
  X.toEuclideanLin.toContinuousLinearMap

/-- The column vectors are literal vectors of tensor coefficients. -/
theorem flattening_column (X : Matrix m n ℂ) (j : n) :
    flattening X (EuclideanSpace.basisFun n ℂ j) = WithLp.toLp 2 (fun i => X i j) := by
  ext i
  simp [flattening, Matrix.toLpLin_apply, EuclideanSpace.basisFun_apply,
    EuclideanSpace.single]

theorem flattening_column_norm_sq (X : Matrix m n ℂ) (j : n) :
    ‖flattening X (EuclideanSpace.basisFun n ℂ j)‖ ^ 2 = ∑ i, ‖X i j‖ ^ 2 := by
  rw [flattening_column, PiLp.norm_sq_eq_of_L2]

/-- The operator adjoint is exactly conjugate transpose. -/
theorem flattening_conjTranspose (X : Matrix m n ℂ) :
    flattening Xᴴ = (flattening X)† := by
  change Xᴴ.toEuclideanLin.toContinuousLinearMap = X.toEuclideanLin.toContinuousLinearMap.adjoint
  rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_toContinuousLinearMap]

theorem flattening_mul {p : Type*} [Fintype p] [DecidableEq p]
    (X : Matrix m n ℂ) (Y : Matrix n p ℂ) :
    flattening (X * Y) = flattening X ∘L flattening Y := by
  ext x i
  change Matrix.toLpLin 2 2 (X * Y) x i =
    Matrix.toLpLin 2 2 X (Matrix.toLpLin 2 2 Y x) i
  rw [Matrix.toLpLin_mul_same]
  rfl

/-- This is the actual reduced density matrix, not an abstractly related operator. -/
theorem matrix_reducedDensity (X : Matrix m n ℂ) :
    reducedDensity (flattening X) = flattening (X * Xᴴ) := by
  rw [flattening_mul, flattening_conjTranspose]
  rfl

theorem trace_flattening (X : Matrix n n ℂ) :
    LinearMap.trace ℂ (EuclideanSpace ℂ n) (flattening X).toLinearMap = X.trace := by
  exact X.trace_toLin_eq (EuclideanSpace.basisFun n ℂ).toBasis

/-- The actual matrix density is positive and trace one from coefficient normalization. -/
theorem matrix_density_positive_trace_one (X : Matrix m n ℂ)
    (hunit : ∑ j, ∑ i, ‖X i j‖ ^ 2 = 1) :
    (X * Xᴴ).PosSemidef ∧ (X * Xᴴ).trace = 1 := by
  refine ⟨Matrix.posSemidef_self_mul_conjTranspose X, ?_⟩
  rw [← trace_flattening, ← matrix_reducedDensity]
  apply reducedDensity_trace_one (flattening X) (EuclideanSpace.basisFun n ℂ)
  simpa only [flattening_column_norm_sq] using hunit

/-- Bulk support of each actual column implies bulk support of the whole map. -/
theorem flattening_supported (X : Matrix m n ℂ) (B : Submodule ℂ (EuclideanSpace ℂ m))
    (hcolumns : ∀ j, WithLp.toLp 2 (fun i => X i j) ∈ B) :
    LinearMap.range (flattening X).toLinearMap ≤ B := by
  rintro y ⟨x, rfl⟩
  have hx := (EuclideanSpace.basisFun n ℂ).sum_repr x
  rw [← hx]
  simp only [map_sum, map_smul]
  apply B.sum_mem
  intro j _
  apply B.smul_mem
  change flattening X (EuclideanSpace.basisFun n ℂ j) ∈ B
  rw [flattening_column]
  exact hcolumns j

/-- The spectral bound for a literal coefficient array, normalized in its
Hilbert–Schmidt norm and equivariant under actual unitary representations. -/
theorem matrix_flattening_bulk_bounds (X : Matrix m n ℂ)
    (hunit : ∑ j, ∑ i, ‖X i j‖ ^ 2 = 1)
    (U : G → EuclideanSpace ℂ m ≃ₗᵢ[ℂ] EuclideanSpace ℂ m)
    (V : G → EuclideanSpace ℂ n ≃ₗᵢ[ℂ] EuclideanSpace ℂ n)
    (hequiv : ∀ g, (U g : EuclideanSpace ℂ m →L[ℂ] EuclideanSpace ℂ m) ∘L flattening X =
      flattening X ∘L (V g : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n))
    (B : Submodule ℂ (EuclideanSpace ℂ m))
    (hcolumns : ∀ j, WithLp.toLp 2 (fun i => X i j) ∈ B)
    (d : ℝ) (hd : 0 < d)
    (hbulk : ∀ S : Submodule ℂ (EuclideanSpace ℂ m), S ≤ B → S ≠ ⊥ →
      Invariant (fun g => (U g).toLinearMap) S → d ≤ (Module.finrank ℂ S : ℝ)) :
    ‖flattening (X * Xᴴ)‖ ≤ 1 / d ∧ ‖flattening X‖ ≤ 1 / Real.sqrt d := by
  have hn := flattening_bulk_bounds (flattening X) (EuclideanSpace.basisFun n ℂ)
    (by simpa only [flattening_column_norm_sq] using hunit)
    U V hequiv B (flattening_supported X B hcolumns) d hd hbulk
  simpa only [matrix_reducedDensity] using hn

/-- The trace/Schatten duality estimate now refers to the literal matrix pairing. -/
theorem matrix_trace_overlap_le (X A : Matrix m n ℂ) :
    ‖(Xᴴ * A).trace‖ ≤ ‖flattening X‖ * traceNorm (flattening A) := by
  have h := trace_overlap_le_traceNorm (flattening X) (flattening A)
  rw [← flattening_conjTranspose, ← flattening_mul, trace_flattening] at h
  exact h

end
end AdditiveDichotomyRebuild.BulkMatrixDensity
