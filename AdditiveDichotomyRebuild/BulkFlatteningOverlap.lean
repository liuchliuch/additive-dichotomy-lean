import AdditiveDichotomyRebuild.BulkDensitySpectrum

/-!
# Actual reduced densities, flattening norms, and trace overlaps

A flattening is a genuine continuous linear map. Its reduced density is
constructed as `A ∘ A†`, not supplied separately. Positivity, trace one,
support, and commutation are derived below from normalization, bulk range,
and unitary equivariance of the flattening.
-/

namespace AdditiveDichotomyRebuild.BulkFlatteningOverlap

open scoped BigOperators InnerProduct ComplexConjugate
open BulkDensitySpectrum

noncomputable section

variable {E F G ι : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [Fintype ι]

local instance : CompleteSpace E := FiniteDimensional.complete ℂ E
local instance : CompleteSpace F := FiniteDimensional.complete ℂ F

/-- The actual density of the row-side tensor leg of a flattening. -/
def reducedDensity (A : F →L[ℂ] E) : E →L[ℂ] E := A ∘L A†

theorem reducedDensity_positive (A : F →L[ℂ] E) :
    (reducedDensity A).toLinearMap.IsPositive :=
  (ContinuousLinearMap.isPositive_self_comp_adjoint A).toLinearMap

/-- Its trace is the literal sum of squared column lengths in any orthonormal basis. -/
theorem reducedDensity_trace (A : F →L[ℂ] E) (b : OrthonormalBasis ι ℂ F) :
    LinearMap.trace ℂ E (reducedDensity A).toLinearMap =
      ((∑ i, ‖A (b i)‖ ^ 2 : ℝ) : ℂ) := by
  rw [reducedDensity, ContinuousLinearMap.toLinearMap_comp,
    ← LinearMap.trace_comp_comm', LinearMap.trace_eq_sum_inner _ b]
  simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
    ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K,
    Complex.ofReal_sum, Complex.ofReal_pow]
  rfl

/-- Unit Hilbert–Schmidt normalization gives trace one for the constructed density. -/
theorem reducedDensity_trace_one (A : F →L[ℂ] E) (b : OrthonormalBasis ι ℂ F)
    (hunit : ∑ i, ‖A (b i)‖ ^ 2 = 1) :
    LinearMap.trace ℂ E (reducedDensity A).toLinearMap = 1 := by
  rw [reducedDensity_trace A b, hunit, Complex.ofReal_one]

theorem reducedDensity_supported (A : F →L[ℂ] E) (B : Submodule ℂ E)
    (hsupp : LinearMap.range A.toLinearMap ≤ B) :
    LinearMap.range (reducedDensity A).toLinearMap ≤ B := by
  rintro x ⟨y, rfl⟩
  exact hsupp (LinearMap.mem_range_self A.toLinearMap ((A†) y))

/-- Equivariance of the flattening under genuine unitary actions implies
commutation of the actual reduced density with the left action. -/
theorem reducedDensity_commutes (A : F →L[ℂ] E)
    (U : E ≃ₗᵢ[ℂ] E) (V : F ≃ₗᵢ[ℂ] F)
    (hequiv : (U : E →L[ℂ] E) ∘L A = A ∘L (V : F →L[ℂ] F)) :
    (reducedDensity A) ∘L (U : E →L[ℂ] E) =
      (U : E →L[ℂ] E) ∘L reducedDensity A := by
  have ha := congrArg ContinuousLinearMap.adjoint hequiv
  simp only [ContinuousLinearMap.adjoint_comp, LinearIsometryEquiv.adjoint_eq_symm] at ha
  have hadj : A† ∘L (U : E →L[ℂ] E) = (V : F →L[ℂ] F) ∘L A† := by
    ext x
    change (A†) (U x) = V ((A†) x)
    have hh := congrArg (fun Q : E →L[ℂ] F => V (Q (U x))) ha
    change V ((A†) (U.symm (U x))) = V (V.symm ((A†) (U x))) at hh
    simpa only [LinearIsometryEquiv.symm_apply_apply,
      LinearIsometryEquiv.apply_symm_apply] using hh.symm
  calc
    (reducedDensity A) ∘L (U : E →L[ℂ] E) =
        A ∘L (A† ∘L (U : E →L[ℂ] E)) := ContinuousLinearMap.comp_assoc ..
    _ = A ∘L ((V : F →L[ℂ] F) ∘L A†) := by rw [hadj]
    _ = ((U : E →L[ℂ] E) ∘L A) ∘L A† := by
      rw [← ContinuousLinearMap.comp_assoc, ← hequiv]
    _ = (U : E →L[ℂ] E) ∘L reducedDensity A := ContinuousLinearMap.comp_assoc ..

/-- The norm of the constructed density is the square of the true flattening norm. -/
theorem norm_reducedDensity (A : F →L[ℂ] E) : ‖reducedDensity A‖ = ‖A‖ ^ 2 := by
  have h := ContinuousLinearMap.norm_adjoint_comp_self (A†)
  simpa only [ContinuousLinearMap.adjoint_adjoint, LinearIsometryEquiv.norm_map,
    reducedDensity, pow_two] using h

/-- This proves both displayed bounds in the bulk proof from actual flattening
data. Only the original bulk representation-theoretic dimension bound remains
an input. -/
theorem flattening_bulk_bounds (A : F →L[ℂ] E) (b : OrthonormalBasis ι ℂ F)
    (hunit : ∑ i, ‖A (b i)‖ ^ 2 = 1)
    (U : G → E ≃ₗᵢ[ℂ] E) (V : G → F ≃ₗᵢ[ℂ] F)
    (hequiv : ∀ g, (U g : E →L[ℂ] E) ∘L A = A ∘L (V g : F →L[ℂ] F))
    (B : Submodule ℂ E) (hsupp : LinearMap.range A.toLinearMap ≤ B)
    (d : ℝ) (hd : 0 < d)
    (hbulk : ∀ S : Submodule ℂ E, S ≤ B → S ≠ ⊥ →
      Invariant (fun g => (U g).toLinearMap) S → d ≤ (Module.finrank ℂ S : ℝ)) :
    ‖reducedDensity A‖ ≤ 1 / d ∧ ‖A‖ ≤ 1 / Real.sqrt d := by
  have hn : ‖reducedDensity A‖ ≤ 1 / d :=
    density_opNorm_le_inv_dimension (reducedDensity A) (reducedDensity_positive A)
      (reducedDensity_trace_one A b hunit) (fun g => (U g).toLinearMap) B
      (fun g => congrArg ContinuousLinearMap.toLinearMap
        (reducedDensity_commutes A (U g) (V g) (hequiv g)))
      (reducedDensity_supported A B hsupp) d hd hbulk
  refine ⟨hn, ?_⟩
  rw [norm_reducedDensity] at hn
  have hroot : ‖A‖ ≤ Real.sqrt (1 / d) :=
    (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr hn
  simpa only [Real.sqrt_div zero_le_one, Real.sqrt_one] using hroot

/-- A trace/Hilbert–Schmidt overlap bound for every actual orthonormal basis. -/
theorem trace_overlap_le_columns (X A : F →L[ℂ] E) (b : OrthonormalBasis ι ℂ F) :
    ‖LinearMap.trace ℂ F (X† ∘L A).toLinearMap‖ ≤
      ‖X‖ * ∑ i, ‖A (b i)‖ := by
  rw [LinearMap.trace_eq_sum_inner _ b, Finset.mul_sum]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  change ‖inner ℂ (b i) ((X†) (A (b i)))‖ ≤ ‖X‖ * ‖A (b i)‖
  rw [ContinuousLinearMap.adjoint_inner_right]
  calc
    ‖inner ℂ (X (b i)) (A (b i))‖ ≤ ‖X (b i)‖ * ‖A (b i)‖ := norm_inner_le_norm _ _
    _ ≤ (‖X‖ * ‖b i‖) * ‖A (b i)‖ :=
      mul_le_mul_of_nonneg_right (X.le_opNorm (b i)) (norm_nonneg _)
    _ = ‖X‖ * ‖A (b i)‖ := by rw [b.norm_eq_one, mul_one]

/-- The trace norm is the sum of square roots of the actual Gram eigenvalues.
The Gram eigenvalues and eigenbasis are provided by Mathlib's spectral theorem. -/
def traceNorm (A : F →L[ℂ] E) : ℝ :=
  ∑ i : Fin (Module.finrank ℂ F), Real.sqrt
    ((ContinuousLinearMap.isPositive_adjoint_comp_self A).toLinearMap.isSymmetric.eigenvalues rfl i)

/-- The column lengths in the constructed Gram eigenbasis are the singular values. -/
theorem gram_eigenbasis_column_norm (A : F →L[ℂ] E)
    (i : Fin (Module.finrank ℂ F)) :
    let h := (ContinuousLinearMap.isPositive_adjoint_comp_self A).toLinearMap
    ‖A (h.isSymmetric.eigenvectorBasis rfl i)‖ =
      Real.sqrt (h.isSymmetric.eigenvalues rfl i) := by
  dsimp only
  let h := (ContinuousLinearMap.isPositive_adjoint_comp_self A).toLinearMap
  let b := h.isSymmetric.eigenvectorBasis (n := Module.finrank ℂ F) rfl
  have he := h.isSymmetric.apply_eigenvectorBasis rfl i
  change (A† ∘L A) (b i) = (h.isSymmetric.eigenvalues rfl i : ℂ) • b i at he
  have hs := A.apply_norm_sq_eq_inner_adjoint_left (b i)
  change ‖A (b i)‖ ^ 2 = Complex.re (inner ℂ
    ((A† ∘L A) (b i)) (b i)) at hs
  rw [he] at hs
  simp only [inner_smul_left, Complex.conj_ofReal,
    inner_self_eq_norm_sq_to_K, b.norm_eq_one, RCLike.ofReal_one, one_pow, mul_one,
    Complex.ofReal_re] at hs
  change ‖A (b i)‖ = Real.sqrt (h.isSymmetric.eigenvalues rfl i)
  rw [← hs, Real.sqrt_sq (norm_nonneg _)]

/-- The genuine Schatten-1 / operator-norm trace duality estimate. -/
theorem trace_overlap_le_traceNorm (X A : F →L[ℂ] E) :
    ‖LinearMap.trace ℂ F (X† ∘L A).toLinearMap‖ ≤ ‖X‖ * traceNorm A := by
  let h := (ContinuousLinearMap.isPositive_adjoint_comp_self A).toLinearMap
  have hp := trace_overlap_le_columns X A (h.isSymmetric.eigenvectorBasis rfl)
  simpa only [gram_eigenbasis_column_norm, traceNorm] using hp

end
end AdditiveDichotomyRebuild.BulkFlatteningOverlap
