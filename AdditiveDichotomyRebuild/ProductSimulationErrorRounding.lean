import AdditiveDichotomyRebuild.BinaryAlgebraicComplexFixedPrecisionShrink
import AdditiveDichotomyRebuild.BinaryAlgebraicUnaryUpdateCore

/-! Disk-safe rounding of selected product-state coordinates. The concrete
denominator `2^M + 48K` implements contraction by the accumulated wire-error
budget before actual coordinatewise toward-zero rational rounding. -/
namespace AdditiveDichotomyRebuild.ProductSimulationError

open BinaryComplexFixedPrecision BinaryAlgebraicComplexFixedPrecision
open BinaryDyadicFixedPrecision (fixedValue)
noncomputable section

def roundedPair (a : Numerator) (D M : ℕ) : Numerator :=
  (roundRational a.1 D M, roundRational a.2 D M)

def rationalPairValue (a : Numerator) (D : ℕ) : ℂ :=
  (((a.1 : ℝ) / (D : ℝ) : ℝ) : ℂ) + (((a.2 : ℝ) / (D : ℝ) : ℝ) : ℂ) * Complex.I

@[simp] theorem rationalPairValue_re (a : Numerator) (D : ℕ) :
    (rationalPairValue a D).re = (a.1 : ℝ) / (D : ℝ) := by simp [rationalPairValue]

@[simp] theorem rationalPairValue_im (a : Numerator) (D : ℕ) :
    (rationalPairValue a D).im = (a.2 : ℝ) / (D : ℝ) := by simp [rationalPairValue]

theorem roundedPair_error (a : Numerator) (D M : ℕ) (hD : 0 < D) :
    ‖value (roundedPair a D M) M - rationalPairValue a D‖ ≤ 2 / (2 : ℝ) ^ M := by
  have hr := roundRational_error a.1 D M hD
  have hi := roundRational_error a.2 D M hD
  have hn := Complex.norm_le_abs_re_add_abs_im (value (roundedPair a D M) M - rationalPairValue a D)
  simp only [Complex.sub_re, Complex.sub_im, value_re, value_im, roundedPair,
    rationalPairValue_re, rationalPairValue_im] at hn
  exact hn.trans ((add_le_add hr.le hi.le).trans_eq (by ring))

theorem roundedPair_norm_le (a : Numerator) (D M : ℕ) (hD : 0 < D) :
    ‖value (roundedPair a D M) M‖ ≤ ‖rationalPairValue a D‖ := by
  have hr := (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mpr (roundRational_magnitude a.1 D M hD)
  have hi := (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mpr (roundRational_magnitude a.2 D M hD)
  simp only [sq_abs] at hr hi
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [Complex.sq_norm, Complex.sq_norm]
  simp only [Complex.normSq_apply, value_re, value_im, roundedPair,
    rationalPairValue_re, rationalPairValue_im]
  simpa only [pow_two] using add_le_add hr hi

theorem rationalPairValue_shrink (a : Numerator) (M K : ℕ) :
    rationalPairValue a (2 ^ M + 48 * K) =
      value a M / (((1 + 48 * (K : ℝ) / (2 : ℝ) ^ M) : ℝ) : ℂ) := by
  apply Complex.ext
  · simp only [rationalPairValue_re, Complex.div_ofReal_re, value_re, fixedValue,
      Nat.cast_add, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat]
    field_simp
  · simp only [rationalPairValue_im, Complex.div_ofReal_im, value_im, fixedValue,
      Nat.cast_add, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat]
    field_simp

/-- Literal numerator-pair endpoint for the numerical stream implementation. -/
theorem roundPair_safe (a : Numerator) (M K : ℕ) (z : ℂ) (hz : ‖z‖ ≤ 1)
    (he : ‖value a M - z‖ ≤ 48 * (K : ℝ) / (2 : ℝ) ^ M) :
    ‖value (roundRational a.1 (2 ^ M + 48 * K) M,
      roundRational a.2 (2 ^ M + 48 * K) M) M‖ ≤ 1 ∧
    ‖value (roundRational a.1 (2 ^ M + 48 * K) M,
      roundRational a.2 (2 ^ M + 48 * K) M) M - z‖ ≤
        2 * (48 * (K : ℝ) / (2 : ℝ) ^ M) + 2 / (2 : ℝ) ^ M := by
  have hD : 0 < 2 ^ M + 48 * K := by positivity
  have hs := shrink_stability (value a M) z (48 * (K : ℝ) / (2 : ℝ) ^ M) (by positivity) hz he
  rw [← rationalPairValue_shrink] at hs
  change ‖value (roundedPair a (2 ^ M + 48 * K) M) M‖ ≤ 1 ∧ _
  refine ⟨(roundedPair_norm_le a _ M hD).trans hs.1, ?_⟩
  have ht := norm_sub_triangle (value (roundedPair a (2 ^ M + 48 * K) M) M)
    (rationalPairValue a (2 ^ M + 48 * K)) z
  have hr := roundedPair_error a _ M hD
  exact ht.trans (by linarith [hs.2])

theorem wire_budget_eq_shrink (m K : ℕ) :
    12 * (K : ℝ) * BinaryAlgebraicUnaryUpdate.delta m =
      48 * (K : ℝ) / (2 : ℝ) ^ (m + 2) := by
  rw [BinaryAlgebraicUnaryUpdate.delta, pow_add]
  norm_num
  ring

theorem roundPair_safe_wire_budget (a : Numerator) (m T K : ℕ) (hTK : T ≤ K)
    (z : ℂ) (hz : ‖z‖ ≤ 1)
    (he : ‖value a (m+2) - z‖ ≤ 12 * (T : ℝ) * BinaryAlgebraicUnaryUpdate.delta m) :
    ‖value (roundRational a.1 (2 ^ (m+2) + 48 * K) (m+2),
      roundRational a.2 (2 ^ (m+2) + 48 * K) (m+2)) (m+2)‖ ≤ 1 ∧
    ‖value (roundRational a.1 (2 ^ (m+2) + 48 * K) (m+2),
      roundRational a.2 (2 ^ (m+2) + 48 * K) (m+2)) (m+2) - z‖ ≤
        2 * (12 * (K : ℝ) * BinaryAlgebraicUnaryUpdate.delta m) + 2 / (2 : ℝ) ^ (m+2) := by
  have hTK' : (T : ℝ) ≤ K := by exact_mod_cast hTK
  have hbudget : ‖value a (m+2) - z‖ ≤ 48 * (K : ℝ) / (2 : ℝ) ^ (m+2) := by
    rw [← wire_budget_eq_shrink]
    have hd := (BinaryAlgebraicUnaryUpdate.delta_pos m).le
    nlinarith
  simpa only [← wire_budget_eq_shrink] using roundPair_safe a (m+2) K z hz hbudget

end
end AdditiveDichotomyRebuild.ProductSimulationError
