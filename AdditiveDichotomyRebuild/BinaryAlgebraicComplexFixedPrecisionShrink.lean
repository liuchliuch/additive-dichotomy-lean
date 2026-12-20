import AdditiveDichotomyRebuild.BinaryAlgebraicComplexFixedPrecisionCoordinates

/-! Disk-safe common-precision rounding. Exact contraction by
`1 + 4 / 2^M` precedes coordinatewise toward-zero rounding. The contraction
and the final norm bound are proved from the actual rounding formulas. -/
namespace AdditiveDichotomyRebuild.BinaryAlgebraicComplexFixedPrecision

open ComputationalBitModel BinaryIntegerArithmetic
open BinaryComplexFixedPrecision (Numerator value)
open BinaryDyadicFixedPrecision (fixedValue signedValue_real)
noncomputable section

theorem norm_sub_triangle (a b c : ℂ) : ‖a - c‖ ≤ ‖a - b‖ + ‖b - c‖ := by
  simpa only [dist_eq_norm] using dist_triangle a b c

def roundRational (z : ℤ) (denominator precision : ℕ) : ℤ :=
  signedNumerator (RationalToDyadic.approximation z denominator precision)

theorem roundRational_error (z : ℤ) (denominator precision : ℕ) (hd : 0 < denominator) :
    |fixedValue (roundRational z denominator precision) precision - (z : ℝ) / denominator| <
      1 / (2 : ℝ) ^ precision := by
  rw [roundRational, signedNumerator_value (RationalToDyadic.approximation z denominator precision) precision rfl]
  exact RationalToDyadic.approximation_error z denominator precision hd

theorem abs_signedValue_real (s : Bool) (n : ℕ) : |(signedValue s n : ℝ)| = (n : ℝ) := by
  cases s <;> simp [signedValue]

theorem roundRational_magnitude (z : ℤ) (denominator precision : ℕ) (hd : 0 < denominator) :
    |fixedValue (roundRational z denominator precision) precision| ≤ |(z : ℝ) / denominator| := by
  have hd' : (0 : ℝ) < denominator := by exact_mod_cast hd
  have hp : (0 : ℝ) < 2 ^ precision := pow_pos (by norm_num) _
  have hq := Nat.div_mul_le_self (z.natAbs * 2 ^ precision) denominator
  have hq' : ((z.natAbs * 2 ^ precision / denominator : ℕ) : ℝ) * denominator ≤
      (z.natAbs : ℝ) * 2 ^ precision := by exact_mod_cast hq
  have hz : |(z : ℝ)| = (z.natAbs : ℝ) := by
    simpa only [Int.cast_natCast, Int.cast_abs] using
      congrArg (fun n : ℤ => (n : ℝ)) (Int.natCast_natAbs z).symm
  simp only [roundRational, signedNumerator, RationalToDyadic.approximation, fixedValue,
    abs_div, abs_of_pos hp, abs_of_pos hd', abs_signedValue_real, hz]
  exact (div_le_div_iff₀ hp hd').mpr hq'

def shrinkPair (a : Numerator) (precision : ℕ) : Numerator :=
  (roundRational a.1 (2 ^ precision + 4) precision,
   roundRational a.2 (2 ^ precision + 4) precision)

def unroundedShrink (a : Numerator) (precision : ℕ) : ℂ :=
  (((a.1 : ℝ) / ((2 : ℝ) ^ precision + 4) : ℝ) : ℂ) +
    (((a.2 : ℝ) / ((2 : ℝ) ^ precision + 4) : ℝ) : ℂ) * Complex.I

@[simp] theorem unroundedShrink_re (a : Numerator) (precision : ℕ) :
    (unroundedShrink a precision).re = (a.1 : ℝ) / ((2 : ℝ) ^ precision + 4) := by
  simp only [unroundedShrink, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
@[simp] theorem unroundedShrink_im (a : Numerator) (precision : ℕ) :
    (unroundedShrink a precision).im = (a.2 : ℝ) / ((2 : ℝ) ^ precision + 4) := by
  simp only [unroundedShrink, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_add]

theorem unroundedShrink_eq (a : Numerator) (precision : ℕ) :
    unroundedShrink a precision = value a precision / ((1 + 4 / (2 : ℝ) ^ precision : ℝ) : ℂ) := by
  apply Complex.ext
  · simp only [unroundedShrink_re, Complex.div_ofReal_re, BinaryComplexFixedPrecision.value_re, fixedValue]
    field_simp
  · simp only [unroundedShrink_im, Complex.div_ofReal_im, BinaryComplexFixedPrecision.value_im, fixedValue]
    field_simp

theorem shrinkPair_error (a : Numerator) (precision : ℕ) :
    ‖value (shrinkPair a precision) precision - unroundedShrink a precision‖ < 2 / (2 : ℝ) ^ precision := by
  have hr := roundRational_error a.1 (2 ^ precision + 4) precision (by positivity)
  have hi := roundRational_error a.2 (2 ^ precision + 4) precision (by positivity)
  simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat] at hr hi
  have hn := Complex.norm_le_abs_re_add_abs_im (value (shrinkPair a precision) precision - unroundedShrink a precision)
  simp only [Complex.sub_re, Complex.sub_im, BinaryComplexFixedPrecision.value_re,
    BinaryComplexFixedPrecision.value_im, shrinkPair, unroundedShrink_re, unroundedShrink_im] at hn
  exact hn.trans_lt ((add_lt_add hr hi).trans_eq (by ring))

theorem shrinkPair_norm_le (a : Numerator) (precision : ℕ) :
    ‖value (shrinkPair a precision) precision‖ ≤ ‖unroundedShrink a precision‖ := by
  have hr := roundRational_magnitude a.1 (2 ^ precision + 4) precision (by positivity)
  have hi := roundRational_magnitude a.2 (2 ^ precision + 4) precision (by positivity)
  simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat] at hr hi
  have hr2 := (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mpr hr
  have hi2 := (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mpr hi
  simp only [sq_abs] at hr2 hi2
  have hsq : ‖value (shrinkPair a precision) precision‖ ^ 2 ≤ ‖unroundedShrink a precision‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm]
    simp only [Complex.normSq_apply, BinaryComplexFixedPrecision.value_re,
      BinaryComplexFixedPrecision.value_im, shrinkPair, unroundedShrink_re, unroundedShrink_im]
    simpa only [pow_two] using add_le_add hr2 hi2
  nlinarith [norm_nonneg (value (shrinkPair a precision) precision), norm_nonneg (unroundedShrink a precision)]

theorem shrink_stability (w z : ℂ) (δ : ℝ) (hδ : 0 ≤ δ) (hz : ‖z‖ ≤ 1)
    (he : ‖w - z‖ ≤ δ) :
    ‖w / ((1 + δ : ℝ) : ℂ)‖ ≤ 1 ∧ ‖w / ((1 + δ : ℝ) : ℂ) - z‖ ≤ 2 * δ := by
  have hp : (0 : ℝ) < 1 + δ := by linarith
  have hw : ‖w‖ ≤ 1 + δ := by
    have h := norm_add_le (w - z) z
    simp only [sub_add_cancel] at h
    linarith
  have hu : ‖w / ((1 + δ : ℝ) : ℂ)‖ ≤ 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp]
    exact (div_le_one hp).mpr hw
  have hc : ((1 + δ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have heq : w / ((1 + δ : ℝ) : ℂ) - w = -(δ : ℂ) * (w / ((1 + δ : ℝ) : ℂ)) := by
    field_simp [hc]
    push_cast
    ring
  have hchange : ‖w / ((1 + δ : ℝ) : ℂ) - w‖ ≤ δ := by
    rw [heq, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hδ]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hu hδ
  exact ⟨hu, (norm_sub_triangle (w / ((1 + δ : ℝ) : ℂ)) w z).trans (by linarith)⟩

theorem shrinkPair_safe (a : Numerator) (precision : ℕ) (z : ℂ) (hz : ‖z‖ ≤ 1)
    (he : ‖value a precision - z‖ ≤ 4 / (2 : ℝ) ^ precision) :
    ‖value (shrinkPair a precision) precision‖ ≤ 1 ∧
      ‖value (shrinkPair a precision) precision - z‖ ≤
        2 * (4 / (2 : ℝ) ^ precision) + 2 / (2 : ℝ) ^ precision := by
  have hs := shrink_stability (value a precision) z (4 / (2 : ℝ) ^ precision) (by positivity) hz he
  rw [← unroundedShrink_eq] at hs
  refine ⟨(shrinkPair_norm_le a precision).trans hs.1, ?_⟩
  have hr := (shrinkPair_error a precision).le
  exact (norm_sub_triangle (value (shrinkPair a precision) precision) (unroundedShrink a precision) z).trans
    (by linarith [hs.2])

end
end AdditiveDichotomyRebuild.BinaryAlgebraicComplexFixedPrecision
