import AdditiveDichotomyRebuild.RationalToDyadic

/-! Common-precision signed dyadics. Scaling is charged by unary precision;
rounding divides a signed numerator toward zero. Multiplication rounds back
to the same precision and has a strict one-unit-in-the-last-place error. -/
namespace AdditiveDichotomyRebuild.BinaryDyadicFixedPrecision

open ComputationalBitModel BinaryIntegerArithmetic

def truncateValue (z : ℤ) (precision : ℕ) : ℤ :=
  signedValue (decide (z < 0)) (z.natAbs / 2 ^ precision)

noncomputable def fixedValue (z : ℤ) (precision : ℕ) : ℝ := (z : ℝ) / 2 ^ precision

def multiplyValue (a b : ℤ) (precision : ℕ) : ℤ := truncateValue (a * b) precision

def dyadicOfFixed (z : ℤ) (precision : ℕ) : ComputationalBitModel.Dyadic :=
  (decide (z < 0), z.natAbs, precision)

theorem signedValue_real (s : Bool) (n : ℕ) :
    (signedValue s n : ℝ) = (if s then -1 else 1) * (n : ℝ) := by
  cases s <;> simp [signedValue]

theorem dyadicOfFixed_value (z : ℤ) (precision : ℕ) :
    (dyadicOfFixed z precision).value = fixedValue z precision := by
  change (if decide (z < 0) then -1 else 1) * (z.natAbs : ℝ) / 2 ^ precision = _
  rw [← signedValue_real, signedValue_canonical]
  rfl

theorem truncateValue_natAbs (z : ℤ) (precision : ℕ) :
    (truncateValue z precision).natAbs = z.natAbs / 2 ^ precision := by
  unfold truncateValue
  cases h : decide (z < 0)
  · rfl
  · change Int.natAbs (-((z.natAbs / 2 ^ precision : ℕ) : ℤ)) = _
    rw [Int.natAbs_neg]
    rfl

theorem truncateValue_natAbs_le (z : ℤ) (precision : ℕ) :
    (truncateValue z precision).natAbs ≤ z.natAbs := by
  rw [truncateValue_natAbs]
  exact Nat.div_le_self _ _

theorem multiplyValue_natAbs_le (a b : ℤ) (precision : ℕ) :
    (multiplyValue a b precision).natAbs ≤ a.natAbs * b.natAbs := by
  simpa only [multiplyValue, Int.natAbs_mul] using truncateValue_natAbs_le (a * b) precision

theorem truncateValue_error (z : ℤ) (precision : ℕ) :
    |(truncateValue z precision : ℝ) - (z : ℝ) / 2 ^ precision| < 1 := by
  have h := RationalToDyadic.approximation_error z (2 ^ precision) 0 (by positivity)
  rw [truncateValue, signedValue_real]
  simpa [RationalToDyadic.approximation, ComputationalBitModel.Dyadic.value] using h

/-- Product rounding at a common precision loses strictly less than one
dyadic unit; no arbitrary binary-exponent alignment operation is assumed. -/
theorem multiplyValue_error (a b : ℤ) (precision : ℕ) :
    |fixedValue (multiplyValue a b precision) precision -
      fixedValue a precision * fixedValue b precision| < 1 / (2 : ℝ) ^ precision := by
  have h := truncateValue_error (a * b) precision
  have hp : (0 : ℝ) < 2 ^ precision := pow_pos (by norm_num) _
  have he : fixedValue (multiplyValue a b precision) precision -
      fixedValue a precision * fixedValue b precision =
      ((truncateValue (a * b) precision : ℝ) - ((a * b : ℤ) : ℝ) / 2 ^ precision) / 2 ^ precision := by
    simp only [fixedValue, multiplyValue, Int.cast_mul]
    ring
  rw [he, abs_div, abs_of_pos hp]
  exact div_lt_div_of_pos_right h hp

/-- A rounded multiplication cannot increase the exact product magnitude. -/
theorem multiplyValue_magnitude (a b : ℤ) (precision : ℕ) :
    |fixedValue (multiplyValue a b precision) precision| ≤
      |fixedValue a precision| * |fixedValue b precision| := by
  have hq := Nat.div_mul_le_self (a.natAbs * b.natAbs) (2 ^ precision)
  have hqr : ((a.natAbs * b.natAbs / 2 ^ precision : ℕ) : ℝ) * 2 ^ precision ≤
      (a.natAbs : ℝ) * b.natAbs := by exact_mod_cast hq
  have hp : (0 : ℝ) < 2 ^ precision := pow_pos (by norm_num) _
  have habs (z : ℤ) : |(z : ℝ)| = (z.natAbs : ℝ) := by
    simpa only [Int.cast_natCast, Int.cast_abs] using
      congrArg (fun n : ℤ => (n : ℝ)) (Int.natCast_natAbs z).symm
  simp only [fixedValue, abs_div, abs_of_pos hp, habs, multiplyValue,
    truncateValue_natAbs, Int.natAbs_mul]
  apply (div_le_iff₀ hp).mpr
  calc
    ((a.natAbs * b.natAbs / 2 ^ precision : ℕ) : ℝ) ≤
        (a.natAbs : ℝ) * b.natAbs / 2 ^ precision := (le_div_iff₀ hp).mpr hqr
    _ = _ := by field_simp

end AdditiveDichotomyRebuild.BinaryDyadicFixedPrecision
