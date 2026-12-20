import AdditiveDichotomyRebuild.BinaryDyadicFixedPrecisionMultiply
import AdditiveDichotomyRebuild.BinaryComplexRationalArithmetic

/-! Complex multiplication rounded toward zero at a shared precision.
The precision is unary. Coordinatewise rounding decreases the norm of the
exact product, which permits stable iteration on the closed unit disk. -/
namespace AdditiveDichotomyRebuild.BinaryComplexFixedPrecision

open ComputationalBitModel BinaryDyadicFixedPrecision BinaryIntegerArithmetic
noncomputable section

abbrev Numerator := ℤ × ℤ

def pairCodec : Codec Numerator := integerCodec.pair integerCodec

def value (a : Numerator) (m : ℕ) : ℂ :=
  (fixedValue a.1 m : ℂ) + (fixedValue a.2 m : ℂ) * Complex.I

@[simp] theorem value_re (a : Numerator) (m : ℕ) : (value a m).re = fixedValue a.1 m := by
  simp [value]

@[simp] theorem value_im (a : Numerator) (m : ℕ) : (value a m).im = fixedValue a.2 m := by
  simp [value]

def realProduct (a b : Numerator) : ℤ := a.1*b.1 - a.2*b.2
def imagProduct (a b : Numerator) : ℤ := a.1*b.2 + a.2*b.1

def multiply (a b : Numerator) (m : ℕ) : Numerator :=
  (truncateValue (realProduct a b) m, truncateValue (imagProduct a b) m)

theorem product_re (a b : Numerator) (m : ℕ) :
    (value a m * value b m).re = (realProduct a b : ℝ) / 2^m / 2^m := by
  simp only [Complex.mul_re, value_re, value_im, fixedValue, realProduct,
    Int.cast_sub, Int.cast_mul]
  ring

theorem product_im (a b : Numerator) (m : ℕ) :
    (value a m * value b m).im = (imagProduct a b : ℝ) / 2^m / 2^m := by
  simp only [Complex.mul_im, value_re, value_im, fixedValue, imagProduct,
    Int.cast_add, Int.cast_mul]
  ring

theorem truncate_scaled_error (z : ℤ) (m : ℕ) :
    |fixedValue (truncateValue z m) m - (z : ℝ) / 2^m / 2^m| < 1/(2:ℝ)^m := by
  have h := truncateValue_error z m
  have hp : (0:ℝ) < 2^m := by positivity
  have he : fixedValue (truncateValue z m) m - (z:ℝ)/2^m/2^m =
      ((truncateValue z m : ℝ)-(z:ℝ)/2^m)/2^m := by
    unfold fixedValue
    ring
  rw [he, abs_div, abs_of_pos hp]
  exact div_lt_div_of_pos_right h hp

theorem truncate_scaled_magnitude (z : ℤ) (m : ℕ) :
    |fixedValue (truncateValue z m) m| ≤ |(z : ℝ) / 2^m / 2^m| := by
  have h := multiplyValue_magnitude z 1 m
  simpa only [multiplyValue, mul_one, fixedValue, Int.cast_one, ← abs_mul,
    div_mul_div_comm, mul_one, div_div] using h

theorem multiply_error (a b : Numerator) (m : ℕ) :
    ‖value (multiply a b m) m - value a m * value b m‖ < 2/(2:ℝ)^m := by
  have hr := truncate_scaled_error (realProduct a b) m
  have hi := truncate_scaled_error (imagProduct a b) m
  have hn := Complex.norm_le_abs_re_add_abs_im (value (multiply a b m) m - value a m * value b m)
  simp only [Complex.sub_re, Complex.sub_im, value_re, value_im,
    product_re, product_im, multiply] at hn
  calc
    _ ≤ _ := hn
    _ < 1/(2:ℝ)^m + 1/(2:ℝ)^m := add_lt_add hr hi
    _ = _ := by ring

/-- The actual coordinatewise toward-zero rounding keeps all products
inside the unit disk whenever the exact inputs are in that disk. -/
theorem multiply_norm_le (a b : Numerator) (m : ℕ) :
    ‖value (multiply a b m) m‖ ≤ ‖value a m‖ * ‖value b m‖ := by
  have hr := truncate_scaled_magnitude (realProduct a b) m
  have hi := truncate_scaled_magnitude (imagProduct a b) m
  rw [← product_re] at hr
  rw [← product_im] at hi
  have hr2 := sq_le_sq₀ (abs_nonneg _) (abs_nonneg _) |>.mpr hr
  have hi2 := sq_le_sq₀ (abs_nonneg _) (abs_nonneg _) |>.mpr hi
  simp only [sq_abs] at hr2 hi2
  have hs : ‖value (multiply a b m) m‖^2 ≤ ‖value a m * value b m‖^2 := by
    rw [Complex.sq_norm, Complex.sq_norm]
    simp only [Complex.normSq_apply, value_re, value_im, multiply]
    simpa only [pow_two] using add_le_add hr2 hi2
  rw [← norm_mul]
  nlinarith [norm_nonneg (value (multiply a b m) m), norm_nonneg (value a m * value b m)]

theorem multiply_mem_unitDisk {a b : Numerator} {m : ℕ}
    (ha : ‖value a m‖ ≤ 1) (hb : ‖value b m‖ ≤ 1) :
    ‖value (multiply a b m) m‖ ≤ 1 := by
  apply (multiply_norm_le a b m).trans
  simpa using mul_le_mul ha hb (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1)

end
end AdditiveDichotomyRebuild.BinaryComplexFixedPrecision
