import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic

/-! Dyadic rounding of rational inputs. For a pair of rational coordinates, the
output has a common denominator `2^b` and the sum of the absolute errors is
less than `2 / 2^b`. The rational pair is an input to the procedure. -/
namespace AdditiveDichotomyReconstruction.RationalRound

/-- Positive integer scale, represented exactly in rational arithmetic. -/
def scale (b : ℕ) : ℚ := 2 ^ b

def numerator (b : ℕ) (x : ℚ) : ℤ := ⌊scale b * x⌋

def roundDown (b : ℕ) (x : ℚ) : ℚ := numerator b x / scale b

theorem scale_pos (b : ℕ) : 0 < scale b := by
  exact pow_pos (by norm_num) b

theorem roundDown_le (b : ℕ) (x : ℚ) : roundDown b x ≤ x := by
  rw [roundDown, div_le_iff₀ (scale_pos b)]
  simpa [numerator, mul_comm] using Int.floor_le (scale b * x)

theorem roundDown_error (b : ℕ) (x : ℚ) :
    |x - roundDown b x| < 1 / scale b := by
  rw [abs_of_nonneg (sub_nonneg.mpr (roundDown_le b x))]
  apply (lt_div_iff₀ (scale_pos b)).2
  have h := Int.lt_floor_add_one (scale b * x)
  have he : roundDown b x * scale b = (numerator b x : ℚ) := by
    simp [roundDown, ne_of_gt (scale_pos b)]
  dsimp [numerator] at he
  nlinarith

/-- A concrete finite pair of rational coordinates, not an oracle for ℂ. -/
abbrev RationalComplex := ℚ × ℚ

def roundPair (b : ℕ) (z : RationalComplex) : RationalComplex :=
  (roundDown b z.1, roundDown b z.2)

theorem roundPair_error (b : ℕ) (z : RationalComplex) :
    |z.1 - (roundPair b z).1| + |z.2 - (roundPair b z).2| < 2 / scale b := by
  have hr := roundDown_error b z.1
  have hi := roundDown_error b z.2
  dsimp [roundPair]
  calc
    _ < 1 / scale b + 1 / scale b := add_lt_add hr hi
    _ = 2 / scale b := by ring

/-- Explicit storage certificate: both coordinates have integer numerators. -/
theorem roundPair_encoding (b : ℕ) (z : RationalComplex) :
    roundPair b z =
      ((numerator b z.1 : ℚ) / 2^b, (numerator b z.2 : ℚ) / 2^b) := by
  rfl

end AdditiveDichotomyReconstruction.RationalRound
