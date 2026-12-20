import AdditiveDichotomyRebuild.ComputationalBitModel

/-! Real error of truncating a signed rational after a unary-specified
number of binary fractional digits. These are mathematical specifications;
the executable quotient is supplied by the finite machines in the wrapper. -/
namespace AdditiveDichotomyRebuild.RationalToDyadic

open ComputationalBitModel

def approximation (numerator : ℤ) (denominator precision : ℕ) : ComputationalBitModel.Dyadic :=
  (decide (numerator < 0), numerator.natAbs * 2 ^ precision / denominator, precision)

theorem natural_truncation_error (a d m : ℕ) (hd : 0 < d) :
    |((a * 2 ^ m / d : ℕ) : ℝ) / 2 ^ m - (a : ℝ) / d| < 1 / (2 : ℝ) ^ m := by
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  have hpr : (0 : ℝ) < 2 ^ m := pow_pos (by norm_num) _
  have hdiv := Nat.mod_add_div (a * 2 ^ m) d
  have hmod := Nat.mod_lt (a * 2 ^ m) hd
  have hmodr : ((a * 2 ^ m % d : ℕ) : ℝ) < d := by exact_mod_cast hmod
  have hidentity : ((a * 2 ^ m % d : ℕ) : ℝ) + (d : ℝ) * (a * 2 ^ m / d : ℕ) =
      (a : ℝ) * 2 ^ m := by exact_mod_cast hdiv
  have he : (a : ℝ) / d - ((a * 2 ^ m / d : ℕ) : ℝ) / 2 ^ m =
      ((a * 2 ^ m % d : ℕ) : ℝ) / ((d : ℝ) * 2 ^ m) := by
    field_simp
    nlinarith [hidentity]
  have hnonneg : 0 ≤ (a : ℝ) / d - ((a * 2 ^ m / d : ℕ) : ℝ) / 2 ^ m := by
    rw [he]
    positivity
  rw [abs_of_nonpos (by linarith), neg_sub, he]
  apply (div_lt_iff₀ (mul_pos hdr hpr)).mpr
  have hc : (1 / (2 : ℝ) ^ m) * ((d : ℝ) * 2 ^ m) = d := by field_simp
  rw [hc]
  exact hmodr

/-- Strict dyadic truncation error, with no normalization requirement on
the raw fraction and no coprimality requirement on its two components. -/
theorem approximation_error (numerator : ℤ) (denominator precision : ℕ)
    (hd : 0 < denominator) :
    |(approximation numerator denominator precision).value -
      (numerator : ℝ) / denominator| < 1 / (2 : ℝ) ^ precision := by
  let sign : ℝ := if decide (numerator < 0) then -1 else 1
  have hs : |sign| = 1 := by unfold sign; split_ifs <;> norm_num
  have hz : (numerator : ℝ) = sign * numerator.natAbs := by
    cases numerator with
    | ofNat n => simp [sign]
    | negSucc n => simp [sign]
  have he : (approximation numerator denominator precision).value -
      (numerator : ℝ) / denominator =
      sign * ((((numerator.natAbs * 2 ^ precision / denominator : ℕ) : ℝ) / 2 ^ precision) -
        (numerator.natAbs : ℝ) / denominator) := by
    dsimp only [approximation, ComputationalBitModel.Dyadic.value]
    rw [hz]
    change sign * _ / _ - sign * _ / _ = _
    ring
  rw [he, abs_mul, hs, one_mul]
  exact natural_truncation_error numerator.natAbs denominator precision hd

theorem approximation_error_le (numerator : ℤ) (denominator precision : ℕ)
    (hd : 0 < denominator) :
    |(approximation numerator denominator precision).value -
      (numerator : ℝ) / denominator| ≤ (2 : ℝ) ^ (-(precision : ℤ)) := by
  have h := (approximation_error numerator denominator precision hd).le
  simpa only [zpow_neg, zpow_natCast, one_div] using h

end AdditiveDichotomyRebuild.RationalToDyadic
