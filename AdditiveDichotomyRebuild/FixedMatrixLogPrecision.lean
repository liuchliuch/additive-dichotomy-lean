import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic

/-! A fixed matrix dimension only contributes a fixed additive precision
constant.  The actual input length determines linear binary precision and
the number of Taylor terms. -/
namespace AdditiveDichotomyRebuild.FixedMatrixLogPrecision

noncomputable section
set_option maxHeartbeats 1500000

def C (d : ℕ) : ℝ := 3 * (d : ℝ) ^ 2 + 2 * (d : ℝ) ^ 3

def δ (m : ℕ) : ℝ := 1 / (2 : ℝ) ^ m

theorem δ_eq_zpow (m : ℕ) : δ m = (2 : ℝ) ^ (-(m : ℤ)) := by
  rw [zpow_neg, zpow_natCast]
  simp only [δ, one_div]

def basePrecision (L c : ℕ) : ℕ := 3 * L + c + 10
def workingPrecision (L c : ℕ) : ℕ := basePrecision L c + 2
def terms (L : ℕ) : ℕ := L + 4

theorem exists_exponent (d : ℕ) : ∃ c : ℕ, C d ≤ (2 : ℝ) ^ c := by
  obtain ⟨c, hc⟩ := pow_unbounded_of_one_lt (C d) (by norm_num : (1 : ℝ) < 2)
  exact ⟨c, hc.le⟩

def coefficientExponent (d : ℕ) : ℕ := Classical.choose (exists_exponent d)

theorem coefficient_le_two_pow (d : ℕ) : C d ≤ (2 : ℝ) ^ coefficientExponent d :=
  Classical.choose_spec (exists_exponent d)

theorem d_sq_le_C (d : ℕ) : (d : ℝ) ^ 2 ≤ C d := by
  unfold C
  have : (0 : ℝ) ≤ (d : ℝ) ^ 3 := by positivity
  nlinarith [sq_nonneg (d : ℝ)]

theorem length_add_five_le (L : ℕ) : (L : ℝ) + 5 ≤ 8 * (2 : ℝ) ^ L := by
  have hL : (L : ℝ) + 1 ≤ (2 : ℝ) ^ L := by
    exact_mod_cast (Nat.succ_le_of_lt (Nat.lt_two_pow_self : L < 2 ^ L))
  have hp : (1 : ℝ) ≤ 2 ^ L := one_le_pow₀ (by norm_num)
  linarith

theorem pow_basePrecision (L c : ℕ) :
    (2 : ℝ) ^ basePrecision L c = 1024 * ((2 : ℝ) ^ L) ^ 3 * (2 : ℝ) ^ c := by
  unfold basePrecision
  rw [pow_add, pow_add, Nat.mul_comm 3 L, pow_mul]
  norm_num
  ring

/-- Rounding at `M ≥ b` is bounded using the same physical base precision. -/
theorem coefficient_error_le (d b M : ℕ) (hM : b ≤ M) :
    (d : ℝ) ^ 2 * δ b + 2 * (d : ℝ) ^ 2 / (2 : ℝ) ^ M +
      2 * (d : ℝ) ^ 3 / (2 : ℝ) ^ M ≤ C d / (2 : ℝ) ^ b := by
  have hp : (2 : ℝ) ^ b ≤ 2 ^ M := pow_le_pow_right₀ (by norm_num) hM
  have hpb : (0 : ℝ) < 2 ^ b := by positivity
  have h1 : 2 * (d : ℝ) ^ 2 / (2 : ℝ) ^ M ≤ 2 * (d : ℝ) ^ 2 / (2 : ℝ) ^ b := by
    exact div_le_div_of_nonneg_left (by positivity) hpb hp
  have h2 : 2 * (d : ℝ) ^ 3 / (2 : ℝ) ^ M ≤ 2 * (d : ℝ) ^ 3 / (2 : ℝ) ^ b := by
    exact div_le_div_of_nonneg_left (by positivity) hpb hp
  unfold δ C
  calc
    _ ≤ (d : ℝ) ^ 2 * (1 / (2 : ℝ) ^ b) +
        2 * (d : ℝ) ^ 2 / (2 : ℝ) ^ b + 2 * (d : ℝ) ^ 3 / (2 : ℝ) ^ b :=
      add_le_add (add_le_add (le_refl _) h1) h2
    _ = _ := by ring

/-- The base matrix perturbation is inside the logarithm's small ball. -/
theorem linear_precision_small (d L c : ℕ) (hc : C d ≤ (2 : ℝ) ^ c) :
    (d : ℝ) ^ 2 * δ (basePrecision L c) ≤ 1 / 2 := by
  have hd : (d : ℝ) ^ 2 ≤ (2 : ℝ) ^ c := (d_sq_le_C d).trans hc
  have hp : (2 : ℝ) ^ (c + 1) ≤ 2 ^ basePrecision L c :=
    pow_le_pow_right₀ (by norm_num) (by unfold basePrecision; omega)
  rw [pow_succ] at hp
  unfold δ
  rw [mul_one_div]
  exact (div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ basePrecision L c)).mpr
    (by nlinarith)

theorem weighted_coefficient_le (L c : ℕ) :
    ((L : ℝ) + 5) * (2 : ℝ) ^ c / (2 : ℝ) ^ basePrecision L c ≤
      1 / (2 * (2 : ℝ) ^ L) := by
  have hL := length_add_five_le L
  have hp : (1 : ℝ) ≤ 2 ^ L := one_le_pow₀ (by norm_num)
  have hp23 : ((2 : ℝ) ^ L) ^ 2 ≤ ((2 : ℝ) ^ L) ^ 3 :=
    pow_le_pow_right₀ hp (by omega)
  have hs := mul_le_mul_of_nonneg_right hL
    (by positivity : (0 : ℝ) ≤ 2 * (2 : ℝ) ^ L * (2 : ℝ) ^ c)
  apply (div_le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ basePrecision L c)
    (by positivity : (0 : ℝ) < 2 * (2 : ℝ) ^ L)).mpr
  rw [one_mul, pow_basePrecision]
  calc
    _ ≤ 16 * ((2 : ℝ) ^ L) ^ 2 * (2 : ℝ) ^ c := by nlinarith [hs]
    _ ≤ 16 * ((2 : ℝ) ^ L) ^ 3 * (2 : ℝ) ^ c :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp23 (by norm_num))
        (by positivity)
    _ ≤ _ := by gcongr; norm_num

theorem tail_le_half (L : ℕ) : δ (terms L) ≤ 1 / (2 * (2 : ℝ) ^ L) := by
  unfold δ terms
  rw [pow_add]
  norm_num
  have hp : (0 : ℝ) ≤ ((2 : ℝ) ^ L)⁻¹ := by positivity
  nlinarith

/-- Taylor truncation, base approximation and each rounded matrix
coefficient fit inside the requested binary accuracy. -/
theorem linear_precision_error (d L c : ℕ) (hc : C d ≤ (2 : ℝ) ^ c) :
    δ (terms L) + ((terms L : ℕ) + 1 : ℝ) *
      ((d : ℝ) ^ 2 * δ (basePrecision L c) +
        2 * (d : ℝ) ^ 2 / (2 : ℝ) ^ workingPrecision L c +
        2 * (d : ℝ) ^ 3 / (2 : ℝ) ^ workingPrecision L c) ≤ δ L := by
  have hi := coefficient_error_le d (basePrecision L c) (workingPrecision L c)
    (by unfold workingPrecision; omega)
  have hi' : (d : ℝ) ^ 2 * δ (basePrecision L c) +
      2 * (d : ℝ) ^ 2 / (2 : ℝ) ^ workingPrecision L c +
      2 * (d : ℝ) ^ 3 / (2 : ℝ) ^ workingPrecision L c ≤
      (2 : ℝ) ^ c / (2 : ℝ) ^ basePrecision L c :=
    hi.trans ((div_le_div_iff_of_pos_right (by positivity)).mpr hc)
  have hw := mul_le_mul_of_nonneg_left hi'
    (by positivity : (0 : ℝ) ≤ ((terms L : ℕ) + 1 : ℝ))
  have he : ((terms L : ℕ) + 1 : ℝ) = (L : ℝ) + 5 := by simp [terms]; ring
  rw [he] at hw
  have hw' : ((terms L : ℕ) + 1 : ℝ) *
      ((d : ℝ) ^ 2 * δ (basePrecision L c) +
        2 * (d : ℝ) ^ 2 / (2 : ℝ) ^ workingPrecision L c +
        2 * (d : ℝ) ^ 3 / (2 : ℝ) ^ workingPrecision L c) ≤
      1 / (2 * (2 : ℝ) ^ L) := by
    rw [he]
    exact hw.trans (by simpa only [mul_div_assoc] using weighted_coefficient_le L c)
  calc
    _ ≤ 1 / (2 * (2 : ℝ) ^ L) + 1 / (2 * (2 : ℝ) ^ L) :=
      add_le_add (tail_le_half L) hw'
    _ = δ L := by unfold δ; ring

theorem chosen_precision_small (d L : ℕ) :
    (d : ℝ) ^ 2 * δ (basePrecision L (coefficientExponent d)) ≤ 1 / 2 :=
  linear_precision_small d L (coefficientExponent d) (coefficient_le_two_pow d)

theorem chosen_precision_error (d L : ℕ) :
    δ (terms L) + ((terms L : ℕ) + 1 : ℝ) *
      ((d : ℝ) ^ 2 * δ (basePrecision L (coefficientExponent d)) +
        2 * (d : ℝ) ^ 2 / (2 : ℝ) ^ workingPrecision L (coefficientExponent d) +
        2 * (d : ℝ) ^ 3 / (2 : ℝ) ^ workingPrecision L (coefficientExponent d)) ≤ δ L :=
  linear_precision_error d L (coefficientExponent d) (coefficient_le_two_pow d)

end
end AdditiveDichotomyRebuild.FixedMatrixLogPrecision
