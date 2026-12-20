import AdditiveDichotomyRebuild.BinaryDyadicModulusError

/-! Rounding a dyadic square root without expanding its binary exponent.
Only the unary precision contributes to the materialized power of four. -/
namespace AdditiveDichotomyRebuild.BinaryDyadicSquareRoot

open ComputationalBitModel

def positiveMagnitude (d : ComputationalBitModel.Dyadic) : ℕ := if d.1 then 0 else d.2.1

def scaledRadicand (d : ComputationalBitModel.Dyadic) (m : ℕ) : ℕ :=
  positiveMagnitude d * (1 + d.2.2 % 2) * 4 ^ m

def resultExponent (d : ComputationalBitModel.Dyadic) (m : ℕ) : ℕ := m + d.2.2 / 2 + d.2.2 % 2

def approximation (d : ComputationalBitModel.Dyadic) (m : ℕ) : ComputationalBitModel.Dyadic :=
  (false, Nat.sqrt (scaledRadicand d m), resultExponent d m)

noncomputable def target (d : ComputationalBitModel.Dyadic) : ℝ := Real.sqrt (max 0 d.value)

theorem target_sq (d : ComputationalBitModel.Dyadic) :
    target d ^ 2 = (positiveMagnitude d : ℝ) / (2 : ℝ) ^ d.2.2 := by
  rw [target, Real.sq_sqrt (le_max_left 0 d.value)]
  rcases d with ⟨s, n, e⟩
  cases s
  · simp [positiveMagnitude, Dyadic.value, max_eq_right (by positivity : (0:ℝ) ≤ (n:ℝ) / 2^e)]
  · have hn : -(n : ℝ) / 2 ^ e ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg n)) (by positivity)
    simp [positiveMagnitude, Dyadic.value, max_eq_left hn]

theorem scaled_target_sq (d : ComputationalBitModel.Dyadic) (m : ℕ) :
    (target d * (2 : ℝ) ^ resultExponent d m) ^ 2 = (scaledRadicand d m : ℝ) := by
  rw [mul_pow, target_sq]
  have hfour : (4 : ℝ) ^ m = ((2 : ℝ) ^ m) ^ 2 := by
    rw [← pow_mul, Nat.mul_comm m 2, pow_mul]
    norm_num
  have hden : (2 : ℝ) ^ d.2.2 = ((2 : ℝ) ^ (d.2.2 / 2)) ^ 2 * (2 : ℝ) ^ (d.2.2 % 2) := by
    rw [← pow_mul, ← pow_add]
    congr 1
    omega
  simp only [resultExponent, scaledRadicand, Nat.cast_mul, Nat.cast_pow, Nat.cast_add,
    Nat.cast_one, Nat.cast_ofNat]
  rw [hden, hfour]
  simp only [pow_add]
  rcases Nat.mod_two_eq_zero_or_one d.2.2 with hr | hr
  · simp only [hr, pow_zero, Nat.cast_zero, add_zero, mul_one]
    field_simp
  · simp only [hr, pow_one, Nat.cast_one]
    field_simp
    ring

theorem approximation_nonnegative (d : ComputationalBitModel.Dyadic) (m : ℕ) :
    0 ≤ (approximation d m).value := by
  simp only [approximation, Dyadic.value, Bool.false_eq_true, ite_false, one_mul]
  positivity

theorem approximation_error (d : ComputationalBitModel.Dyadic) (m : ℕ) :
    |(approximation d m).value - Real.sqrt (max 0 d.value)| ≤ (2 : ℝ) ^ (-(m : ℤ)) := by
  let N := scaledRadicand d m
  let q : ℝ := 2 ^ resultExponent d m
  let t : ℝ := target d * q
  have hq : 0 < q := by dsimp [q]; positivity
  have ht : 0 ≤ t := by dsimp [t, target]; positivity
  have ht2 : t ^ 2 = (N : ℝ) := scaled_target_sq d m
  have hlo : (Nat.sqrt N : ℝ) ^ 2 ≤ (N : ℝ) := by exact_mod_cast Nat.sqrt_le' N
  have hhi : (N : ℝ) < ((Nat.sqrt N : ℝ) + 1) ^ 2 := by exact_mod_cast Nat.lt_succ_sqrt' N
  have hr : 0 ≤ (Nat.sqrt N : ℝ) := Nat.cast_nonneg _
  have hlo' : (Nat.sqrt N : ℝ) ≤ t := by nlinarith
  have hhi' : t < (Nat.sqrt N : ℝ) + 1 := by nlinarith
  have hv : (approximation d m).value = (Nat.sqrt N : ℝ) / q := by
    simp only [approximation, Dyadic.value, Bool.false_eq_true, ite_false, one_mul, N, q]
  have hval : (Nat.sqrt N : ℝ) / q ≤ target d := (div_le_iff₀ hq).mpr hlo'
  change |(approximation d m).value - target d| ≤ _
  rw [hv, abs_of_nonpos (sub_nonpos.mpr hval)]
  have herror : -((Nat.sqrt N : ℝ) / q - target d) < 1 / q := by
    apply (lt_div_iff₀ hq).mpr
    have hdiv : (Nat.sqrt N : ℝ) / q * q = (Nat.sqrt N : ℝ) := div_mul_cancel₀ _ hq.ne'
    dsimp [t] at hhi'
    nlinarith
  have hpow : (2 : ℝ) ^ m ≤ q := by
    dsimp [q]
    exact pow_le_pow_right₀ (by norm_num) (by simp only [resultExponent]; omega)
  have hbound : 1 / q ≤ (2 : ℝ) ^ (-(m : ℤ)) := by
    rw [zpow_neg, zpow_natCast, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) hpow
  exact herror.le.trans hbound

end AdditiveDichotomyRebuild.BinaryDyadicSquareRoot
