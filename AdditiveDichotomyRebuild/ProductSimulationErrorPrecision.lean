import AdditiveDichotomyRebuild.ProductSimulationErrorRounding

/-! A linear precision request suffices for the full product-state error
budget. Width, gate count and requested inverse accuracy may all be bounded
by the physical input length `K`. -/
namespace AdditiveDichotomyRebuild.ProductSimulationError

open BinaryAlgebraicUnaryUpdate
noncomputable section

def endpointBudget (n K m : ℕ) : ℝ :=
  (n : ℝ) * (2 * (12 * (K : ℝ) * delta m) + 4 / (2 : ℝ) ^ (m+2)) +
    2 / (2 : ℝ) ^ (m+2)

theorem endpointBudget_le_polynomial (n K m : ℕ) (hn : n ≤ K) :
    endpointBudget n K m ≤ (24 * (K : ℝ) ^ 2 + K + 1) * delta m := by
  have he : endpointBudget n K m = (24 * (n : ℝ) * K + n + 1/2) * delta m := by
    unfold endpointBudget delta
    rw [pow_add]
    norm_num
    ring
  rw [he]
  apply mul_le_mul_of_nonneg_right _ (delta_pos m).le
  have hn' : (n : ℝ) ≤ K := by exact_mod_cast hn
  have hmul := mul_le_mul_of_nonneg_right hn' (Nat.cast_nonneg K : (0 : ℝ) ≤ _)
  nlinarith

theorem precision_power_bound (K m : ℕ) (hm : 3 * K + 5 ≤ m) :
    (24 * (K : ℝ) ^ 2 + K + 1) * ((K : ℝ) + 1) ≤ (2 : ℝ) ^ m := by
  have hk : (K : ℝ) + 1 ≤ (2 : ℝ) ^ K := by
    exact_mod_cast (Nat.succ_le_of_lt (Nat.lt_two_pow_self : K < 2 ^ K))
  have hk3 := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (K : ℝ)+1) hk 3
  have hsmall : (24 * (K : ℝ) ^ 2 + K + 1) * ((K : ℝ) + 1) ≤ 32 * ((K : ℝ) + 1) ^ 3 := by
    nlinarith [pow_nonneg (Nat.cast_nonneg K : (0 : ℝ) ≤ _) 3, sq_nonneg (K : ℝ), (Nat.cast_nonneg K : (0 : ℝ) ≤ _)]
  have he : 32 * ((2 : ℝ) ^ K) ^ 3 = (2 : ℝ) ^ (3 * K + 5) := by
    rw [pow_add, Nat.mul_comm 3 K, pow_mul]
    norm_num
    ring
  calc
    _ ≤ 32 * ((K : ℝ) + 1) ^ 3 := hsmall
    _ ≤ 32 * ((2 : ℝ) ^ K) ^ 3 := by nlinarith
    _ = (2 : ℝ) ^ (3 * K + 5) := he
    _ ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hm

/-- This one numerical condition ensures both the induction invariant
`12Kδ ≤ 1` and the final complete-endpoint error `≤ 1/(a+1)`. -/
theorem linear_precision_sufficient (n a K m : ℕ) (hn : n ≤ K) (ha : a ≤ K)
    (hm : 3 * K + 5 ≤ m) :
    12 * (K : ℝ) * delta m ≤ 1 ∧ endpointBudget n K m ≤ 1 / ((a : ℝ) + 1) := by
  have hp := precision_power_bound K m hm
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hP : 0 ≤ 24 * (K : ℝ)^2 + K + 1 := by positivity
  have hsq : (K : ℝ) ≤ (K : ℝ)^2 := by exact_mod_cast (show K ≤ K^2 by simpa only [pow_two] using Nat.le_mul_self K)
  have hlinear : 12 * (K : ℝ) ≤ 24 * (K : ℝ)^2 + K + 1 := by nlinarith
  have hden : 0 < (2 : ℝ)^m := by positivity
  constructor
  · unfold delta
    rw [mul_one_div]
    apply (div_le_one hden).mpr
    have hPbound : 24 * (K : ℝ)^2 + K + 1 ≤
        (24 * (K : ℝ)^2 + K + 1) * ((K : ℝ)+1) := by nlinarith
    exact hlinear.trans (hPbound.trans hp)
  · apply (endpointBudget_le_polynomial n K m hn).trans
    have ha' : (a : ℝ) ≤ K := by exact_mod_cast ha
    have hnum : (24 * (K : ℝ)^2 + K + 1) * ((a : ℝ)+1) ≤ (2 : ℝ)^m :=
      (mul_le_mul_of_nonneg_left (by linarith : (a : ℝ)+1 ≤ (K : ℝ)+1) hP).trans hp
    rw [delta, mul_one_div]
    exact (div_le_div_iff₀ hden (by positivity : 0 < (a : ℝ)+1)).mpr (by simpa using hnum)

end
end AdditiveDichotomyRebuild.ProductSimulationError
