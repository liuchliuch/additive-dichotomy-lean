import AdditiveDichotomyRebuild.FiniteTablePrecision

/-!
# Linear bit precision for a fixed library

The positive coordinate separation determines K independently of
the width n, circuit length L, and requested accuracy. For dyadic
accuracy index m, the precision `(K+1)n + L + m + 7` suffices for the
per-entry error bound. This is a precision estimate independent of
the cost of computing algebraic numbers.
-/

namespace AdditiveDichotomyRebuild.FixedDyadicPrecision

open FiniteTablePrecision

noncomputable section

def dyadicStep (B : ℕ) : ℝ := 1 / (2 : ℝ) ^ B

def precisionBits (K n L m : ℕ) : ℕ := K * n + n + L + m + 7

theorem dyadicStep_pos (B : ℕ) : 0 < dyadicStep B := by
  unfold dyadicStep
  positivity

theorem exists_fixed_separation_bits {c : ℝ} (hc : 0 < c) :
    ∃ K : ℕ, dyadicStep K ≤ c ^ 2 := by
  obtain ⟨K, hK⟩ := exists_nat_gt ((c ^ 2)⁻¹)
  have hp : (K : ℝ) < (2 : ℝ) ^ K := by exact_mod_cast (Nat.lt_two_pow_self : K < 2 ^ K)
  have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc
  have hbound : (c ^ 2)⁻¹ ≤ (2 : ℝ) ^ K := hK.le.trans hp.le
  have hm := mul_le_mul_of_nonneg_left hbound hc2.le
  rw [mul_inv_cancel₀ hc2.ne'] at hm
  refine ⟨K, ?_⟩
  unfold dyadicStep
  exact (div_le_iff₀ (by positivity : 0 < (2 : ℝ) ^ K)).mpr (by nlinarith)

theorem size_le_two_pow (n L : ℕ) :
    (n : ℝ) + L + 1 ≤ (2 : ℝ) ^ (n + L) := by
  have h : n + L + 1 ≤ 2 ^ (n + L) := Nat.succ_le_of_lt (Nat.lt_two_pow_self : n + L < 2 ^ (n + L))
  exact_mod_cast h

theorem dyadicStep_precisionBits (K n L m : ℕ) :
    dyadicStep (precisionBits K n L m) =
      (dyadicStep K) ^ n * dyadicStep m / (128 * (2 : ℝ) ^ (n + L)) := by
  unfold dyadicStep precisionBits
  simp only [pow_add, pow_mul, one_div_pow]
  norm_num
  field_simp

/-- The explicit dyadic local error is sufficient for the actual product
numerator/denominator budget, with d=c^(2n)/2 from coordinate separation. -/
theorem dyadicStep_le_entryBudget {c η : ℝ} (hc : 0 < c)
    {K m : ℕ} (hK : dyadicStep K ≤ c ^ 2) (hm : dyadicStep m ≤ η)
    (n L : ℕ) :
    dyadicStep (precisionBits K n L m) ≤
      entryBudget n L η (c ^ (2 * n) / 2) := by
  have hη : 0 ≤ η := (dyadicStep_pos m).le.trans hm
  have hpower : (dyadicStep K) ^ n ≤ (c ^ 2) ^ n :=
    pow_le_pow_left₀ (dyadicStep_pos K).le hK n
  have hprod : (dyadicStep K) ^ n * dyadicStep m ≤ c ^ (2 * n) * η := by
    rw [pow_mul]
    exact mul_le_mul hpower hm (dyadicStep_pos m).le (by positivity)
  have hden : 0 < 128 * ((n : ℝ) + L + 1) := by positivity
  have hdenle : 128 * ((n : ℝ) + L + 1) ≤ 128 * (2 : ℝ) ^ (n + L) :=
    mul_le_mul_of_nonneg_left (size_le_two_pow n L) (by norm_num)
  rw [dyadicStep_precisionBits]
  calc
    _ ≤ (c ^ (2 * n) * η) / (128 * (2 : ℝ) ^ (n + L)) :=
      div_le_div_of_nonneg_right hprod (by positivity)
    _ ≤ (c ^ (2 * n) * η) / (128 * ((n : ℝ) + L + 1)) :=
      div_le_div_of_nonneg_left (by positivity) hden hdenle
    _ = entryBudget n L η (c ^ (2 * n) / 2) := by
      unfold entryBudget
      field_simp
      ring

/-- The library-dependent constant is chosen outside all varying input
parameters. No uniform frame-finding or algebraic arithmetic cost is hidden. -/
theorem fixed_library_precision {c : ℝ} (hc : 0 < c) :
    ∃ K : ℕ, ∀ (n L m : ℕ) (η : ℝ), dyadicStep m ≤ η →
      dyadicStep (precisionBits K n L m) ≤ entryBudget n L η (c ^ (2 * n) / 2) := by
  obtain ⟨K, hK⟩ := exists_fixed_separation_bits hc
  exact ⟨K, fun n L m η hη => dyadicStep_le_entryBudget hc hK hη n L⟩

theorem precisionBits_linear_bound (K n L m : ℕ) :
    precisionBits K n L m ≤ (K + 1) * (n + L + m + 7) := by
  have h := Nat.mul_le_mul_left K (show n ≤ n + L + m + 7 by omega)
  unfold precisionBits
  nlinarith

end
end AdditiveDichotomyRebuild.FixedDyadicPrecision
