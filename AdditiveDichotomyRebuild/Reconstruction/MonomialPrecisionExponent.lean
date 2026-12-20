import AdditiveDichotomyRebuild.Reconstruction.MonomialDyadicBudget

/-! For `n` factors in the closed unit disk and a positive integer `k`, the
exponent `precisionExponent n k = 8 * n * k` suffices for a squared-modulus
error of at most `1 / k`. This polynomial choice of precision is computable
independently of the real coordinates. -/
namespace AdditiveDichotomyReconstruction.MonomialProductPrecision

def precisionExponent (n k : ℕ) : ℕ := 8 * n * k

theorem self_le_two_pow (b : ℕ) : b ≤ 2 ^ b := by
  induction b with
  | zero => norm_num
  | succ b ih =>
    have hp : 0 < 2 ^ b := pow_pos (by omega) b
    rw [pow_succ]
    omega

theorem precisionExponent_budget (n k : ℕ) (hk : 0 < k) :
    8 * (n : ℝ) ≤ (1 / (k : ℝ)) * dyadicDenom (precisionExponent n k) := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hN := self_le_two_pow (precisionExponent n k)
  have hR : (8 : ℝ) * n * k ≤ (2 : ℝ) ^ precisionExponent n k := by
    exact_mod_cast hN
  unfold dyadicDenom
  have h := (le_div_iff₀ hkR).2 hR
  simpa [one_div, div_eq_mul_inv, mul_comm] using h

/-- For k > 0, the requested error is 1/k. Empty lists are included. -/
theorem dyadic_probability_reciprocal (zs : List ℂ) (k : ℕ) (hk : 0 < k)
    (hz : ∀ z ∈ zs, ‖z‖ ≤ 1) :
    |‖productLeft (dyadicPairs (precisionExponent zs.length k) zs)‖ ^ 2 -
      ‖productRight (dyadicPairs (precisionExponent zs.length k) zs)‖ ^ 2| ≤
      1 / (k : ℝ) := by
  exact dyadicPairs_probability_error_le _ zs hz _
    (precisionExponent_budget zs.length k hk)

end AdditiveDichotomyReconstruction.MonomialProductPrecision
