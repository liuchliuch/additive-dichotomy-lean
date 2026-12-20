import AdditiveDichotomyRebuild.WeakCompressionBounds

/-! Cubic tail bounds for the actual exponential of a real Banach algebra. -/
namespace AdditiveDichotomyRebuild.CubicExponentialRemainder

open scoped BigOperators
noncomputable section
variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

/-- The exact third-order exponential tail, derived from its power series. -/
theorem exp_sub_quadratic_eq_tsum (X : R) :
    NormedSpace.exp X - 1 - X - (1 / 2 : ℝ) • X ^ 2 =
      ∑' n : ℕ, ((n + 3).factorial : ℝ)⁻¹ • X ^ (n + 3) := by
  have h := (NormedSpace.expSeries_summable' (𝕂 := ℝ) X).sum_add_tsum_nat_add 3
  have hexp := congrFun (NormedSpace.exp_eq_tsum (𝔸 := R) ℝ) X
  rw [← hexp] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one,
    one_smul, pow_zero, pow_one] at h
  norm_num only [show Nat.factorial 2 = 2 from rfl, Nat.cast_ofNat] at h
  rw [← h]
  abel

/-- A cubic bound requiring no normalization of the norm of the identity. -/
theorem norm_exp_sub_quadratic_le_cube (X : R) (hX : ‖X‖ ≤ 1) :
    ‖NormedSpace.exp X - 1 - X - (1 / 2 : ℝ) • X ^ 2‖ ≤ 3 * ‖X‖ ^ 3 := by
  rw [exp_sub_quadratic_eq_tsum]
  have hn := (summable_nat_add_iff 3).2
    (NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) X)
  have hs : Summable (fun n : ℕ => (n.factorial : ℝ)⁻¹) := by
    simpa using (NormedSpace.expSeries_summable' (𝕂 := ℝ) (1 : ℝ))
  have hb (n : ℕ) : ‖((n + 3).factorial : ℝ)⁻¹ • X ^ (n + 3)‖ ≤
      (n.factorial : ℝ)⁻¹ * ‖X‖ ^ 3 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity :
      0 ≤ (((n + 3).factorial : ℝ)⁻¹))]
    have hp : ‖X‖ ^ (n + 3) ≤ ‖X‖ ^ 3 := by
      rw [pow_add]
      exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (norm_nonneg X) hX)
    have hf : ((n + 3).factorial : ℝ)⁻¹ ≤ (n.factorial : ℝ)⁻¹ := by
      apply inv_anti₀ (by positivity)
      exact_mod_cast Nat.factorial_le (show n ≤ n + 3 by omega)
    exact (mul_le_mul_of_nonneg_left ((norm_pow_le' X (by omega)).trans hp)
      (by positivity)).trans (mul_le_mul_of_nonneg_right hf (by positivity))
  calc
    _ ≤ ∑' n : ℕ, ‖((n + 3).factorial : ℝ)⁻¹ • X ^ (n + 3)‖ :=
      norm_tsum_le_tsum_norm hn
    _ ≤ ∑' n : ℕ, (n.factorial : ℝ)⁻¹ * ‖X‖ ^ 3 :=
      Summable.tsum_le_tsum hb hn (hs.mul_right _)
    _ = Real.exp 1 * ‖X‖ ^ 3 := by
      rw [tsum_mul_right]
      congr 1
      have he := congrFun (NormedSpace.exp_eq_tsum (𝔸 := ℝ) ℝ) 1
      simpa [Real.exp_eq_exp_ℝ] using he.symm
    _ ≤ 3 * ‖X‖ ^ 3 := mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le (by positivity)

end
end AdditiveDichotomyRebuild.CubicExponentialRemainder
