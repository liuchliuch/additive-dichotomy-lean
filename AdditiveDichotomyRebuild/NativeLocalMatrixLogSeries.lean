import AdditiveDichotomyRebuild.NativeLocalMatrixLog

namespace AdditiveDichotomyRebuild.NativeLocalMatrixLog

noncomputable section
open Filter
open scoped Topology
variable {A : Type*} [CStarAlgebra A]

theorem norm_logTerm_le (X : A) (n : ℕ) :
    ‖((-1) ^ (n + 1) / n : ℂ) • X ^ n‖ ≤ ‖X‖ ^ n := by
  rcases n with _ | n
  · simp
  rw [norm_smul, norm_div, norm_pow, norm_neg, norm_one, one_pow,
    Complex.norm_natCast, one_div]
  have hi : ((↑(n + 1) : ℝ))⁻¹ ≤ 1 := by
    apply inv_le_one_of_one_le₀
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
  calc
    ((↑(n + 1) : ℝ))⁻¹ * ‖X ^ (n + 1)‖ ≤ 1 * ‖X‖ ^ (n + 1) := by
      gcongr
      exact norm_pow_le' X (by omega)
    _ = _ := one_mul _

theorem summable_logTerms (X : A) (hX : ‖X‖ < 1) :
    Summable (fun n : ℕ => ((-1) ^ (n + 1) / n : ℂ) • X ^ n) := by
  exact Summable.of_norm_bounded
    (summable_geometric_of_lt_one (norm_nonneg X) hX) (norm_logTerm_le X)

theorem taylor_tendsto_principalLog (U : A) [IsStarNormal U]
    (hU : ‖U - 1‖ ≤ 1 / 2) :
    Tendsto (fun k : ℕ => logTaylor (k + 1) (U - 1)) atTop (𝓝 (principalLog U)) := by
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg (U - 1))
    (lt_of_le_of_lt hU (by norm_num : (1 / 2 : ℝ) < 1))
  have hp : Tendsto (fun k : ℕ => 2 * ‖U - 1‖ ^ (k + 1)) atTop (𝓝 0) := by
    simpa only [pow_succ, mul_zero, zero_mul] using (ht.mul_const ‖U - 1‖).const_mul 2
  have hd : Tendsto (fun k : ℕ => principalLog U - logTaylor (k + 1) (U - 1))
      atTop (𝓝 0) := by
    apply squeeze_zero_norm _ hp
    intro k
    apply (norm_principalLog_sub_taylor_le U hU k).trans
    exact div_le_self (by positivity) (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k))
  simpa only [sub_sub_cancel, sub_zero] using
    (tendsto_const_nhds (x := principalLog U)).sub hd

/-- The CFC principal logarithm equals Mathlib's explicit Banach-algebra log
series throughout the fixed chart. -/
theorem principalLog_eq_normedSpace_log (U : A) [IsStarNormal U]
    (hU : ‖U - 1‖ ≤ 1 / 2) : principalLog U = NormedSpace.log U := by
  have hs := summable_logTerms (U - 1)
    (lt_of_le_of_lt hU (by norm_num : (1 / 2 : ℝ) < 1))
  have ht := hs.hasSum.tendsto_sum_nat
  have hts := ht.comp (tendsto_add_atTop_nat 1)
  have he := tendsto_nhds_unique (taylor_tendsto_principalLog U hU) hts
  simpa only [NormedSpace.log_eq_tsum ℂ, logTaylor] using he

/-- Absolute convergence, with the actual principal log as sum. -/
theorem hasSum_logTerms (U : A) [IsStarNormal U] (hU : ‖U - 1‖ ≤ 1 / 2) :
    HasSum (fun n : ℕ => ((-1) ^ (n + 1) / n : ℂ) • (U - 1) ^ n)
      (principalLog U) := by
  rw [principalLog_eq_normedSpace_log U hU, NormedSpace.log_eq_tsum ℂ]
  exact (summable_logTerms (U - 1) (lt_of_le_of_lt hU (by norm_num))).hasSum

/-- The same local chart stated directly for Mathlib's power-series logarithm;
unitarity supplies normality, so no spectral or log-chart hypothesis is exposed. -/
theorem unitary_log_chart (U : A) (hu : U ∈ unitary A) (hU : ‖U - 1‖ ≤ 1 / 2) :
    NormedSpace.exp (NormedSpace.log U) = U ∧
    star (NormedSpace.log U) = -NormedSpace.log U ∧
    ‖NormedSpace.log U‖ ≤ (3 / 2) * ‖U - 1‖ ∧
    ‖NormedSpace.log U - (U - 1)‖ ≤ ‖U - 1‖ ^ 2 ∧
    ‖NormedSpace.log U - ((U - 1) - (1 / 2 : ℂ) • (U - 1) ^ 2)‖ ≤
      (2 / 3) * ‖U - 1‖ ^ 3 := by
  let := isStarNormal_of_mem_unitary hu
  rw [← principalLog_eq_normedSpace_log U hU]
  exact ⟨exp_principalLog U (lt_of_le_of_lt hU (by norm_num)),
    star_principalLog U hu, norm_principalLog_le U hU,
    quadratic_error U hU, cubic_error U hU⟩

theorem unitary_log_nonscalar (U : A) (hu : U ∈ unitary A)
    (hU : ‖U - 1‖ ≤ 1 / 2) (hns : ¬IsScalar U) : ¬IsScalar (NormedSpace.log U) := by
  let := isStarNormal_of_mem_unitary hu
  rw [← principalLog_eq_normedSpace_log U hU]
  exact principalLog_nonscalar U (lt_of_le_of_lt hU (by norm_num)) hns

end
end AdditiveDichotomyRebuild.NativeLocalMatrixLog
