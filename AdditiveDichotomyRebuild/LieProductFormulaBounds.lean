import AdditiveDichotomyRebuild.WeakCompressionBounds

/-!
# Quantitative Lie product formula in the Hilbert operator norm

These are analytic estimates for actual Banach exponentials of bounded
skew-adjoint operators. They do not assert a native circuit compiler or a
verified polynomial-time simulation algorithm.
-/

namespace AdditiveDichotomyRebuild.LieProductFormulaBounds

open WeakCompressionBounds

noncomputable section

section Banach
variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

/-- A derived first-order displacement bound for the actual exponential. -/
theorem norm_exp_sub_one_le (X : R) (hX : ‖X‖ ≤ 1) :
    ‖NormedSpace.exp X - 1‖ ≤ 2 * ‖X‖ := by
  have hid : NormedSpace.exp X - 1 = (NormedSpace.exp X - 1 - X) + X := by abel
  rw [hid]
  calc
    _ ≤ ‖NormedSpace.exp X - 1 - X‖ + ‖X‖ := norm_add_le _ _
    _ ≤ ‖X‖ ^ 2 + ‖X‖ := add_le_add (norm_exp_sub_one_sub_le_sq X hX) le_rfl
    _ ≤ 2 * ‖X‖ := by nlinarith [norm_nonneg X]

/-- Local sum error, derived by expanding only the quadratic remainders. -/
theorem exp_mul_exp_error (X Y : R) (hsmall : ‖X‖ + ‖Y‖ ≤ 1) :
    ‖NormedSpace.exp X * NormedSpace.exp Y - NormedSpace.exp (X + Y)‖ ≤
      3 * (‖X‖ + ‖Y‖) ^ 2 := by
  have hx : ‖X‖ ≤ 1 := by linarith [norm_nonneg Y]
  have hy : ‖Y‖ ≤ 1 := by linarith [norm_nonneg X]
  have hid : NormedSpace.exp X * NormedSpace.exp Y - NormedSpace.exp (X + Y) =
      (NormedSpace.exp X - 1) * (NormedSpace.exp Y - 1) +
      (NormedSpace.exp X - 1 - X) + (NormedSpace.exp Y - 1 - Y) -
      (NormedSpace.exp (X + Y) - 1 - (X + Y)) := by noncomm_ring
  rw [hid]
  calc
    _ ≤ (‖(NormedSpace.exp X - 1) * (NormedSpace.exp Y - 1)‖ +
        ‖NormedSpace.exp X - 1 - X‖) + ‖NormedSpace.exp Y - 1 - Y‖ +
        ‖NormedSpace.exp (X + Y) - 1 - (X + Y)‖ := by
      exact (norm_sub_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
    _ ≤ ((2 * ‖X‖) * (2 * ‖Y‖) + ‖X‖ ^ 2) + ‖Y‖ ^ 2 + ‖X + Y‖ ^ 2 := by
      gcongr
      · exact (norm_mul_le _ _).trans (mul_le_mul (norm_exp_sub_one_le X hx)
          (norm_exp_sub_one_le Y hy) (norm_nonneg _) (by positivity))
      · exact norm_exp_sub_one_sub_le_sq X hx
      · exact norm_exp_sub_one_sub_le_sq Y hy
      · exact norm_exp_sub_one_sub_le_sq _ ((norm_add_le X Y).trans hsmall)
    _ ≤ 3 * (‖X‖ + ‖Y‖) ^ 2 := by
      have hn := norm_add_le X Y
      have hs : ‖X + Y‖ ^ 2 ≤ (‖X‖ + ‖Y‖) ^ 2 := by gcongr
      nlinarith [sq_nonneg (‖X‖ - ‖Y‖)]

end Banach

section Hilbert
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Real sums remain actual skew-adjoint operators. -/
theorem add_skewAdjoint (A B : E →L[ℂ] E)
    (hA : A ∈ skewAdjoint (E →L[ℂ] E)) (hB : B ∈ skewAdjoint (E →L[ℂ] E)) :
    A + B ∈ skewAdjoint (E →L[ℂ] E) := (skewAdjoint _).add_mem hA hB

/-- Products of actual contractive flows are contractive. -/
theorem contraction_mul_norm (U V : E →L[ℂ] E) (hU : ‖U‖ ≤ 1) (hV : ‖V‖ ≤ 1) :
    ‖U * V‖ ≤ 1 :=
  (norm_mul_le U V).trans ((mul_le_mul hU hV (norm_nonneg _) zero_le_one).trans (by norm_num))

/-- The two elementary flows form a genuine unitary product. -/
theorem sum_step_mem_unitary (A B : E →L[ℂ] E)
    (hA : A ∈ skewAdjoint (E →L[ℂ] E)) (hB : B ∈ skewAdjoint (E →L[ℂ] E)) (t : ℝ) :
    NormedSpace.exp (t • A) * NormedSpace.exp (t • B) ∈ unitary (E →L[ℂ] E) := by
  letI : NormedAlgebra ℚ (E →L[ℂ] E) := .restrictScalars ℚ ℂ _
  exact (unitary _).mul_mem
    (NormedSpace.exp_mem_unitary_of_mem_skewAdjoint (real_smul_skewAdjoint A hA t))
    (NormedSpace.exp_mem_unitary_of_mem_skewAdjoint (real_smul_skewAdjoint B hB t))

/-- Local first-order product formula with a uniform explicit constant. -/
theorem sum_flow_error (A B : E →L[ℂ] E) (t : ℝ)
    (ht : |t| * (‖A‖ + ‖B‖) ≤ 1) :
    ‖NormedSpace.exp (t • A) * NormedSpace.exp (t • B) -
      NormedSpace.exp (t • (A + B))‖ ≤ 3 * t ^ 2 * (‖A‖ + ‖B‖) ^ 2 := by
  have hn : ‖t • A‖ + ‖t • B‖ = |t| * (‖A‖ + ‖B‖) := by
    simp only [norm_smul, Real.norm_eq_abs]; ring
  have h := exp_mul_exp_error (t • A) (t • B) (by rw [hn]; exact ht)
  rw [← smul_add, hn] at h
  simpa only [mul_pow, sq_abs, mul_assoc] using h

/-- Fixed-time quantitative Lie product formula, with no local-error oracle.
Both signs of real time and zero-dimensional Hilbert spaces are included. -/
theorem repeated_sum_flow_error (A B : E →L[ℂ] E)
    (hA : A ∈ skewAdjoint (E →L[ℂ] E)) (hB : B ∈ skewAdjoint (E →L[ℂ] E))
    (t : ℝ) (r : ℕ) (hr : 0 < r) (hsmall : |t| * (‖A‖ + ‖B‖) ≤ (r : ℝ)) :
    ‖(NormedSpace.exp ((t / r) • A) * NormedSpace.exp ((t / r) • B)) ^ r -
      NormedSpace.exp (t • (A + B))‖ ≤ 3 * t ^ 2 * (‖A‖ + ‖B‖) ^ 2 / r := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hs : |t / (r : ℝ)| * (‖A‖ + ‖B‖) ≤ 1 := by
    rw [abs_div, abs_of_pos hr', div_mul_eq_mul_div]
    exact (div_le_one hr').2 hsmall
  have he := sum_flow_error A B (t / r) hs
  have hp := contraction_pow_error
    (NormedSpace.exp ((t / r) • A) * NormedSpace.exp ((t / r) • B))
    (NormedSpace.exp ((t / r) • (A + B)))
    (contraction_mul_norm _ _
      (skew_exp_norm_le_one _ (real_smul_skewAdjoint A hA _))
      (skew_exp_norm_le_one _ (real_smul_skewAdjoint B hB _)))
    (skew_exp_norm_le_one _ (real_smul_skewAdjoint _ (add_skewAdjoint A B hA hB) _)) r
  rw [flow_div_pow _ t r hr] at hp
  refine hp.trans ((mul_le_mul_of_nonneg_left he hr'.le).trans_eq ?_)
  field_simp

end Hilbert
end
end AdditiveDichotomyRebuild.LieProductFormulaBounds
