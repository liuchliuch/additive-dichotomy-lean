import Mathlib
import AdditiveDichotomyRebuild.CoherentExcitationDecay

/-!
# Exact symmetric-power dimension weights and cap integration

This checks the polynomial prefactor in the source's coherent measure, and
converts actual pointwise exponential cap bounds to vanishing weighted
integrals. It does not assume or prove the sphere resolution of identity.
-/

namespace AdditiveDichotomyRebuild.CoherentDimensionBounds

open MeasureTheory Filter
open scoped Topology

/-- For one-site dimension `d + 1`, this is exactly the source factor D_n. -/
def coherentDimension (d n : ℕ) : ℕ := (n + d).choose d

theorem coherentDimension_le (d n : ℕ) :
    coherentDimension d n ≤ (n + 1) ^ d :=
  Nat.choose_add_le_add_one_pow n d

theorem coherentDimension_le_two_mul (d n : ℕ) (hn : 1 ≤ n) :
    (coherentDimension d n : ℝ) ≤ (2 : ℝ) ^ d * (n : ℝ) ^ d := by
  have h : coherentDimension d n ≤ (2 * n) ^ d :=
    (coherentDimension_le d n).trans (Nat.pow_le_pow_left (by omega) d)
  exact_mod_cast (by simpa only [mul_pow] using h)

theorem coherentDimension_mul_exp_tendsto_zero (d : ℕ) (c : ℝ) (hc : 0 < c) :
    Tendsto (fun n : ℕ => (coherentDimension d n : ℝ) * Real.exp (-c * n))
      atTop (𝓝 0) := by
  have ht := (CoherentExcitationDecay.polynomial_mul_exp_neg_tendsto_zero d c hc).const_mul
    ((2 : ℝ) ^ d)
  apply squeeze_zero' (Filter.Eventually.of_forall (fun n => by positivity)) _ (by simpa using ht)
  filter_upwards [eventually_ge_atTop 1] with n hn
  simpa only [mul_assoc, neg_mul] using
    mul_le_mul_of_nonneg_right (coherentDimension_le_two_mul d n hn) (Real.exp_pos (-c * n)).le

variable {α : Type*} [MeasurableSpace α]

/-- Actual set integrals of a nonnegative bounded cap density. No mass
normalization or coherent-resolution identity is used in this estimate. -/
theorem cap_integral_le (μ : Measure α) [IsProbabilityMeasure μ]
    (S : Set α) (hS : MeasurableSet S) {f : α → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ x, 0 ≤ f x) (hb : ∀ x ∈ S, f x ≤ C) :
    ∫ x in S, f x ∂μ ≤ C := by
  have hbound : ∀ᵐ x ∂μ.restrict S, ‖f x‖ ≤ C := by
    filter_upwards [ae_restrict_mem hS] with x hx
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hf x)] using hb x hx
  have h := norm_integral_le_of_norm_le_const hbound
  have hm : (μ.restrict S).real Set.univ ≤ 1 := by
    simpa only [Measure.real, Measure.restrict_apply_univ, measure_univ, ENNReal.toReal_one]
      using (measureReal_mono (Set.subset_univ S) : μ.real S ≤ μ.real Set.univ)
  have h1 : (∫ x in S, f x ∂μ) ≤ (μ.restrict S).real Set.univ * C := by
    exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs, mul_comm] using h)
  exact h1.trans (by nlinarith)

/-- The literal dimension-weighted cap integrals vanish for a uniform,
eventually exponential overlap bound. The probability measure can vary
with n; construction of the source's invariant sphere measure is separate. -/
theorem dimension_weighted_cap_integral_tendsto_zero
    (μ : ℕ → Measure α) [∀ n, IsProbabilityMeasure (μ n)]
    (S : Set α) (hS : MeasurableSet S) (f : ℕ → α → ℝ) (d : ℕ) (c : ℝ) (hc : 0 < c)
    (hf : ∀ n x, 0 ≤ f n x)
    (hb : ∀ᶠ n in atTop, ∀ x ∈ S, f n x ≤ Real.exp (-c * n)) :
    Tendsto (fun n => (coherentDimension d n : ℝ) * ∫ x in S, f n x ∂μ n)
      atTop (𝓝 0) := by
  apply squeeze_zero'
    (Filter.Eventually.of_forall (fun n =>
      mul_nonneg (Nat.cast_nonneg _) (integral_nonneg (hf n)))) _
    (coherentDimension_mul_exp_tendsto_zero d c hc)
  filter_upwards [hb] with n hn
  exact mul_le_mul_of_nonneg_left
    (cap_integral_le (μ n) S hS (Real.exp_pos _).le (hf n) hn) (Nat.cast_nonneg _)

end AdditiveDichotomyRebuild.CoherentDimensionBounds
