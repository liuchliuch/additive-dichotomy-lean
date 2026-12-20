import AdditiveDichotomyRebuild.SparseDegreeArithmetic
import AdditiveDichotomyRebuild.ExceptionalThresholdStability

/-! Applying exact dyadic resonance to the two multiplicity obstructions in
the residual finite-tower argument. The underlying finite-group numerical
classification is an explicit input. -/
namespace AdditiveDichotomyRebuild.NativeResidualSymmetryArithmetic

open Filter SparseDegreeArithmetic ExceptionalThresholdStability
open scoped Topology

/-- The finite list in the product-ray argument has full correction
`0`, `-2/3`, or `-1`. One discarded copy already moves every such
correction below the entire exact resonance range. -/
theorem positive_defect_impossible
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (B : ℝ)
    (r : ℕ) {h : ℕ} (hh : 0 < h) {c : ℝ} (hc : 0 < c)
    {d : ℕ → ℝ} {a : ℝ} (ha : a ≤ 0) (w : ℕ → ℕ)
    (hd : ∀ᶠ k in atTop, d k = c * (2 : ℝ) ^ (r + h * k) + (a - w k))
    (he : Tendsto (fun k => (a - w k : ℝ) / (2 : ℝ) ^ (r + h * k)) atTop (𝓝 0))
    (hnum : ∀ᶠ k in atTop, NumericDegreeAlternatives P B (d k)) :
    ¬ (∀ᶠ k in atTop, 0 < w k) := by
  intro hpos
  apply not_eventually_large_error P hP B r hh hc hd he hnum
  filter_upwards [hpos] with k hk
  have hw : (1 : ℝ) ≤ w k := by exact_mod_cast hk
  rw [abs_of_nonpos (by linarith)]
  linarith

private theorem exp_eventually_lt_mul_pow (κ c b : ℝ) (hb : 0 < b)
    (hκ : κ < Real.log b) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, Real.exp (κ * n) < c * b ^ n := by
  have ht : Tendsto (fun n : ℕ => (Real.log b - κ) * (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (sub_pos.mpr hκ)
  have hlim : Tendsto (fun n : ℕ => Real.exp (-((Real.log b - κ) * n)))
      atTop (𝓝 0) := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ht)
  filter_upwards [hlim.eventually (gt_mem_nhds hc)] with n hn
  have hpow : Real.exp (Real.log b * n) = b ^ n := by
    rw [mul_comm, Real.exp_nat_mul, Real.exp_log hb]
  have heq : Real.exp (κ * n) =
      Real.exp (-((Real.log b - κ) * n)) * b ^ n := by
    rw [← hpow, ← Real.exp_add]
    congr 1
    ring
  rw [heq]
  exact mul_lt_mul_of_pos_right hn (pow_pos hb _)

/-- A positive exponential character correction beats the actual
subexponential discarded multiplicity along any fixed width progression. -/
theorem positive_character_correction_impossible
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (B : ℝ)
    (r : ℕ) {h : ℕ} (hh : 0 < h) {c t b : ℝ} (hc : 0 < c)
    (ht : 0 < t) (hb : 1 < b) {d R : ℕ → ℝ} {w : ℕ → ℕ}
    (hw : Subexponential w)
    (hR : ∀ᶠ k in atTop, t * b ^ (r + h * k) ≤ R k)
    (hd : ∀ᶠ k in atTop, d k = c * (2 : ℝ) ^ (r + h * k) + (R k - w (r + h * k)))
    (he : Tendsto (fun k => (R k - w (r + h * k) : ℝ) / (2 : ℝ) ^ (r + h * k))
      atTop (𝓝 0))
    (hnum : ∀ᶠ k in atTop, NumericDegreeAlternatives P B (d k)) : False := by
  apply not_eventually_large_error P hP B r hh hc hd he hnum
  let κ := Real.log b / 2
  have hκ : 0 < κ := half_pos (Real.log_pos hb)
  have hwidth := progression_tendsto r hh
  have hsmall := hwidth.eventually
    (exp_eventually_lt_mul_pow κ (t / 2) b (zero_lt_one.trans hb) (half_lt_self (Real.log_pos hb))
      (half_pos ht))
  have hlarge := hwidth.eventually
    ((tendsto_pow_atTop_atTop_of_one_lt hb).const_mul_atTop (half_pos ht)
      |>.eventually_gt_atTop (2 / 3))
  filter_upwards [hwidth.eventually (hw κ hκ), hsmall, hlarge, hR] with k hwk hsmallk hlargek hRk
  have hpos : (2 / 3 : ℝ) < R k - w (r + h * k) := by linarith
  exact hpos.trans_le (le_abs_self _)

end AdditiveDichotomyRebuild.NativeResidualSymmetryArithmetic
