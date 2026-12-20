import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log

/-!
# An inverse-accuracy schedule for commutator refinement

An actual commutator correction has error at most `C * δ * sqrt δ` and
multiplies the word budget by a fixed natural number. A sufficiently fine
fixed initial net therefore gives a polynomial word budget in inverse
accuracy. The geometric schedule below is deliberately weaker than the
usual optimal Solovay--Kitaev schedule; it suffices for the paper's
polynomial inverse-accuracy control requirement.

This is the numerical scheduling step. It does not assert an encoded
compiler, compute matrix coordinates, or supply the initial net.
-/
namespace AdditiveDichotomyRebuild.CommutatorRefinementSchedule

noncomputable section

def dyadicError (ρ : ℝ) (n : ℕ) : ℝ := ρ / (2 : ℝ) ^ n

theorem dyadicError_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) (n : ℕ) :
    0 ≤ dyadicError ρ n := div_nonneg hρ (by positivity)

@[simp] theorem dyadicError_zero (ρ : ℝ) : dyadicError ρ 0 = ρ := by
  simp [dyadicError]

theorem dyadicError_succ (ρ : ℝ) (n : ℕ) :
    dyadicError ρ (n + 1) = dyadicError ρ n / 2 := by
  simp [dyadicError, pow_succ, div_mul_eq_div_div]

theorem dyadicError_le_initial {ρ : ℝ} (hρ : 0 ≤ ρ) (n : ℕ) :
    dyadicError ρ n ≤ ρ := by
  apply div_le_self hρ
  exact one_le_pow₀ (by norm_num)

theorem exists_initial_radius (C : ℝ) (hC : 0 ≤ C) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ C * Real.sqrt ρ ≤ 1 / 2 := by
  let r : ℝ := 1 / (2 * (C + 1))
  have hp : 0 < 2 * (C + 1) := by positivity
  have hr : 0 < r := by dsimp [r]; positivity
  have hr1 : r ≤ 1 := by
    dsimp [r]
    apply (div_le_iff₀ hp).mpr
    nlinarith
  have hcr : C * r ≤ 1 / 2 := by
    dsimp [r]
    rw [← mul_div_assoc, mul_one]
    apply (div_le_iff₀ hp).mpr
    nlinarith
  refine ⟨r ^ 2, sq_pos_of_pos hr, ?_, ?_⟩
  · nlinarith
  · simpa [Real.sqrt_sq hr.le] using hcr

theorem correction_gain {C ρ δ : ℝ} (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    (hδρ : δ ≤ ρ) (hsmall : C * Real.sqrt ρ ≤ 1 / 2) :
    C * δ * Real.sqrt δ ≤ δ / 2 := by
  have hs : C * Real.sqrt δ ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hδρ) hC).trans hsmall
  nlinarith

/-- The bound applies to the actual errors of any refinement procedure;
the numerical recurrence can include all its certified rounding errors
in the single already established constant `C`. -/
theorem refinement_error_bound (e : ℕ → ℝ) {C ρ : ℝ}
    (hC : 0 ≤ C) (hρ : 0 ≤ ρ) (hsmall : C * Real.sqrt ρ ≤ 1 / 2)
    (hzero : e 0 ≤ ρ) (hnonneg : ∀ n, 0 ≤ e n)
    (hstep : ∀ n, e (n + 1) ≤ C * e n * Real.sqrt (e n)) :
    ∀ n, e n ≤ dyadicError ρ n := by
  intro n
  induction n with
  | zero => simpa using hzero
  | succ n ih =>
      rw [dyadicError_succ]
      have hi : e n ≤ ρ := ih.trans (dyadicError_le_initial hρ n)
      exact (hstep n).trans ((correction_gain hC (hnonneg n) hi hsmall).trans
        (div_le_div_of_nonneg_right ih (by norm_num)))

/-- This is a computable natural-number schedule: at most a ceiling
binary logarithm of the requested inverse accuracy. -/
def refinementDepth (k : ℕ) : ℕ := Nat.clog 2 (k + 1)

theorem inverse_accuracy_le_power (k : ℕ) : k + 1 ≤ 2 ^ refinementDepth k :=
  Nat.le_pow_clog (by decide) _

theorem power_depth_le (k : ℕ) : 2 ^ refinementDepth k ≤ 2 * (k + 1) := by
  by_cases hk : k = 0
  · subst k
    norm_num [refinementDepth, Nat.clog_of_right_le_one]
  have hk1 : 1 < k + 1 := by omega
  have hd : 0 < refinementDepth k := Nat.clog_pos (by decide) hk1
  have hp : 2 ^ (refinementDepth k - 1) < k + 1 := by
    simpa [refinementDepth, Nat.pred_eq_sub_one] using
      (Nat.pow_pred_clog_lt_self (by decide : 1 < 2) hk1)
  calc
    2 ^ refinementDepth k = 2 ^ (refinementDepth k - 1) * 2 := by
      rw [← pow_succ, Nat.sub_add_cancel hd]
    _ ≤ 2 * (k + 1) := by omega

theorem dyadicError_at_depth {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (k : ℕ) :
    dyadicError ρ (refinementDepth k) ≤ 1 / (k + 1 : ℝ) := by
  have hk : (0 : ℝ) < k + 1 := by positivity
  have hp : (k + 1 : ℝ) ≤ (2 : ℝ) ^ refinementDepth k := by
    exact_mod_cast inverse_accuracy_le_power k
  calc
    dyadicError ρ (refinementDepth k) ≤ ρ / (k + 1 : ℝ) :=
      div_le_div_of_nonneg_left hρ hk hp
    _ ≤ 1 / (k + 1 : ℝ) := div_le_div_of_nonneg_right hρ1 hk.le

theorem multiplicative_budget_bound (s : ℕ → ℕ) (F L : ℕ)
    (hzero : s 0 ≤ L) (hstep : ∀ n, s (n + 1) ≤ F * s n) :
    ∀ n, s n ≤ L * F ^ n := by
  intro n
  induction n with
  | zero => simpa using hzero
  | succ n ih =>
      calc
        s (n + 1) ≤ F * s n := hstep n
        _ ≤ F * (L * F ^ n) := Nat.mul_le_mul_left F ih
        _ = L * F ^ (n + 1) := by ring

theorem multiplicative_power_at_depth (F k : ℕ) :
    F ^ refinementDepth k ≤ (2 * (k + 1)) ^ F := by
  calc
    F ^ refinementDepth k ≤ (2 ^ F) ^ refinementDepth k :=
      Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := F)).le _
    _ = (2 ^ refinementDepth k) ^ F := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    _ ≤ (2 * (k + 1)) ^ F := Nat.pow_le_pow_left (power_depth_le k) _

/-- The constant-factor word recurrence gives an explicit polynomial
inverse-accuracy bound, including the case of an empty base word. -/
theorem budget_at_depth (s : ℕ → ℕ) (F L k : ℕ)
    (hzero : s 0 ≤ L) (hstep : ∀ n, s (n + 1) ≤ F * s n) :
    s (refinementDepth k) ≤ L * (2 * (k + 1)) ^ F :=
  (multiplicative_budget_bound s F L hzero hstep _).trans
    (Nat.mul_le_mul_left L (multiplicative_power_at_depth F k))

theorem refinement_at_inverse_accuracy (e : ℕ → ℝ) (s : ℕ → ℕ)
    {C ρ : ℝ} (F L : ℕ) (hC : 0 ≤ C) (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hsmall : C * Real.sqrt ρ ≤ 1 / 2) (hezero : e 0 ≤ ρ)
    (henonneg : ∀ n, 0 ≤ e n)
    (hestep : ∀ n, e (n + 1) ≤ C * e n * Real.sqrt (e n))
    (hszero : s 0 ≤ L) (hsstep : ∀ n, s (n + 1) ≤ F * s n) (k : ℕ) :
    e (refinementDepth k) ≤ 1 / (k + 1 : ℝ) ∧
      s (refinementDepth k) ≤ L * (2 * (k + 1)) ^ F :=
  ⟨(refinement_error_bound e hC hρ hsmall hezero henonneg hestep _).trans
      (dyadicError_at_depth hρ hρ1 k), budget_at_depth s F L k hszero hsstep⟩

end
end AdditiveDichotomyRebuild.CommutatorRefinementSchedule
