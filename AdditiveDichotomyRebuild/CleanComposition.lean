import Mathlib

/-!
# Accumulation of errors for unnormalized endpoint blocks

For a sequence of nonexpansive maps, the final discrepancy is bounded
by the initial discrepancy plus the sum of the local errors along the
ideal trajectory. Applied to contractive endpoint blocks, the estimate
requires neither renormalization nor invariance of the code space under
the approximate maps.
-/

namespace AdditiveDichotomyRebuild.CleanComposition

open scoped BigOperators

/-- If each actual step is nonexpansive and its error on the ideal trajectory
is bounded, the total error is at most the sum of local errors plus the
initial discrepancy. No condition is imposed on where the actual trajectory
lies relative to the ideal trajectory or any code subspace. -/
theorem trajectory_error_bound
    {E : Type*} [PseudoMetricSpace E]
    (step : ℕ → E → E) (actual ideal : ℕ → E) (ε : ℕ → ℝ)
    (hactual : ∀ i, actual (i + 1) = step i (actual i))
    (hcontract : ∀ i x y, dist (step i x) (step i y) ≤ dist x y)
    (hlocal : ∀ i, dist (step i (ideal i)) (ideal (i + 1)) ≤ ε i)
    (n : ℕ) :
    dist (actual n) (ideal n) ≤
      dist (actual 0) (ideal 0) + ∑ i ∈ Finset.range n, ε i := by
  induction n with
  | zero => simp
  | succ n ih =>
      calc
        dist (actual (n + 1)) (ideal (n + 1)) ≤
            dist (step n (actual n)) (step n (ideal n)) +
              dist (step n (ideal n)) (ideal (n + 1)) := by
                rw [hactual n]
                exact dist_triangle _ _ _
        _ ≤ dist (actual n) (ideal n) + ε n :=
          add_le_add (hcontract n (actual n) (ideal n)) (hlocal n)
        _ ≤ (dist (actual 0) (ideal 0) +
              ∑ i ∈ Finset.range n, ε i) + ε n :=
          add_le_add ih le_rfl
        _ = dist (actual 0) (ideal 0) +
              ∑ i ∈ Finset.range (n + 1), ε i := by
          rw [Finset.sum_range_succ]
          ring

/-- Matching initial endpoints removes the initial discrepancy term. -/
theorem trajectory_error_bound_same_start
    {E : Type*} [PseudoMetricSpace E]
    (step : ℕ → E → E) (actual ideal : ℕ → E) (ε : ℕ → ℝ)
    (hactual : ∀ i, actual (i + 1) = step i (actual i))
    (hcontract : ∀ i x y, dist (step i x) (step i y) ≤ dist x y)
    (hlocal : ∀ i, dist (step i (ideal i)) (ideal (i + 1)) ≤ ε i)
    (hstart : actual 0 = ideal 0) (n : ℕ) :
    dist (actual n) (ideal n) ≤ ∑ i ∈ Finset.range n, ε i := by
  have h := trajectory_error_bound step actual ideal ε hactual hcontract hlocal n
  simpa only [hstart, dist_self, zero_add] using h

/-- A uniform per-step budget yields a linear total budget. -/
theorem trajectory_error_bound_uniform
    {E : Type*} [PseudoMetricSpace E]
    (step : ℕ → E → E) (actual ideal : ℕ → E) (ε : ℝ)
    (hactual : ∀ i, actual (i + 1) = step i (actual i))
    (hcontract : ∀ i x y, dist (step i x) (step i y) ≤ dist x y)
    (hlocal : ∀ i, dist (step i (ideal i)) (ideal (i + 1)) ≤ ε)
    (hstart : actual 0 = ideal 0) (n : ℕ) :
    dist (actual n) (ideal n) ≤ (n : ℝ) * ε := by
  have h := trajectory_error_bound_same_start step actual ideal (fun _ => ε)
    hactual hcontract hlocal hstart n
  simpa using h

/-- The allocation `Δ / L` gives total budget `Δ` for positive length.
The empty circuit is handled separately by the same-start theorem. -/
theorem trajectory_error_bound_allocated
    {E : Type*} [PseudoMetricSpace E]
    (step : ℕ → E → E) (actual ideal : ℕ → E) (Δ : ℝ) (L : ℕ)
    (hL : 0 < L)
    (hactual : ∀ i, actual (i + 1) = step i (actual i))
    (hcontract : ∀ i x y, dist (step i x) (step i y) ≤ dist x y)
    (hlocal : ∀ i, dist (step i (ideal i)) (ideal (i + 1)) ≤ Δ / (L : ℝ))
    (hstart : actual 0 = ideal 0) :
    dist (actual L) (ideal L) ≤ Δ := by
  have h := trajectory_error_bound_uniform step actual ideal (Δ / (L : ℝ))
    hactual hcontract hlocal hstart L
  have hL' : (L : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hL)
  calc
    dist (actual L) (ideal L) ≤ (L : ℝ) * (Δ / (L : ℝ)) := h
    _ = Δ := by field_simp

end AdditiveDichotomyRebuild.CleanComposition
