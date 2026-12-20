import AdditiveDichotomyRebuild.CoherentDimensionBounds

/-!
# Exact coherent energy normalization factors

These are equalities of the actual binomial dimensions and normalized
creation/annihilation factorials, not asymptotic replacement constants.
The one-particle dimension is d+1, so the source rising denominator begins
at n+d+1. All identities include n=0 and r=0.
-/

namespace AdditiveDichotomyRebuild.CoherentEnergyDenominator

open CoherentDimensionBounds

theorem dimension_pos (d n : ℕ) : 0 < coherentDimension d n :=
  Nat.choose_pos (by omega)

/-- Exact natural-number identity underlying the manuscript energy factor. -/
theorem dimension_mul_descFactorial (d n r : ℕ) :
    coherentDimension d (n + r) * (n + r).descFactorial r =
      coherentDimension d n * (n + d + 1).ascFactorial r := by
  unfold coherentDimension
  have hdesc : n.factorial * (n + r).descFactorial r = (n + r).factorial := by
    simpa using Nat.factorial_mul_descFactorial (show r ≤ n + r by omega)
  apply Nat.mul_right_cancel (Nat.mul_pos (Nat.factorial_pos n) (Nat.factorial_pos d))
  calc
    _ = (n + r + d).choose d * (n.factorial * (n + r).descFactorial r) * d.factorial := by ring
    _ = (n + r + d).factorial := by
      rw [hdesc, Nat.add_choose_mul_factorial_mul_factorial]
    _ = (n + d + r).factorial := by congr 1; omega
    _ = (n + d).factorial * (n + d + 1).ascFactorial r :=
      (Nat.factorial_mul_ascFactorial (n + d) r).symm
    _ = ((n + d).choose d * n.factorial * d.factorial) *
        (n + d + 1).ascFactorial r := by rw [Nat.add_choose_mul_factorial_mul_factorial]
    _ = _ := by ring

theorem dimension_mul_descFactorial_real (d n r : ℕ) :
    (coherentDimension d (n + r) : ℝ) * ((n + r).descFactorial r : ℝ) =
      (coherentDimension d n : ℝ) * ((n + d + 1).ascFactorial r : ℝ) := by
  exact_mod_cast dimension_mul_descFactorial d n r

theorem rising_denominator_pos (d n r : ℕ) :
    (0 : ℝ) < ((n + d + 1).ascFactorial r : ℝ) := by
  exact_mod_cast Nat.ascFactorial_pos (n + d) r

theorem energy_dimension_ratio (d n r : ℕ) :
    (coherentDimension d n : ℝ) /
      ((coherentDimension d (n + r) : ℝ) * ((n + r).descFactorial r : ℝ)) =
        1 / ((n + d + 1).ascFactorial r : ℝ) := by
  rw [dimension_mul_descFactorial_real]
  have hD : (coherentDimension d n : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (dimension_pos d n))
  field_simp

theorem energy_factorial_ratio (d n r : ℕ) :
    ((coherentDimension d n : ℝ) * (n.factorial : ℝ)) /
      ((coherentDimension d (n + r) : ℝ) * ((n + r).factorial : ℝ)) =
        1 / ((n + d + 1).ascFactorial r : ℝ) := by
  have hf : (n.factorial : ℝ) * ((n + r).descFactorial r : ℝ) =
      ((n + r).factorial : ℝ) := by
    exact_mod_cast (show n.factorial * (n + r).descFactorial r = (n + r).factorial from
      by simpa using Nat.factorial_mul_descFactorial (show r ≤ n + r by omega))
  rw [← hf]
  have hfac : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  calc
    _ = (coherentDimension d n : ℝ) /
        ((coherentDimension d (n + r) : ℝ) * ((n + r).descFactorial r : ℝ)) := by
      field_simp
    _ = _ := energy_dimension_ratio d n r

end AdditiveDichotomyRebuild.CoherentEnergyDenominator
