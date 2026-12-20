import AdditiveDichotomyRebuild.AlgebraicIntegerCodeCoefficients
import AdditiveDichotomyRebuild.Reconstruction.AlgebraicComplexCoordinates
import AdditiveDichotomyRebuild.Reconstruction.AlgebraicBisectionBits

/-!
# Integer coefficients preserve the designated algebraic root code

Positive common-denominator multiplication preserves every bisection
branch, hence every rational or shared-integer state, at every precision.
The same original interval isolates the same root. No new slope-checker
acceptance is required or claimed for the transformed code.
-/
namespace AdditiveDichotomyRebuild.AlgebraicIntegerCode

open AdditiveDichotomyReconstruction.AlgebraicHorner
open AdditiveDichotomyReconstruction.AlgebraicBisection
open AdditiveDichotomyReconstruction.AlgebraicBisectionBits
open AdditiveDichotomyReconstruction.AlgebraicIsolatedRoot
open AdditiveDichotomyReconstruction.AlgebraicComplexCoordinates

theorem step_integerCoefficients_eq (p : List ℚ) (I : Interval) :
    step (rationalCoefficients p) I = step p I := by
  simp only [step, evalQ_nonpos_iff]

theorem refine_integerCoefficients_eq (p : List ℚ) (I : Interval) (n : ℕ) :
    refine (rationalCoefficients p) I n = refine p I n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [refine, ih, step_integerCoefficients_eq, refine]

theorem stepZ_integerCoefficients_eq (p : List ℚ) (s : SharedDenominator) :
    stepZ (rationalCoefficients p) s = stepZ p s := by
  simp only [stepZ, evalQ_nonpos_iff]

theorem refineZ_map_integerCoefficients_eq (p : List ℚ) (s : SharedDenominator) (n : ℕ) :
    refineZ ((integerCoefficients p).map (fun z : ℤ => (z : ℚ))) s n = refineZ p s n := by
  change refineZ (rationalCoefficients p) s n = _
  induction n with
  | zero => rfl
  | succ n ih => rw [refineZ, ih, stepZ_integerCoefficients_eq, refineZ]

theorem bracket_integerCoefficients_iff (p : List ℚ) (I : Interval) :
    bracket (rationalCoefficients p) I ↔ bracket p I := by
  simp only [bracket, evalQ_nonpos_iff, evalQ_nonneg_iff]

theorem isolates_integerCoefficients_iff (p : List ℚ) (I : Interval) (x : ℝ) :
    isolates (rationalCoefficients p) I x ↔ isolates p I x := by
  simp only [isolates, polynomial_eval_zero_iff]

/-- A new code with explicit integer coefficients and exactly the old interval. -/
def integerCode (c : RealCode) : RealCode :=
  ⟨rationalCoefficients c.coefficients, c.interval⟩

@[simp] theorem integerCode_interval (c : RealCode) : (integerCode c).interval = c.interval := rfl

theorem integerCode_valid_iff (c : RealCode) (x : ℝ) :
    (integerCode c).ValidFor x ↔ c.ValidFor x := by
  simp only [RealCode.ValidFor, integerCode, bracket_integerCoefficients_iff,
    isolates_integerCoefficients_iff]

theorem integerCode_valid (c : RealCode) (x : ℝ) (h : c.ValidFor x) :
    (integerCode c).ValidFor x := (integerCode_valid_iff c x).mpr h

theorem integerCode_approx_eq (c : RealCode) (n : ℕ) :
    (integerCode c).approx n = c.approx n := by
  simp only [RealCode.approx, integerCode, refine_integerCoefficients_eq]

end AdditiveDichotomyRebuild.AlgebraicIntegerCode
