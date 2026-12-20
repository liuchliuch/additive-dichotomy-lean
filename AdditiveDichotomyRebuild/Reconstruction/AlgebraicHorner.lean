import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic

/-! Exact Horner evaluation for rational coefficients listed in increasing
degree order. The rational evaluation agrees with polynomial evaluation over
the reals. The operation count charges one multiplication and one addition per
coefficient and leaves their bit costs unspecified. -/
namespace AdditiveDichotomyReconstruction.AlgebraicHorner

/-- Exact finite arithmetic, with no real-number comparison oracle. -/
def evalQ : List ℚ → ℚ → ℚ
  | [], _ => 0
  | a :: as, x => a + x * evalQ as x

def evalR : List ℚ → ℝ → ℝ
  | [], _ => 0
  | a :: as, x => (a : ℝ) + x * evalR as x

theorem cast_evalQ (as : List ℚ) (x : ℚ) :
    (evalQ as x : ℝ) = evalR as (x : ℝ) := by
  induction as with
  | nil => simp [evalQ, evalR]
  | cons a as ih => simp [evalQ, evalR, ih]

/-- The ordinary real polynomial denoted by a finite rational code. -/
noncomputable def polynomial : List ℚ → Polynomial ℝ
  | [] => 0
  | a :: as => Polynomial.C (a : ℝ) + Polynomial.X * polynomial as

theorem eval_polynomial (as : List ℚ) (x : ℝ) :
    (polynomial as).eval x = evalR as x := by
  induction as with
  | nil => simp [polynomial, evalR]
  | cons a as ih => simp [polynomial, evalR, ih]

/-- Rational sign testing agrees with the encoded real polynomial. -/
theorem sign_test (as : List ℚ) (x : ℚ) :
    evalQ as x ≤ 0 ↔ (polynomial as).eval (x : ℝ) ≤ 0 := by
  rw [eval_polynomial, ← cast_evalQ]
  exact_mod_cast (Iff.rfl : evalQ as x ≤ 0 ↔ evalQ as x ≤ 0)

/-- Each coefficient contributes exactly one multiplication and one addition
in this unoptimized arithmetic schedule. This is not a bit-operation bound. -/
def operationCount : List ℚ → ℕ
  | [] => 0
  | _ :: as => operationCount as + 2

theorem operationCount_eq (as : List ℚ) :
    operationCount as = 2 * as.length := by
  induction as with
  | nil => simp [operationCount]
  | cons a as ih => simp [operationCount, ih]; omega

end AdditiveDichotomyReconstruction.AlgebraicHorner
