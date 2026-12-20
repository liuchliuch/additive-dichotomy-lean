import AdditiveDichotomyRebuild.BinaryAlgebraicBisectionStateSize
import AdditiveDichotomyRebuild.BinaryAlgebraicBisectionStep

/-! Linear bounds for every actual binary bisection state, including
malformed starting inputs. These discharge the numeric size hypothesis of
the actual finite-machine unary iteration construction. -/
namespace AdditiveDichotomyRebuild.BinaryAlgebraicBisection

open ComputationalBitModel Computability BinaryIntegerArithmetic
open AdditiveDichotomyReconstruction.AlgebraicBisectionBits
set_option backward.isDefEq.respectTransparency false

theorem decodeState_iterate_stepOutput (coeffs : List ℤ) (input : Binary) (stage : ℕ) :
    decodeState ((stepOutput coeffs)^[stage] input) =
      (nextState coeffs)^[stage] (decodeState input) := by
  induction stage with
  | zero => rfl
  | succ stage ih =>
      rw [Function.iterate_succ_apply',stepOutput_formula,decodeState_encodeState,ih,
        Function.iterate_succ_apply']

theorem stepOutput_iterate_succ_formula (coeffs : List ℤ) (input : Binary) (stage : ℕ) :
    (stepOutput coeffs)^[stage+1] input =
      encodeState ((nextState coeffs)^[stage+1] (decodeState input)) := by
  rw [Function.iterate_succ_apply',stepOutput_formula,decodeState_iterate_stepOutput,
    Function.iterate_succ_apply']

/-- Actual serialized state length, charged to the original input and the
actual number of rounds. The bound holds for every input bitstring. -/
theorem stepOutput_iterate_length (coeffs : List ℤ) (input : Binary) (stage : ℕ) :
    ((stepOutput coeffs)^[stage] input).length ≤ 12 * input.length + 6 * stage + 36 := by
  cases stage with
  | zero => simp; omega
  | succ stage =>
      rw [stepOutput_iterate_succ_formula]
      have hsize := encodeState_length_of_fits
        (nextState_iterate_fits coeffs (decodeState_fits input) (stage+1))
      omega

noncomputable def bisectionSizePolynomial : Polynomial ℕ := 12 * Polynomial.X + 36

/-- This is the concrete intermediate-size property required by the
physically charged unary clock machine, not a supplied size oracle. -/
theorem stepOutput_intermediateSize (coeffs : List ℤ) :
    PolynomialIntermediateSize (stepOutput coeffs) bisectionSizePolynomial := by
  intro input count stage hstage
  have hlen := stepOutput_iterate_length coeffs input stage
  simp only [bisectionSizePolynomial,Polynomial.eval_add,Polynomial.eval_mul,
    Polynomial.eval_ofNat,Polynomial.eval_X]
  omega

/-- The actual bisection loop is polynomial time in input and unary round
count. It uses the proved finite step machine and the explicit linear
intermediate-size polynomial above. -/
theorem bitPolyTime_unaryBisection (coeffs : List ℤ) :
    BitPolyTime (unaryIteration (stepOutput coeffs)) :=
  (bitPolyTime_stepOutput coeffs).unaryIteration bisectionSizePolynomial
    (stepOutput_intermediateSize coeffs)

end AdditiveDichotomyRebuild.BinaryAlgebraicBisection
