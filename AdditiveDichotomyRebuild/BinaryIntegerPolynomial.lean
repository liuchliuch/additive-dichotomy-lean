import AdditiveDichotomyRebuild.BinaryIntegerPolynomialSpecification
import AdditiveDichotomyRebuild.BinaryIntegerPolynomialOperations

/-!
# A finite-machine compiler for fixed integer polynomial evaluation

Each fixed coefficient is emitted by a concrete fixed-word machine. The
finite Horner recursion duplicates the original input where required and
uses the verified signed integer multiplication and addition machines.
Only the coefficient list is fixed; the input integer and its encoding
length remain arbitrary. There is no arithmetic-runtime hypothesis.
-/
namespace AdditiveDichotomyRebuild.BinaryIntegerPolynomial

open ComputationalBitModel BinaryIntegerArithmetic
open BinaryNaturalDivision (bitPolyTime_const)

/-- The actual total bit algorithm compiled from the fixed coefficients.
The original input is retained for every multiplication by `x`. -/
def evaluateOutput : List ℤ → Binary → Binary
  | [] => fun _ => integerCodec.put 0
  | c :: cs => addFunctions (fun _ => integerCodec.put c)
      (multiplyFunctions id (evaluateOutput cs))

/-- A real finite machine and polynomial bound for every fixed coefficient
list. Fixed degree and coefficients are compiled into the machine; neither
is an uncharged variable input or a runtime oracle. -/
theorem bitPolyTime_evaluateOutput (coeffs : List ℤ) : BitPolyTime (evaluateOutput coeffs) := by
  induction coeffs with
  | nil => exact bitPolyTime_const (integerCodec.put 0)
  | cons c cs ih =>
      exact bitPolyTime_addFunctions (bitPolyTime_const (integerCodec.put c))
        (bitPolyTime_multiplyFunctions bitPolyTime_id ih)

/-- Total behavior, expressed using the signed arithmetic layer's existing
interpretation of arbitrary input words. Every output is canonical. -/
theorem evaluateOutput_formula (coeffs : List ℤ) (bits : Binary) :
    evaluateOutput coeffs bits =
      integerCodec.put ((coefficientPolynomial coeffs).eval (partsValue bits)) := by
  induction coeffs with
  | nil => simp [evaluateOutput, coefficientPolynomial]
  | cons c cs ih =>
      simp only [evaluateOutput, addFunctions_formula, multiplyFunctions_formula, ih,
        partsValue_integerCodec_put, id_eq, coefficientPolynomial, Polynomial.eval_add,
        Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X]

/-- Exact canonical output for every accepted integer prefix. This covers
noncanonical natural magnitudes, negative zero, and arbitrary final suffixes. -/
theorem evaluateOutput_accepted_exact (coeffs : List ℤ) (bits tail : Binary) (x : ℤ)
    (h : integerCodec.get bits = some (x, tail)) :
    evaluateOutput coeffs bits = integerCodec.put ((coefficientPolynomial coeffs).eval x) := by
  rw [evaluateOutput_formula, (integerCodec_get_parts bits tail x h).1]

theorem evaluateOutput_horner_accepted_exact (coeffs : List ℤ) (bits tail : Binary) (x : ℤ)
    (h : integerCodec.get bits = some (x, tail)) :
    evaluateOutput coeffs bits = integerCodec.put (hornerValue coeffs x) := by
  rw [evaluateOutput_accepted_exact coeffs bits tail x h, eval_coefficientPolynomial]

theorem evaluateOutput_on_encoded (coeffs : List ℤ) (x : ℤ) :
    evaluateOutput coeffs (integerCodec.put x) =
      integerCodec.put ((coefficientPolynomial coeffs).eval x) := by
  rw [evaluateOutput_formula, partsValue_integerCodec_put]

theorem evaluateOutput_decodes (coeffs : List ℤ) (bits tail : Binary) (x : ℤ)
    (h : integerCodec.get bits = some (x, tail)) :
    integerCodec.decode (evaluateOutput coeffs bits) =
      some ((coefficientPolynomial coeffs).eval x) := by
  rw [evaluateOutput_accepted_exact coeffs bits tail x h]
  exact integerCodec.decode_put _

end AdditiveDichotomyRebuild.BinaryIntegerPolynomial
