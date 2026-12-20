import AdditiveDichotomyRebuild.BinaryHomogeneousPolynomialSpecification

/-!
# Actual finite machines for homogeneous polynomial evaluation

Inputs are two consecutive signed integer codes, for the numerator and
denominator. Both signed values are arbitrary. Each fixed coefficient and
each fixed power is compiled using the established finite integer machines;
the running-time conclusion has no input validity or size hypothesis.
-/
namespace AdditiveDichotomyRebuild.BinaryHomogeneousPolynomial

open ComputationalBitModel BinaryIntegerArithmetic
open BinaryIntegerPolynomial (addFunctions multiplyFunctions bitPolyTime_addFunctions
  bitPolyTime_multiplyFunctions addFunctions_formula multiplyFunctions_formula
  partsValue_integerCodec_put)
open BinaryNaturalDivision (bitPolyTime_const)

/-- Fixed powers of the second signed integer on the input stream. -/
def denominatorPowerOutput : ℕ → Binary → Binary
  | 0 => fun _ => integerCodec.put 1
  | k + 1 => multiplyFunctions (denominatorPowerOutput k) afterInteger

theorem bitPolyTime_denominatorPowerOutput (k : ℕ) :
    BitPolyTime (denominatorPowerOutput k) := by
  induction k with
  | zero => exact bitPolyTime_const (integerCodec.put 1)
  | succ k ih => exact bitPolyTime_multiplyFunctions ih bitPolyTime_afterInteger

theorem denominatorPowerOutput_formula (k : ℕ) (bits : Binary) :
    denominatorPowerOutput k bits = integerCodec.put (partsValue (afterInteger bits) ^ k) := by
  induction k with
  | zero => simp [denominatorPowerOutput]
  | succ k ih =>
      simp only [denominatorPowerOutput, multiplyFunctions_formula, ih,
        partsValue_integerCodec_put, pow_succ]

/-- Compile the fixed coefficient list to its literal integer Horner schedule. -/
def evaluateOutput : List ℤ → Binary → Binary
  | [] => fun _ => integerCodec.put 0
  | c :: cs => addFunctions
      (multiplyFunctions (fun _ => integerCodec.put c) (denominatorPowerOutput (cs.length + 1)))
      (multiplyFunctions id (evaluateOutput cs))

theorem bitPolyTime_evaluateOutput (coeffs : List ℤ) :
    BitPolyTime (evaluateOutput coeffs) := by
  induction coeffs with
  | nil => exact bitPolyTime_const (integerCodec.put 0)
  | cons c cs ih =>
      exact bitPolyTime_addFunctions
        (bitPolyTime_multiplyFunctions (bitPolyTime_const (integerCodec.put c))
          (bitPolyTime_denominatorPowerOutput (cs.length + 1)))
        (bitPolyTime_multiplyFunctions bitPolyTime_id ih)

/-- Total semantics: malformed input words still have a deterministic integer
interpretation, and every output is a canonical signed integer code. -/
theorem evaluateOutput_formula (coeffs : List ℤ) (bits : Binary) :
    evaluateOutput coeffs bits = integerCodec.put
      (homogeneousValue coeffs (partsValue bits) (partsValue (afterInteger bits))) := by
  induction coeffs with
  | nil => simp [evaluateOutput, homogeneousValue]
  | cons c cs ih =>
      simp only [evaluateOutput, addFunctions_formula, multiplyFunctions_formula,
        denominatorPowerOutput_formula, ih, partsValue_integerCodec_put, id_eq, homogeneousValue]

/-- Prefix acceptance is sufficient: neither canonical input nor an empty
final suffix is required. The denominator may have either sign or be zero. -/
theorem evaluateOutput_accepted_exact (coeffs : List ℤ) (bits tail suffix : Binary) (n d : ℤ)
    (hn : integerCodec.get bits = some (n, tail))
    (hd : integerCodec.get tail = some (d, suffix)) :
    evaluateOutput coeffs bits = integerCodec.put (homogeneousValue coeffs n d) := by
  obtain ⟨hvn, htail⟩ := integerCodec_get_parts bits tail n hn
  rw [evaluateOutput_formula, hvn, htail, (integerCodec_get_parts tail suffix d hd).1]

theorem evaluateOutput_decodes (coeffs : List ℤ) (bits tail suffix : Binary) (n d : ℤ)
    (hn : integerCodec.get bits = some (n, tail))
    (hd : integerCodec.get tail = some (d, suffix)) :
    integerCodec.decode (evaluateOutput coeffs bits) = some (homogeneousValue coeffs n d) := by
  rw [evaluateOutput_accepted_exact coeffs bits tail suffix n d hn hd]
  exact integerCodec.decode_put _

end AdditiveDichotomyRebuild.BinaryHomogeneousPolynomial
