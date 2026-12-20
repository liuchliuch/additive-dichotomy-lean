import AdditiveDichotomyRebuild.BinaryAlgebraicBisectionCore
import AdditiveDichotomyRebuild.BinaryHomogeneousPolynomial
import AdditiveDichotomyRebuild.RationalToDyadicFlatten

/-! One actual finite bisection round. A homogeneous integer Horner machine
tests the midpoint. Its comparison bit becomes an integer zero/one through
the actual natural subtraction machine. The endpoint update is branchless
signed arithmetic, with no conditional-runtime oracle. -/
namespace AdditiveDichotomyRebuild.BinaryAlgebraicBisection

open ComputationalBitModel Computability BinaryIntegerArithmetic BinaryIntegerPolynomial
open BinaryNaturalPower (pack)
open BinaryNaturalDivision (bitPolyTime_const differencePayload_pack)
open BinaryNaturalSubtraction
open BinaryHomogeneousPolynomial (homogeneousValue)

def denominatorInput (bits : Binary) : Binary := afterInteger (afterInteger bits)
def doubledLeft := addFunctions id id
def midpointNumerator := addFunctions id afterInteger
def doubledDenominator := addFunctions denominatorInput denominatorInput
def widthOutput := addFunctions afterInteger (multiplyFunctions (fun _ => integerCodec.put (-1)) id)
def homogeneousInput (bits : Binary) : Binary := midpointNumerator bits ++ doubledDenominator bits

def polynomialOutput (coeffs : List ℤ) (bits : Binary) : Binary :=
  BinaryHomogeneousPolynomial.evaluateOutput coeffs (homogeneousInput bits)

def testOutput (coeffs : List ℤ) (bits : Binary) : Binary :=
  compareOutput (polynomialOutput coeffs bits ++ integerCodec.put 0)

def flagPayload (coeffs : List ℤ) (bits : Binary) : Binary :=
  differencePayload (pack (encodeNat 2) (testOutput coeffs bits))

def flagOutput (coeffs : List ℤ) (bits : Binary) : Binary :=
  normalizePair (pack (flagPayload coeffs bits) (encodeNat 0))

def correctionOutput (coeffs : List ℤ) := multiplyFunctions (flagOutput coeffs) widthOutput
def leftOutput (coeffs : List ℤ) := addFunctions doubledLeft (correctionOutput coeffs)
def rightOutput (coeffs : List ℤ) := addFunctions midpointNumerator (correctionOutput coeffs)

def stepOutput (coeffs : List ℤ) (bits : Binary) : Binary :=
  leftOutput coeffs bits ++ (rightOutput coeffs bits ++ doubledDenominator bits)

theorem bitPolyTime_denominatorInput : BitPolyTime denominatorInput :=
  bitPolyTime_afterInteger.comp bitPolyTime_afterInteger

theorem bitPolyTime_doubledLeft : BitPolyTime doubledLeft :=
  bitPolyTime_addFunctions bitPolyTime_id bitPolyTime_id

theorem bitPolyTime_midpointNumerator : BitPolyTime midpointNumerator :=
  bitPolyTime_addFunctions bitPolyTime_id bitPolyTime_afterInteger

theorem bitPolyTime_doubledDenominator : BitPolyTime doubledDenominator :=
  bitPolyTime_addFunctions bitPolyTime_denominatorInput bitPolyTime_denominatorInput

theorem bitPolyTime_widthOutput : BitPolyTime widthOutput :=
  bitPolyTime_addFunctions bitPolyTime_afterInteger
    (bitPolyTime_multiplyFunctions (bitPolyTime_const (integerCodec.put (-1))) bitPolyTime_id)

theorem bitPolyTime_homogeneousInput : BitPolyTime homogeneousInput :=
  bitPolyTime_midpointNumerator.append bitPolyTime_doubledDenominator

theorem bitPolyTime_polynomialOutput (coeffs : List ℤ) : BitPolyTime (polynomialOutput coeffs) := by
  unfold polynomialOutput
  simpa only [Function.comp_def] using
    (BinaryHomogeneousPolynomial.bitPolyTime_evaluateOutput coeffs).comp bitPolyTime_homogeneousInput

theorem bitPolyTime_testOutput (coeffs : List ℤ) : BitPolyTime (testOutput coeffs) := by
  unfold testOutput
  simpa only [Function.comp_def] using bitPolyTime_compareOutput.comp
    ((bitPolyTime_polynomialOutput coeffs).append (bitPolyTime_const (integerCodec.put 0)))

theorem bitPolyTime_flagPayload (coeffs : List ℤ) : BitPolyTime (flagPayload coeffs) := by
  unfold flagPayload
  simpa only [Function.comp_def, pack, binaryCodec] using bitPolyTime_differencePayload.comp
    ((bitPolyTime_const (encodeNat 2)).pair (bitPolyTime_testOutput coeffs))

theorem bitPolyTime_flagOutput (coeffs : List ℤ) : BitPolyTime (flagOutput coeffs) := by
  unfold flagOutput
  simpa only [Function.comp_def, pack, binaryCodec] using bitPolyTime_normalizePair.comp
    ((bitPolyTime_flagPayload coeffs).pair (bitPolyTime_const (encodeNat 0)))

theorem bitPolyTime_correctionOutput (coeffs : List ℤ) : BitPolyTime (correctionOutput coeffs) :=
  bitPolyTime_multiplyFunctions (bitPolyTime_flagOutput coeffs) bitPolyTime_widthOutput

theorem bitPolyTime_leftOutput (coeffs : List ℤ) : BitPolyTime (leftOutput coeffs) :=
  bitPolyTime_addFunctions bitPolyTime_doubledLeft (bitPolyTime_correctionOutput coeffs)

theorem bitPolyTime_rightOutput (coeffs : List ℤ) : BitPolyTime (rightOutput coeffs) :=
  bitPolyTime_addFunctions bitPolyTime_midpointNumerator (bitPolyTime_correctionOutput coeffs)

theorem bitPolyTime_stepOutput (coeffs : List ℤ) : BitPolyTime (stepOutput coeffs) := by
  unfold stepOutput
  exact (bitPolyTime_leftOutput coeffs).append
    ((bitPolyTime_rightOutput coeffs).append bitPolyTime_doubledDenominator)

theorem doubledLeft_formula (bits : Binary) :
    doubledLeft bits = integerCodec.put (2 * (decodeState bits).left) := by
  simp only [doubledLeft, addFunctions_formula, id_eq, decodeState]
  congr 1
  ring

theorem midpointNumerator_formula (bits : Binary) :
    midpointNumerator bits = integerCodec.put ((decodeState bits).left + (decodeState bits).right) :=
  addFunctions_formula _ _ _

theorem doubledDenominator_formula (bits : Binary) :
    doubledDenominator bits = integerCodec.put (2 * (decodeState bits).denominator) := by
  simp only [doubledDenominator, addFunctions_formula, denominatorInput, decodeState]
  congr 1
  ring

theorem widthOutput_formula (bits : Binary) :
    widthOutput bits = integerCodec.put ((decodeState bits).right - (decodeState bits).left) := by
  simp only [widthOutput, addFunctions_formula, multiplyFunctions_formula,
    partsValue_integerCodec_put, id_eq, decodeState]
  congr 1
  ring

theorem polynomialOutput_formula (coeffs : List ℤ) (bits : Binary) :
    polynomialOutput coeffs bits = integerCodec.put
      (homogeneousValue coeffs ((decodeState bits).left + (decodeState bits).right)
        (2 * (decodeState bits).denominator)) := by
  rw [polynomialOutput, BinaryHomogeneousPolynomial.evaluateOutput_formula]
  simp only [homogeneousInput, midpointNumerator_formula, doubledDenominator_formula,
    partsValue_put_append, afterInteger_put_append, partsValue_integerCodec_put]

theorem testOutput_formula (coeffs : List ℤ) (bits : Binary) :
    testOutput coeffs bits = [decide (homogeneousValue coeffs
      ((decodeState bits).left + (decodeState bits).right) (2 * (decodeState bits).denominator) ≤ 0)] := by
  rw [testOutput, polynomialOutput_formula, compareOutput_on_encoded_pair]

theorem flagPayload_formula (coeffs : List ℤ) (bits : Binary) :
    flagPayload coeffs bits = encodeNat
      (if homogeneousValue coeffs ((decodeState bits).left + (decodeState bits).right)
        (2 * (decodeState bits).denominator) ≤ 0 then 1 else 0) := by
  rw [flagPayload, differencePayload_pack, testOutput_formula, decode_encodeNat]
  split_ifs with h
  · simp only [h, decide_true, show decodeNat [true] = 1 from by decide]
  · simp only [h, decide_false, show decodeNat [false] = 2 from by decide]

theorem flagOutput_formula (coeffs : List ℤ) (bits : Binary) :
    flagOutput coeffs bits = integerCodec.put (branchFlag coeffs (decodeState bits)) := by
  rw [flagOutput, normalizePair_pack, flagPayload_formula, decode_encodeNat, decode_encodeNat]
  unfold branchFlag
  split_ifs <;> simp

theorem correctionOutput_formula (coeffs : List ℤ) (bits : Binary) :
    correctionOutput coeffs bits = integerCodec.put
      (branchFlag coeffs (decodeState bits) * ((decodeState bits).right - (decodeState bits).left)) := by
  simp only [correctionOutput, multiplyFunctions_formula, flagOutput_formula, widthOutput_formula,
    partsValue_integerCodec_put]

/-- Every input, including malformed state words, is mapped to the exact
canonical encoding of the stated integer update. -/
theorem stepOutput_formula (coeffs : List ℤ) (bits : Binary) :
    stepOutput coeffs bits = encodeState (nextState coeffs (decodeState bits)) := by
  rw [nextState_formula]
  simp only [stepOutput, leftOutput, rightOutput, addFunctions_formula,
    doubledLeft_formula, midpointNumerator_formula, correctionOutput_formula,
    doubledDenominator_formula, partsValue_integerCodec_put, encodeState]

theorem stepOutput_encodeState (coeffs : List ℤ) (s : State) :
    stepOutput coeffs (encodeState s) = encodeState (nextState coeffs s) := by
  rw [stepOutput_formula, decodeState_encodeState]

end AdditiveDichotomyRebuild.BinaryAlgebraicBisection
