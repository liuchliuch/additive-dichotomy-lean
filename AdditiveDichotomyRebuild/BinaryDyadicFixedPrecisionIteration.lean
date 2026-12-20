import AdditiveDichotomyRebuild.BinaryDyadicFixedPrecisionStream
import AdditiveDichotomyRebuild.BinaryIntegerPolynomialOperations

/-! Actual finite iteration over a varying stream of signed factors. Each
round consumes one integer prefix and rounds its product with the current
accumulator to the preserved common precision. A uniform quadratic bound
on every raw intermediate word is proved before invoking unary iteration. -/
namespace AdditiveDichotomyRebuild.BinaryDyadicFixedPrecision

open ComputationalBitModel Computability BinaryIntegerArithmetic
open BinaryBlockDecoderMachine BinarySecondBlockDecoder
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack
  firstPayload_length_le secondPayload_length_le)
open BinaryIntegerPolynomial (multiplyFunctions bitPolyTime_multiplyFunctions multiplyFunctions_formula)
open BinaryAlgebraicBisection (partsValue_fits fits_mono integerCodec_length_of_fits)
open AdditiveDichotomyReconstruction.AlgebraicBisectionBits

def frameState (factors accumulator clock : Binary) : Binary := pack factors (pack accumulator clock)
def factorInput (bits : Binary) : Binary := firstPayload bits
def accumulatorInput (bits : Binary) : Binary := firstPayload (secondPayload bits)
def clockInput (bits : Binary) : Binary := secondPayload (secondPayload bits)

def nextFactors (bits : Binary) : Binary := afterInteger (factorInput bits)
def rawProduct := multiplyFunctions factorInput accumulatorInput
def nextAccumulator (bits : Binary) : Binary := truncateOutput (rawProduct bits ++ block (clockInput bits))

def stepState (bits : Binary) : Binary := frameState (nextFactors bits) (nextAccumulator bits) (clockInput bits)

theorem bitPolyTime_factorInput : BitPolyTime factorInput := bitPolyTime_firstPayload
theorem bitPolyTime_accumulatorInput : BitPolyTime accumulatorInput :=
  bitPolyTime_firstPayload.comp bitPolyTime_secondPayload
theorem bitPolyTime_clockInput : BitPolyTime clockInput :=
  bitPolyTime_secondPayload.comp bitPolyTime_secondPayload
theorem bitPolyTime_nextFactors : BitPolyTime nextFactors := bitPolyTime_afterInteger.comp bitPolyTime_factorInput
theorem bitPolyTime_rawProduct : BitPolyTime rawProduct :=
  bitPolyTime_multiplyFunctions bitPolyTime_factorInput bitPolyTime_accumulatorInput

theorem bitPolyTime_nextAccumulator : BitPolyTime nextAccumulator := by
  unfold nextAccumulator
  simpa only [Function.comp_def] using bitPolyTime_truncateOutput.comp
    (bitPolyTime_rawProduct.append (BinaryCodecMachine.bitPolyTime_block.comp bitPolyTime_clockInput))

theorem bitPolyTime_stepState : BitPolyTime stepState := by
  unfold stepState frameState
  simpa only [pack, binaryCodec] using
    bitPolyTime_nextFactors.pair (bitPolyTime_nextAccumulator.pair bitPolyTime_clockInput)

@[simp] theorem factorInput_state (factors accumulator clock : Binary) :
    factorInput (frameState factors accumulator clock) = factors := by
  simp only [factorInput, frameState, firstPayload_pack]
@[simp] theorem accumulatorInput_state (factors accumulator clock : Binary) :
    accumulatorInput (frameState factors accumulator clock) = accumulator := by
  simp only [accumulatorInput, frameState, firstPayload_pack, secondPayload_pack]
@[simp] theorem clockInput_state (factors accumulator clock : Binary) :
    clockInput (frameState factors accumulator clock) = clock := by
  simp only [clockInput, frameState, secondPayload_pack]

theorem frameState_length (factors accumulator clock : Binary) :
    (frameState factors accumulator clock).length =
      2 * factors.length + 4 * accumulator.length + 4 * clock.length + 6 := by
  simp only [frameState, pack, List.length_append, length_block]
  omega

@[simp] theorem partsValue_put (z : ℤ) : partsValue (integerCodec.put z) = z := by
  simpa only [List.append_nil] using partsValue_put_append z []

theorem nextAccumulator_formula (bits : Binary) :
    nextAccumulator bits = integerCodec.put
      (multiplyValue (partsValue (factorInput bits)) (partsValue (accumulatorInput bits)) (clockInput bits).length) := by
  rw [nextAccumulator, rawProduct, multiplyFunctions_formula, truncateOutput_on_encoded]
  rfl

theorem stepState_formula (bits : Binary) :
    stepState bits = frameState (afterInteger (factorInput bits))
      (integerCodec.put (multiplyValue (partsValue (factorInput bits))
        (partsValue (accumulatorInput bits)) (clockInput bits).length)) (clockInput bits) := by
  rw [stepState, nextFactors, nextAccumulator_formula]

theorem stepState_on_state (factors accumulator clock : Binary) :
    stepState (frameState factors accumulator clock) = frameState (afterInteger factors)
      (integerCodec.put (multiplyValue (partsValue factors) (partsValue accumulator) clock.length)) clock := by
  rw [stepState_formula, factorInput_state, accumulatorInput_state, clockInput_state]

theorem iterateState_encoded (count : ℕ) (factors clock : Binary) (initial : ℤ) :
    stepState^[count] (frameState factors (integerCodec.put initial) clock) =
      frameState (afterInteger^[count] factors)
        (integerCodec.put (roundStream clock.length count factors initial)) clock := by
  induction count generalizing factors initial with
  | zero => rfl
  | succ count ih =>
      rw [Function.iterate_succ_apply, stepState_on_state, partsValue_put, ih,
        Function.iterate_succ_apply, roundStream]

/-- Total positive-round semantics: the first real step canonicalizes the
accumulator, while all remaining rounds consume the actual residual stream. -/
theorem iterateState_raw_succ (bits : Binary) (count : ℕ) :
    stepState^[count + 1] bits = frameState (afterInteger^[count + 1] (factorInput bits))
      (integerCodec.put (roundStream (clockInput bits).length (count + 1)
        (factorInput bits) (partsValue (accumulatorInput bits)))) (clockInput bits) := by
  rw [Function.iterate_succ_apply, stepState_formula, iterateState_encoded,
    Function.iterate_succ_apply, roundStream]

theorem factorInput_length (bits : Binary) : (factorInput bits).length ≤ bits.length := firstPayload_length_le bits
theorem accumulatorInput_length (bits : Binary) : (accumulatorInput bits).length ≤ bits.length :=
  (firstPayload_length_le _).trans (secondPayload_length_le bits)
theorem clockInput_length (bits : Binary) : (clockInput bits).length ≤ bits.length :=
  (secondPayload_length_le _).trans (secondPayload_length_le bits)

theorem iterateState_length (bits : Binary) (count : ℕ) :
    (stepState^[count] bits).length ≤
      16 * bits.length * count + 22 * bits.length + 32 * count + 54 := by
  cases count with
  | zero => simp only [Function.iterate_zero, id_eq]; omega
  | succ count =>
      have hf := factorInput_length bits
      have ha := accumulatorInput_length bits
      have hc := clockInput_length bits
      have hi : fits (2 * bits.length + 3) (partsValue (accumulatorInput bits)) :=
        fits_mono (by omega) (partsValue_fits (accumulatorInput bits))
      have hround := roundStream_fits (clockInput bits).length (count + 1) (factorInput bits)
        (partsValue (accumulatorInput bits)) bits.length (2 * bits.length + 3) hf hi
      have hencoded := integerCodec_length_of_fits hround
      have hremain := (afterInteger_iterate_length (factorInput bits) (count + 1)).trans hf
      rw [iterateState_raw_succ, frameState_length]
      nlinarith

noncomputable def productStateSize : Polynomial ℕ := 16 * Polynomial.X ^ 2 + 54 * Polynomial.X + 54

theorem stepState_intermediateSize : PolynomialIntermediateSize stepState productStateSize := by
  intro bits count stage hs
  have h := iterateState_length bits stage
  have hmul := Nat.mul_le_mul_left (16 * bits.length) hs
  simp only [productStateSize, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_ofNat]
  nlinarith

theorem bitPolyTime_iterateState : BitPolyTime (unaryIteration stepState) :=
  bitPolyTime_stepState.unaryIteration productStateSize stepState_intermediateSize

/-- Input is `block state ++ block clock`; the result is the canonical
signed accumulator after one real factor consumption per clock token. -/
def streamProductOutput (bits : Binary) : Binary :=
  RationalToDyadic.normalizedNumerator (accumulatorInput (unaryIteration stepState bits))

theorem bitPolyTime_streamProductOutput : BitPolyTime streamProductOutput := by
  unfold streamProductOutput
  simpa only [Function.comp_def] using RationalToDyadic.bitPolyTime_normalizedNumerator.comp
    (bitPolyTime_accumulatorInput.comp bitPolyTime_iterateState)

theorem streamProductOutput_formula (bits : Binary) :
    streamProductOutput bits = integerCodec.put
      (roundStream (clockInput (firstPayload bits)).length (secondPayload bits).length
        (factorInput (firstPayload bits)) (partsValue (accumulatorInput (firstPayload bits)))) := by
  unfold streamProductOutput unaryIteration
  cases h : (secondPayload bits).length with
  | zero =>
      simp only [Function.iterate_zero, id_eq, RationalToDyadic.normalizedNumerator_formula, roundStream]
  | succ count =>
      rw [iterateState_raw_succ, accumulatorInput_state, RationalToDyadic.normalizedNumerator_formula,
        partsValue_put]

theorem streamProductOutput_encoded (factors precisionClock iterationClock : Binary) (initial : ℤ) :
    streamProductOutput (pack (frameState factors (integerCodec.put initial) precisionClock) iterationClock) =
      integerCodec.put (roundStream precisionClock.length iterationClock.length factors initial) := by
  simp only [streamProductOutput, unaryIteration, firstPayload_pack, secondPayload_pack,
    iterateState_encoded, accumulatorInput_state, RationalToDyadic.normalizedNumerator_formula, partsValue_put]

theorem streamProductOutput_list (factors : List ℤ) (precisionClock : Binary) (initial : ℤ) :
    streamProductOutput (pack (frameState (encodeFactors factors) (integerCodec.put initial) precisionClock)
      (List.replicate factors.length true)) = integerCodec.put (roundList precisionClock.length factors initial) := by
  rw [streamProductOutput_encoded, List.length_replicate, roundStream_encoded]

end AdditiveDichotomyRebuild.BinaryDyadicFixedPrecision
