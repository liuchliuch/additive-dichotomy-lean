import AdditiveDichotomyRebuild.BinaryComplexFixedPrecisionIterationCore

/-! Actual finite iteration of the common-precision complex multiplier.
Raw factor and accumulator words are canonicalized by real signed machines
before each call. All clock consumption, copying, arithmetic, and output
framing are included in the actual unary-iteration construction. -/
namespace AdditiveDichotomyRebuild.BinaryComplexFixedPrecisionIteration

open ComputationalBitModel BinaryIntegerArithmetic
open BinaryComplexFixedPrecision (Numerator pairCodec rawNumerator afterPair multiply)
open BinaryDyadicFixedPrecision (frameState factorInput accumulatorInput clockInput
  bitPolyTime_factorInput bitPolyTime_accumulatorInput bitPolyTime_clockInput
  factorInput_state accumulatorInput_state clockInput_state frameState_length
  factorInput_length accumulatorInput_length clockInput_length)
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)
open BinaryBlockDecoderMachine BinarySecondBlockDecoder
noncomputable section

def normalizeNumeratorOutput (bits : Binary) : Binary :=
  RationalToDyadic.normalizedNumerator bits ++
    RationalToDyadic.normalizedNumerator (afterInteger bits)

theorem bitPolyTime_normalizeNumeratorOutput : BitPolyTime normalizeNumeratorOutput := by
  unfold normalizeNumeratorOutput
  simpa only [Function.comp_def] using RationalToDyadic.bitPolyTime_normalizedNumerator.append
    (RationalToDyadic.bitPolyTime_normalizedNumerator.comp bitPolyTime_afterInteger)

theorem normalizeNumeratorOutput_formula (bits : Binary) :
    normalizeNumeratorOutput bits = pairCodec.put (rawNumerator bits) := by
  simp only [normalizeNumeratorOutput, RationalToDyadic.normalizedNumerator_formula,
    pairCodec, Codec.pair, rawNumerator]

def nextFactors (bits : Binary) : Binary := afterPair (factorInput bits)

def nextAccumulator (bits : Binary) : Binary :=
  BinaryComplexFixedPrecision.multiplyOutput
    (normalizeNumeratorOutput (factorInput bits) ++
      (normalizeNumeratorOutput (accumulatorInput bits) ++ block (clockInput bits)))

def stepState (bits : Binary) : Binary := frameState (nextFactors bits) (nextAccumulator bits) (clockInput bits)

theorem bitPolyTime_nextFactors : BitPolyTime nextFactors :=
  BinaryComplexFixedPrecision.bitPolyTime_afterPair.comp bitPolyTime_factorInput

theorem bitPolyTime_nextAccumulator : BitPolyTime nextAccumulator := by
  unfold nextAccumulator
  simpa only [Function.comp_def] using BinaryComplexFixedPrecision.bitPolyTime_multiplyOutput.comp
    ((bitPolyTime_normalizeNumeratorOutput.comp bitPolyTime_factorInput).append
      ((bitPolyTime_normalizeNumeratorOutput.comp bitPolyTime_accumulatorInput).append
        (BinaryCodecMachine.bitPolyTime_block.comp bitPolyTime_clockInput)))

theorem bitPolyTime_stepState : BitPolyTime stepState := by
  unfold stepState frameState
  simpa only [pack, binaryCodec] using
    bitPolyTime_nextFactors.pair (bitPolyTime_nextAccumulator.pair bitPolyTime_clockInput)

theorem nextAccumulator_formula (bits : Binary) :
    nextAccumulator bits = pairCodec.put
      (multiply (rawNumerator (factorInput bits)) (rawNumerator (accumulatorInput bits)) (clockInput bits).length) := by
  rw [nextAccumulator, normalizeNumeratorOutput_formula, normalizeNumeratorOutput_formula,
    BinaryComplexFixedPrecision.multiplyOutput_on_encoded]

theorem stepState_formula (bits : Binary) :
    stepState bits = frameState (afterPair (factorInput bits))
      (pairCodec.put (multiply (rawNumerator (factorInput bits))
        (rawNumerator (accumulatorInput bits)) (clockInput bits).length)) (clockInput bits) := by
  rw [stepState, nextFactors, nextAccumulator_formula]

theorem stepState_on_state (factors accumulator clock : Binary) :
    stepState (frameState factors accumulator clock) = frameState (afterPair factors)
      (pairCodec.put (multiply (rawNumerator factors) (rawNumerator accumulator) clock.length)) clock := by
  rw [stepState_formula, factorInput_state, accumulatorInput_state, clockInput_state]

theorem iterateState_encoded (count : ℕ) (factors clock : Binary) (initial : Numerator) :
    stepState^[count] (frameState factors (pairCodec.put initial) clock) =
      frameState (afterPair^[count] factors)
        (pairCodec.put (roundStream clock.length count factors initial)) clock := by
  induction count generalizing factors initial with
  | zero => rfl
  | succ count ih =>
      rw [Function.iterate_succ_apply, stepState_on_state, rawNumerator_put, ih,
        Function.iterate_succ_apply, roundStream]

theorem iterateState_raw_succ (bits : Binary) (count : ℕ) :
    stepState^[count + 1] bits = frameState (afterPair^[count + 1] (factorInput bits))
      (pairCodec.put (roundStream (clockInput bits).length (count + 1)
        (factorInput bits) (rawNumerator (accumulatorInput bits)))) (clockInput bits) := by
  rw [Function.iterate_succ_apply, stepState_formula, iterateState_encoded,
    Function.iterate_succ_apply, roundStream]

theorem iterateState_length (bits : Binary) (count : ℕ) :
    (stepState^[count] bits).length ≤
      32 * bits.length * count + 38 * bits.length + 80 * count + 102 := by
  cases count with
  | zero => simp only [Function.iterate_zero, id_eq]; omega
  | succ count =>
      have hf := factorInput_length bits
      have ha := accumulatorInput_length bits
      have hc := clockInput_length bits
      have hi : fitsPair (2 * bits.length + 3) (rawNumerator (accumulatorInput bits)) :=
        fitsPair_mono (by omega) (rawNumerator_fits (accumulatorInput bits))
      have hround := roundStream_fits (clockInput bits).length (count + 1) (factorInput bits)
        (rawNumerator (accumulatorInput bits)) bits.length (2 * bits.length + 3) hf hi
      have hencoded := pairCodec_length_of_fits hround
      have hremain := (afterPair_iterate_length (factorInput bits) (count + 1)).trans hf
      rw [iterateState_raw_succ, frameState_length]
      nlinarith

noncomputable def productStateSize : Polynomial ℕ := 32 * Polynomial.X ^ 2 + 118 * Polynomial.X + 102

theorem stepState_intermediateSize : PolynomialIntermediateSize stepState productStateSize := by
  intro bits count stage hs
  have h := iterateState_length bits stage
  have hmul := Nat.mul_le_mul_left (32 * bits.length) hs
  simp only [productStateSize, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_ofNat]
  nlinarith

theorem bitPolyTime_iterateState : BitPolyTime (unaryIteration stepState) :=
  bitPolyTime_stepState.unaryIteration productStateSize stepState_intermediateSize

def streamProductOutput (bits : Binary) : Binary :=
  normalizeNumeratorOutput (accumulatorInput (unaryIteration stepState bits))

theorem bitPolyTime_streamProductOutput : BitPolyTime streamProductOutput := by
  unfold streamProductOutput
  simpa only [Function.comp_def] using bitPolyTime_normalizeNumeratorOutput.comp
    (bitPolyTime_accumulatorInput.comp bitPolyTime_iterateState)

theorem streamProductOutput_formula (bits : Binary) :
    streamProductOutput bits = pairCodec.put
      (roundStream (clockInput (firstPayload bits)).length (secondPayload bits).length
        (factorInput (firstPayload bits)) (rawNumerator (accumulatorInput (firstPayload bits)))) := by
  unfold streamProductOutput unaryIteration
  cases h : (secondPayload bits).length with
  | zero =>
      simp only [Function.iterate_zero, id_eq, normalizeNumeratorOutput_formula, roundStream]
  | succ count =>
      rw [iterateState_raw_succ, accumulatorInput_state, normalizeNumeratorOutput_formula, rawNumerator_put]

theorem streamProductOutput_encoded (factors precisionClock iterationClock : Binary) (initial : Numerator) :
    streamProductOutput (pack (frameState factors (pairCodec.put initial) precisionClock) iterationClock) =
      pairCodec.put (roundStream precisionClock.length iterationClock.length factors initial) := by
  simp only [streamProductOutput, unaryIteration, firstPayload_pack, secondPayload_pack,
    iterateState_encoded, accumulatorInput_state, normalizeNumeratorOutput_formula, rawNumerator_put]

theorem streamProductOutput_list (factors : List Numerator) (precisionClock : Binary) (initial : Numerator) :
    streamProductOutput (pack (frameState (encodeFactors factors) (pairCodec.put initial) precisionClock)
      (List.replicate factors.length true)) = pairCodec.put (roundList precisionClock.length factors initial) := by
  rw [streamProductOutput_encoded, List.length_replicate, roundStream_encoded]

end
end AdditiveDichotomyRebuild.BinaryComplexFixedPrecisionIteration
