import AdditiveDichotomyRebuild.BinaryDyadicFixedPrecisionCore

/-! Actual signed division by a unary-specified power of two. Existing
finite natural power/division and integer normalization machines implement
toward-zero rounding, including canonical positive zero on underflow. -/
namespace AdditiveDichotomyRebuild.BinaryDyadicFixedPrecision

open ComputationalBitModel Computability BinaryIntegerArithmetic
open BinaryBlockDecoderMachine BinarySecondBlockDecoder
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)
open BinaryNaturalDivision (bitPolyTime_const)

def precisionClock (bits : Binary) : Binary := firstPayload (afterInteger bits)

def scalePayload (bits : Binary) : Binary :=
  BinaryNaturalPower.powerPayload (pack (encodeNat 2) (precisionClock bits))

def truncationRequest (bits : Binary) : Binary :=
  RationalToDyadic.normalizedNumerator bits ++ (block (scalePayload bits) ++ block [])

def rawTruncation (bits : Binary) : Binary := RationalToDyadic.output (truncationRequest bits)

def truncateOutput (bits : Binary) : Binary := RationalToDyadic.normalizedNumerator (rawTruncation bits)

theorem bitPolyTime_precisionClock : BitPolyTime precisionClock :=
  bitPolyTime_firstPayload.comp bitPolyTime_afterInteger

theorem bitPolyTime_scalePayload : BitPolyTime scalePayload := by
  unfold scalePayload
  simpa only [Function.comp_def, pack, binaryCodec] using BinaryNaturalPower.bitPolyTime_powerPayload.comp
    ((bitPolyTime_const (encodeNat 2)).pair bitPolyTime_precisionClock)

theorem bitPolyTime_truncationRequest : BitPolyTime truncationRequest := by
  unfold truncationRequest
  simpa only [Function.comp_def] using RationalToDyadic.bitPolyTime_normalizedNumerator.append
    ((BinaryCodecMachine.bitPolyTime_block.comp bitPolyTime_scalePayload).append (bitPolyTime_const (block [])))

theorem bitPolyTime_rawTruncation : BitPolyTime rawTruncation := by
  unfold rawTruncation
  simpa only [Function.comp_def] using RationalToDyadic.bitPolyTime_output.comp bitPolyTime_truncationRequest

theorem bitPolyTime_truncateOutput : BitPolyTime truncateOutput := by
  unfold truncateOutput
  simpa only [Function.comp_def] using RationalToDyadic.bitPolyTime_normalizedNumerator.comp bitPolyTime_rawTruncation

theorem scalePayload_formula (bits : Binary) :
    scalePayload bits = encodeNat (2 ^ (precisionClock bits).length) := by
  simp only [scalePayload, BinaryNaturalPower.powerPayload_formula, firstPayload_pack,
    secondPayload_pack, decode_encodeNat]

theorem rawTruncation_formula (bits : Binary) :
    rawTruncation bits = dyadicCodec.put
      (RationalToDyadic.approximation (partsValue bits) (2 ^ (precisionClock bits).length) 0) := by
  rw [rawTruncation, truncationRequest, RationalToDyadic.normalizedNumerator_formula, scalePayload_formula]
  change RationalToDyadic.output (integerCodec.put (partsValue bits) ++
    (natCodec.put (2 ^ (precisionClock bits).length) ++ block [])) = _
  have h := RationalToDyadic.output_accepted_exact
    (integerCodec.put (partsValue bits) ++ (natCodec.put (2 ^ (precisionClock bits).length) ++ block []))
    (natCodec.put (2 ^ (precisionClock bits).length) ++ block []) (block []) []
    (partsValue bits) (2 ^ (precisionClock bits).length) []
    (integerCodec.get_put _ _) (natCodec.get_put _ _)
    (by simpa using readBlock_block_append [] []) (by positivity)
  exact h

theorem partsValue_dyadicCodec_put (dy : ComputationalBitModel.Dyadic) :
    partsValue (dyadicCodec.put dy) = signedValue dy.1 dy.2.1 := by
  have hs : signCodec.get (dyadicCodec.put dy) =
      some (dy.1, natCodec.put dy.2.1 ++ natCodec.put dy.2.2) :=
    signCodec.get_put dy.1 _
  exact (partsValue_signMagnitude (dyadicCodec.put dy) _ _ dy.1 dy.2.1 hs
    (natCodec.get_put dy.2.1 (natCodec.put dy.2.2))).1

/-- Exact all-input behavior. Arbitrary malformed inputs use the existing
total signed interpretation and decoder fallback; no validity premise is
needed for the actual execution or this total function identity. -/
theorem truncateOutput_formula (bits : Binary) :
    truncateOutput bits = integerCodec.put
      (truncateValue (partsValue bits) (precisionClock bits).length) := by
  rw [truncateOutput, RationalToDyadic.normalizedNumerator_formula,
    rawTruncation_formula, partsValue_dyadicCodec_put]
  simp only [RationalToDyadic.approximation, pow_zero, Nat.mul_one, truncateValue]

theorem truncateOutput_accepted_exact (bits tail suffix clock : Binary) (z : ℤ)
    (hz : integerCodec.get bits = some (z, tail))
    (hc : readBlock tail = some (clock, suffix)) :
    truncateOutput bits = integerCodec.put (truncateValue z clock.length) := by
  have h := integerCodec_get_parts bits tail z hz
  rw [truncateOutput_formula, h.1]
  have he : precisionClock bits = clock := by
    simp only [precisionClock, h.2, firstPayload, hc, Option.map_some, Option.getD_some]
  rw [he]

theorem truncateOutput_on_encoded (z : ℤ) (clock : Binary) :
    truncateOutput (integerCodec.put z ++ block clock) = integerCodec.put (truncateValue z clock.length) := by
  exact truncateOutput_accepted_exact _ (block clock) [] clock z (integerCodec.get_put z _)
    (by simpa using readBlock_block_append clock [])

end AdditiveDichotomyRebuild.BinaryDyadicFixedPrecision
