import AdditiveDichotomyRebuild.BinaryDyadicModulus

/-! Modulus for the common fixed-precision integer format: two consecutive
signed integer codes and one escaped unary clock. The two integers denote
the real and imaginary numerators over `2 ^ clock.length`. All conversion,
normalization and modulus operations are actual finite bit machines. -/
namespace AdditiveDichotomyRebuild.BinaryFixedPrecisionModulus

set_option maxHeartbeats 1000000

open ComputationalBitModel Computability BinaryIntegerArithmetic
open BinaryBlockDecoderMachine BinarySecondBlockDecoder
open BinaryAlgebraicComplexApproximation

def coordinate (z : ℤ) (m : ℕ) : ComputationalBitModel.Dyadic := (decide (z < 0), z.natAbs, m)

noncomputable def complexValue (a b : ℤ) (m : ℕ) : ℂ :=
  ((a : ℝ) / (2 : ℝ) ^ m : ℂ) + ((b : ℝ) / (2 : ℝ) ^ m : ℂ) * Complex.I

theorem coordinate_value (z : ℤ) (m : ℕ) :
    (coordinate z m).value = (z : ℝ) / (2 : ℝ) ^ m := by
  cases z <;> simp [coordinate, Dyadic.value]

theorem complexValue_coordinates (a b : ℤ) (m : ℕ) :
    BinaryAlgebraicComplexApproximation.complexValue (coordinate a m, coordinate b m) =
      complexValue a b m := by
  simp [BinaryAlgebraicComplexApproximation.complexValue, coordinate_value, complexValue]

theorem coordinate_put (z : ℤ) (m : ℕ) :
    integerCodec.put z ++ natCodec.put m = dyadicCodec.put (coordinate z m) := by
  simp only [integerCodec_put, BinaryNaturalPower.pack, coordinate, dyadicCodec,
    Codec.pair, binaryCodec, natCodec, List.append_assoc]

def precisionClock (bits : Binary) : Binary := firstPayload (afterInteger (afterInteger bits))
def exponentPayload (bits : Binary) : Binary := RationalToDyadic.lengthPayload (precisionClock bits)

def firstCoordinate (bits : Binary) : Binary :=
  RationalToDyadic.normalizedNumerator bits ++ block (exponentPayload bits)

def secondCoordinate (bits : Binary) : Binary :=
  RationalToDyadic.normalizedNumerator (afterInteger bits) ++ block (exponentPayload bits)

def dyadicRequest (bits : Binary) : Binary :=
  (firstCoordinate bits ++ secondCoordinate bits) ++ block (precisionClock bits)

def outputNorm (bits : Binary) : Binary := BinaryDyadicModulus.outputNorm (dyadicRequest bits)

theorem bitPolyTime_precisionClock : BitPolyTime precisionClock :=
  bitPolyTime_firstPayload.comp (bitPolyTime_afterInteger.comp bitPolyTime_afterInteger)

theorem bitPolyTime_exponentPayload : BitPolyTime exponentPayload := by
  unfold exponentPayload
  simpa only [Function.comp_def] using
    RationalToDyadic.bitPolyTime_lengthPayload.comp bitPolyTime_precisionClock

theorem bitPolyTime_firstCoordinate : BitPolyTime firstCoordinate := by
  unfold firstCoordinate
  simpa only [Function.comp_def] using RationalToDyadic.bitPolyTime_normalizedNumerator.append
    (BinaryCodecMachine.bitPolyTime_block.comp bitPolyTime_exponentPayload)

theorem bitPolyTime_secondCoordinate : BitPolyTime secondCoordinate := by
  unfold secondCoordinate
  simpa only [Function.comp_def] using
    (RationalToDyadic.bitPolyTime_normalizedNumerator.comp bitPolyTime_afterInteger).append
      (BinaryCodecMachine.bitPolyTime_block.comp bitPolyTime_exponentPayload)

theorem bitPolyTime_dyadicRequest : BitPolyTime dyadicRequest := by
  unfold dyadicRequest
  simpa only [Function.comp_def] using
    (bitPolyTime_firstCoordinate.append bitPolyTime_secondCoordinate).append
      (BinaryCodecMachine.bitPolyTime_block.comp bitPolyTime_precisionClock)

theorem bitPolyTime_outputNorm : BitPolyTime outputNorm := by
  unfold outputNorm
  simpa only [Function.comp_def] using BinaryDyadicModulus.bitPolyTime_outputNorm.comp
    bitPolyTime_dyadicRequest

theorem firstCoordinate_formula (bits : Binary) :
    firstCoordinate bits = dyadicCodec.put
      (coordinate (partsValue bits) (precisionClock bits).length) := by
  rw [firstCoordinate, RationalToDyadic.normalizedNumerator_formula, exponentPayload,
    RationalToDyadic.lengthPayload_formula]
  exact coordinate_put _ _

theorem secondCoordinate_formula (bits : Binary) :
    secondCoordinate bits = dyadicCodec.put
      (coordinate (partsValue (afterInteger bits)) (precisionClock bits).length) := by
  rw [secondCoordinate, RationalToDyadic.normalizedNumerator_formula, exponentPayload,
    RationalToDyadic.lengthPayload_formula]
  exact coordinate_put _ _

theorem dyadicRequest_formula (bits : Binary) :
    dyadicRequest bits = BinaryDyadicModulus.request
      (coordinate (partsValue bits) (precisionClock bits).length,
        coordinate (partsValue (afterInteger bits)) (precisionClock bits).length)
      (precisionClock bits) := by
  rw [dyadicRequest, firstCoordinate_formula, secondCoordinate_formula]
  rfl

theorem outputNorm_formula (bits : Binary) :
    outputNorm bits = dyadicCodec.put (BinaryDyadicModulus.approximation
      (partsValue bits).natAbs (partsValue (afterInteger bits)).natAbs
      (precisionClock bits).length (precisionClock bits).length) := by
  rw [outputNorm, dyadicRequest_formula]
  let d := (coordinate (partsValue bits) (precisionClock bits).length,
    coordinate (partsValue (afterInteger bits)) (precisionClock bits).length)
  exact BinaryDyadicModulus.outputNorm_accepted_exact
    (BinaryDyadicModulus.request d (precisionClock bits)) (block (precisionClock bits)) []
    (precisionClock bits) d (complexCodec.get_put d _)
    (by simpa using readBlock_block_append (precisionClock bits) [])

/-- Prefix correctness includes accepted noncanonical magnitudes, either
sign of zero, and arbitrary data following the actual precision clock. -/
theorem outputNorm_accepted_exact (bits tail rest suffix clock : Binary) (a b : ℤ)
    (ha : integerCodec.get bits = some (a, tail))
    (hb : integerCodec.get tail = some (b, rest))
    (hc : readBlock rest = some (clock, suffix)) :
    outputNorm bits = dyadicCodec.put
      (BinaryDyadicModulus.approximation a.natAbs b.natAbs clock.length clock.length) := by
  have hpa := integerCodec_get_parts bits tail a ha
  have hpb := integerCodec_get_parts tail rest b hb
  have hclock : precisionClock bits = clock := by
    simp only [precisionClock, hpa.2, hpb.2, firstPayload, hc, Option.map_some, Option.getD_some]
  rw [outputNorm_formula, hpa.1, hpa.2, hpb.1, hclock]

theorem outputNorm_correct (bits tail rest suffix clock : Binary) (a b : ℤ)
    (ha : integerCodec.get bits = some (a, tail))
    (hb : integerCodec.get tail = some (b, rest))
    (hc : readBlock rest = some (clock, suffix)) :
    ∃ q : ComputationalBitModel.Dyadic, dyadicCodec.decode (outputNorm bits) = some q ∧
      q.1 = false ∧ 0 ≤ q.value ∧
      |q.value - ‖complexValue a b clock.length‖| ≤ (2 : ℝ) ^ (-(clock.length : ℤ)) := by
  have hpa := integerCodec_get_parts bits tail a ha
  have hpb := integerCodec_get_parts tail rest b hb
  have hclock : precisionClock bits = clock := by
    simp only [precisionClock, hpa.2, hpb.2, firstPayload, hc, Option.map_some, Option.getD_some]
  have hrequest : dyadicRequest bits = BinaryDyadicModulus.request
      (coordinate a clock.length, coordinate b clock.length) clock := by
    rw [dyadicRequest_formula, hpa.1, hpa.2, hpb.1, hclock]
  obtain ⟨q, hq, hs, hp, he⟩ := BinaryDyadicModulus.outputNorm_on_request
    (coordinate a clock.length, coordinate b clock.length) clock rfl
  refine ⟨q, ?_, hs, hp, ?_⟩
  · simpa only [outputNorm, hrequest] using hq
  · simpa only [complexValue_coordinates] using he

theorem outputNorm_on_encoded (a b : ℤ) (clock : Binary) :
    ∃ q : ComputationalBitModel.Dyadic,
      dyadicCodec.decode (outputNorm (integerCodec.put a ++ (integerCodec.put b ++ block clock))) = some q ∧
      q.1 = false ∧ 0 ≤ q.value ∧
      |q.value - ‖complexValue a b clock.length‖| ≤ (2 : ℝ) ^ (-(clock.length : ℤ)) :=
  outputNorm_correct _ (integerCodec.put b ++ block clock) (block clock) [] clock a b
    (integerCodec.get_put a _) (integerCodec.get_put b _)
    (by simpa using readBlock_block_append clock [])

end AdditiveDichotomyRebuild.BinaryFixedPrecisionModulus
