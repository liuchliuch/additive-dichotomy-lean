import AdditiveDichotomyRebuild.BinaryDyadicSquareRootError
import AdditiveDichotomyRebuild.BinaryDyadicModulus

/-! A genuine polynomial-time dyadic square-root machine. The dyadic
exponent may be an arbitrarily large binary natural. Only its half and
parity are used, so no exponent-sized word is generated. The output
approximates `sqrt (max 0 d.value)` and is always nonnegative. -/
namespace AdditiveDichotomyRebuild.BinaryDyadicSquareRoot

open ComputationalBitModel Computability
open BinaryBlockDecoderMachine BinarySecondBlockDecoder
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack productPayload_pack)
open BinaryNaturalAddition BinaryNaturalMultiplication
open BinaryNaturalDivision (bitPolyTime_const sumPayload_pack)
open BinaryDyadicArithmetic (exponentPayload)
set_option maxHeartbeats 1000000

def precisionClock (bits : Binary) : Binary := firstPayload (BinaryDyadicModulus.afterDyadic bits)

def exponentDivision (bits : Binary) : Binary :=
  BinaryNaturalDivision.divisionBlocks (pack (exponentPayload bits) (encodeNat 2))

def halfExponent (bits : Binary) : Binary := firstPayload (exponentDivision bits)
def parityExponent (bits : Binary) : Binary := secondPayload (exponentDivision bits)

def parityFactor (bits : Binary) : Binary := sumPayload (pack (encodeNat 1) (parityExponent bits))

def parityMagnitude (bits : Binary) : Binary :=
  productPayload (pack (BinaryIntegerArithmetic.positivePayload bits) (parityFactor bits))

def precisionPower (bits : Binary) : Binary :=
  BinaryNaturalPower.powerPayload (pack (encodeNat 4) (precisionClock bits))

def radicandPayload (bits : Binary) : Binary :=
  productPayload (pack (parityMagnitude bits) (precisionPower bits))

def rootNumerator (bits : Binary) : Binary := BinaryNaturalSquareRoot.rootPayload (radicandPayload bits)

def outputExponent (bits : Binary) : Binary :=
  sumPayload (pack (RationalToDyadic.lengthPayload (precisionClock bits))
    (sumPayload (pack (halfExponent bits) (parityExponent bits))))

def outputSqrt (bits : Binary) : Binary :=
  block [false] ++ (block (rootNumerator bits) ++ block (outputExponent bits))

theorem bitPolyTime_precisionClock : BitPolyTime precisionClock := by
  unfold precisionClock
  simpa only [Function.comp_def] using
    bitPolyTime_firstPayload.comp BinaryDyadicModulus.bitPolyTime_afterDyadic

theorem bitPolyTime_exponentDivision : BitPolyTime exponentDivision := by
  unfold exponentDivision
  simpa only [Function.comp_def, pack, binaryCodec] using
    BinaryNaturalDivision.bitPolyTime_divisionBlocks.comp
      (BinaryDyadicArithmetic.bitPolyTime_exponentPayload.pair (bitPolyTime_const (encodeNat 2)))

theorem bitPolyTime_halfExponent : BitPolyTime halfExponent := by
  unfold halfExponent
  simpa only [Function.comp_def] using bitPolyTime_firstPayload.comp bitPolyTime_exponentDivision

theorem bitPolyTime_parityExponent : BitPolyTime parityExponent := by
  unfold parityExponent
  simpa only [Function.comp_def] using bitPolyTime_secondPayload.comp bitPolyTime_exponentDivision

theorem bitPolyTime_parityFactor : BitPolyTime parityFactor := by
  unfold parityFactor
  simpa only [Function.comp_def, pack, binaryCodec] using
    bitPolyTime_sumPayload.comp ((bitPolyTime_const (encodeNat 1)).pair bitPolyTime_parityExponent)

theorem bitPolyTime_parityMagnitude : BitPolyTime parityMagnitude := by
  unfold parityMagnitude
  simpa only [Function.comp_def, pack, binaryCodec] using
    bitPolyTime_productPayload.comp (BinaryIntegerArithmetic.bitPolyTime_positivePayload.pair
      bitPolyTime_parityFactor)

theorem bitPolyTime_precisionPower : BitPolyTime precisionPower := by
  unfold precisionPower
  simpa only [Function.comp_def, pack, binaryCodec] using
    BinaryNaturalPower.bitPolyTime_powerPayload.comp
      ((bitPolyTime_const (encodeNat 4)).pair bitPolyTime_precisionClock)

theorem bitPolyTime_radicandPayload : BitPolyTime radicandPayload := by
  unfold radicandPayload
  simpa only [Function.comp_def, pack, binaryCodec] using
    bitPolyTime_productPayload.comp (bitPolyTime_parityMagnitude.pair bitPolyTime_precisionPower)

theorem bitPolyTime_rootNumerator : BitPolyTime rootNumerator := by
  unfold rootNumerator
  simpa only [Function.comp_def] using
    BinaryNaturalSquareRoot.bitPolyTime_rootPayload.comp bitPolyTime_radicandPayload

theorem bitPolyTime_outputExponent : BitPolyTime outputExponent := by
  unfold outputExponent
  have hm := RationalToDyadic.bitPolyTime_lengthPayload.comp bitPolyTime_precisionClock
  have he := bitPolyTime_sumPayload.comp (bitPolyTime_halfExponent.pair bitPolyTime_parityExponent)
  simpa only [Function.comp_def, pack, binaryCodec] using bitPolyTime_sumPayload.comp (hm.pair he)

/-- Includes all normalization, arithmetic, copying, finite square-root
rounds and framing on arbitrary binary inputs, not just accepted requests. -/
theorem bitPolyTime_outputSqrt : BitPolyTime outputSqrt := by
  unfold outputSqrt
  have hn := BinaryCodecMachine.bitPolyTime_block.comp bitPolyTime_rootNumerator
  have he := BinaryCodecMachine.bitPolyTime_block.comp bitPolyTime_outputExponent
  simpa only [Function.comp_def] using (bitPolyTime_const (block [false])).append (hn.append he)

theorem exponentDivision_formula (bits : Binary) :
    exponentDivision bits = natCodec.put (decodeNat (exponentPayload bits) / 2) ++
      natCodec.put (decodeNat (exponentPayload bits) % 2) := by
  unfold exponentDivision
  have h := BinaryNaturalDivision.divisionBlocks_formula
    (pack (exponentPayload bits) (encodeNat 2)) (by simp)
  simpa only [firstPayload_pack, secondPayload_pack, decode_encodeNat] using h

theorem halfExponent_formula (bits : Binary) :
    halfExponent bits = encodeNat (decodeNat (exponentPayload bits) / 2) := by
  rw [halfExponent, exponentDivision_formula]
  exact firstPayload_pack _ _

theorem parityExponent_formula (bits : Binary) :
    parityExponent bits = encodeNat (decodeNat (exponentPayload bits) % 2) := by
  rw [parityExponent, exponentDivision_formula]
  exact secondPayload_pack _ _

theorem rootNumerator_formula (bits : Binary) :
    rootNumerator bits = encodeNat (Nat.sqrt
      (decodeNat (BinaryIntegerArithmetic.positivePayload bits) *
        (1 + decodeNat (exponentPayload bits) % 2) * 4 ^ (precisionClock bits).length)) := by
  simp only [rootNumerator, BinaryNaturalSquareRoot.rootPayload_formula, radicandPayload,
    parityMagnitude, productPayload_pack, parityFactor, sumPayload_pack, parityExponent_formula,
    precisionPower, BinaryNaturalPower.powerPayload_formula, firstPayload_pack,
    secondPayload_pack, decode_encodeNat]

theorem outputExponent_formula (bits : Binary) :
    outputExponent bits = encodeNat
      ((precisionClock bits).length + decodeNat (exponentPayload bits) / 2 +
        decodeNat (exponentPayload bits) % 2) := by
  simp only [outputExponent, sumPayload_pack, halfExponent_formula, parityExponent_formula,
    RationalToDyadic.lengthPayload_formula, decode_encodeNat, Nat.add_assoc]

theorem positivePayload_of_acceptance (bits rest : Binary) (d : ComputationalBitModel.Dyadic)
    (hd : dyadicCodec.get bits = some (d, rest)) :
    BinaryIntegerArithmetic.positivePayload bits = encodeNat (positiveMagnitude d) := by
  obtain ⟨r, t, hs, hn, he⟩ := BinaryDyadicArithmetic.dyadicCodec_get_parts bits rest d hd
  have hsign : firstPayload bits = [d.1] := by simp [firstPayload, hs]
  have hmag := (BinaryDyadicArithmetic.payloads_of_dyadic_acceptance bits rest d hd).1
  change decodeNat (secondPayload bits) = d.2.1 at hmag
  rw [BinaryIntegerArithmetic.positivePayload_formula, hsign, hmag]
  rcases d with ⟨s, n, e⟩
  cases s <;> simp [positiveMagnitude, show decodeNat [false] = 2 from by decide,
    show decodeNat [true] = 1 from by decide]

/-- Exact output for every accepted dyadic prefix and unary clock. In
particular negative zero and noncanonical binary exponents are covered. -/
theorem outputSqrt_accepted_exact (bits rest suffix clock : Binary) (d : ComputationalBitModel.Dyadic)
    (hd : dyadicCodec.get bits = some (d, rest))
    (hc : readBlock rest = some (clock, suffix)) :
    outputSqrt bits = dyadicCodec.put (approximation d clock.length) := by
  have he := (BinaryDyadicArithmetic.payloads_of_dyadic_acceptance bits rest d hd).2
  have ht := BinaryDyadicModulus.afterDyadic_accepted bits rest d hd
  have hclock : precisionClock bits = clock := by
    simp only [precisionClock, ht, firstPayload, hc, Option.map_some, Option.getD_some]
  rw [outputSqrt, rootNumerator_formula, outputExponent_formula,
    positivePayload_of_acceptance bits rest d hd, decode_encodeNat, he, hclock]
  rfl

theorem outputSqrt_correct (bits rest suffix clock : Binary) (d : ComputationalBitModel.Dyadic)
    (hd : dyadicCodec.get bits = some (d, rest))
    (hc : readBlock rest = some (clock, suffix)) :
    ∃ q : ComputationalBitModel.Dyadic, dyadicCodec.decode (outputSqrt bits) = some q ∧
      q.1 = false ∧ 0 ≤ q.value ∧
      |q.value - Real.sqrt (max 0 d.value)| ≤ (2 : ℝ) ^ (-(clock.length : ℤ)) := by
  refine ⟨approximation d clock.length, ?_, rfl, approximation_nonnegative _ _, approximation_error _ _⟩
  rw [outputSqrt_accepted_exact bits rest suffix clock d hd hc]
  exact dyadicCodec.decode_put _

/-- Appending the precision request is valid for every accepted dyadic
output, including outputs that are not the codec's canonical printing. -/
theorem dyadicCodec_append_stable : dyadicCodec.AppendStable := by
  intro bits d rest hd suffix
  obtain ⟨r, t, hs, hn, he⟩ := BinaryDyadicArithmetic.dyadicCodec_get_parts bits rest d hd
  have hs' := readBlock_append_of_eq bits [d.1] r hs suffix
  have hn' := natCodec_append_stable r d.2.1 t hn suffix
  have he' := natCodec_append_stable t d.2.2 rest he suffix
  simp [dyadicCodec, binaryCodec, Codec.pair, hs', hn', he']

theorem outputSqrt_on_decoded (bits clock : Binary) (d : ComputationalBitModel.Dyadic)
    (hd : dyadicCodec.decode bits = some d) :
    ∃ q : ComputationalBitModel.Dyadic,
      dyadicCodec.decode (outputSqrt (bits ++ block clock)) = some q ∧
      q.1 = false ∧ 0 ≤ q.value ∧
      |q.value - Real.sqrt (max 0 d.value)| ≤ (2 : ℝ) ^ (-(clock.length : ℤ)) := by
  have hget := dyadicCodec_append_stable bits d [] (dyadicCodec.get_eq_of_decode_eq hd) (block clock)
  exact outputSqrt_correct _ (block clock) [] clock d (by simpa only [List.nil_append] using hget)
    (by simpa using readBlock_block_append clock [])

theorem outputSqrt_on_encoded (d : ComputationalBitModel.Dyadic) (clock : Binary) :
    ∃ q : ComputationalBitModel.Dyadic,
      dyadicCodec.decode (outputSqrt (dyadicCodec.put d ++ block clock)) = some q ∧
      q.1 = false ∧ 0 ≤ q.value ∧
      |q.value - Real.sqrt (max 0 d.value)| ≤ (2 : ℝ) ^ (-(clock.length : ℤ)) :=
  outputSqrt_correct _ (block clock) [] clock d (dyadicCodec.get_put d _)
    (by simpa using readBlock_block_append clock [])

end AdditiveDichotomyRebuild.BinaryDyadicSquareRoot
