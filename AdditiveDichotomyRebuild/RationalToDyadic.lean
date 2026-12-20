import AdditiveDichotomyRebuild.RationalToDyadicPrimitives
import AdditiveDichotomyRebuild.RationalToDyadicFlatten
import AdditiveDichotomyRebuild.RationalToDyadicError

/-! Actual finite-machine truncation of a raw signed fraction to dyadic
precision. Input is an integer code, a natural denominator code, and an
escaped unary precision word. All machines halt on every input; numerical
correctness requires only accepted codes and a positive denominator. -/
namespace AdditiveDichotomyRebuild.RationalToDyadic

open ComputationalBitModel Computability BinaryIntegerArithmetic
open BinaryBlockDecoderMachine BinarySecondBlockDecoder
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack productPayload_pack)
open BinaryNaturalDivision (bitPolyTime_const)
open BinaryNaturalMultiplication

def normalizedNumerator (bits : Binary) : Binary :=
  normalizePair (pack (positivePayload bits) (negativePayload bits))

def signPayload (bits : Binary) : Binary := firstPayload (normalizedNumerator bits)
def magnitudePayload (bits : Binary) : Binary := secondPayload (normalizedNumerator bits)
def denominatorPayload (bits : Binary) : Binary := firstPayload (afterInteger bits)
def precisionClock (bits : Binary) : Binary := secondPayload (afterInteger bits)

def scalePayload (bits : Binary) : Binary :=
  BinaryNaturalPower.powerPayload (pack (encodeNat 2) (precisionClock bits))

def scaledNumeratorPayload (bits : Binary) : Binary :=
  productPayload (pack (magnitudePayload bits) (scalePayload bits))

def quotientPayload (bits : Binary) : Binary :=
  firstPayload (BinaryNaturalDivision.divisionBlocks
    (pack (scaledNumeratorPayload bits) (denominatorPayload bits)))

def exponentPayload (bits : Binary) : Binary := lengthPayload (precisionClock bits)

def output (bits : Binary) : Binary :=
  block (signPayload bits) ++ (block (quotientPayload bits) ++ block (exponentPayload bits))

theorem bitPolyTime_normalizedNumerator : BitPolyTime normalizedNumerator := by
  unfold normalizedNumerator
  simpa only [Function.comp_def, pack, binaryCodec] using
    bitPolyTime_normalizePair.comp (bitPolyTime_positivePayload.pair bitPolyTime_negativePayload)

theorem bitPolyTime_signPayload : BitPolyTime signPayload := by
  unfold signPayload
  simpa only [Function.comp_def] using bitPolyTime_firstPayload.comp bitPolyTime_normalizedNumerator

theorem bitPolyTime_magnitudePayload : BitPolyTime magnitudePayload := by
  unfold magnitudePayload
  simpa only [Function.comp_def] using bitPolyTime_secondPayload.comp bitPolyTime_normalizedNumerator

theorem bitPolyTime_denominatorPayload : BitPolyTime denominatorPayload :=
  bitPolyTime_firstPayload.comp bitPolyTime_afterInteger

theorem bitPolyTime_precisionClock : BitPolyTime precisionClock :=
  bitPolyTime_secondPayload.comp bitPolyTime_afterInteger

theorem bitPolyTime_scalePayload : BitPolyTime scalePayload := by
  unfold scalePayload
  simpa only [Function.comp_def, pack, binaryCodec] using
    BinaryNaturalPower.bitPolyTime_powerPayload.comp
      ((bitPolyTime_const (encodeNat 2)).pair bitPolyTime_precisionClock)

theorem bitPolyTime_scaledNumeratorPayload : BitPolyTime scaledNumeratorPayload := by
  unfold scaledNumeratorPayload
  simpa only [Function.comp_def, pack, binaryCodec] using
    bitPolyTime_productPayload.comp (bitPolyTime_magnitudePayload.pair bitPolyTime_scalePayload)

theorem bitPolyTime_quotientPayload : BitPolyTime quotientPayload := by
  unfold quotientPayload
  simpa only [Function.comp_def, pack, binaryCodec] using
    bitPolyTime_firstPayload.comp (BinaryNaturalDivision.bitPolyTime_divisionBlocks.comp
      (bitPolyTime_scaledNumeratorPayload.pair bitPolyTime_denominatorPayload))

theorem bitPolyTime_exponentPayload : BitPolyTime exponentPayload := by
  unfold exponentPayload
  simpa only [Function.comp_def] using bitPolyTime_lengthPayload.comp bitPolyTime_precisionClock

/-- Polynomial runtime for all input words, including malformed input and
zero denominators. Precision is charged by its physical unary word length. -/
theorem bitPolyTime_output : BitPolyTime output := by
  have hs := BinaryCodecMachine.bitPolyTime_block.comp bitPolyTime_signPayload
  have hq := BinaryCodecMachine.bitPolyTime_block.comp bitPolyTime_quotientPayload
  have hm := BinaryCodecMachine.bitPolyTime_block.comp bitPolyTime_exponentPayload
  unfold output
  simpa only [Function.comp_def] using hs.append (hq.append hm)

theorem normalizedNumerator_formula (bits : Binary) :
    normalizedNumerator bits = integerCodec.put (partsValue bits) := normalizePair_pack _ _

theorem signPayload_formula (bits : Binary) : signPayload bits = [decide (partsValue bits < 0)] := by
  rw [signPayload, normalizedNumerator_formula, integerCodec_put, firstPayload_pack]

theorem magnitudePayload_formula (bits : Binary) :
    magnitudePayload bits = encodeNat (partsValue bits).natAbs := by
  rw [magnitudePayload, normalizedNumerator_formula, integerCodec_put, secondPayload_pack]

theorem scalePayload_formula (bits : Binary) :
    scalePayload bits = encodeNat (2 ^ (precisionClock bits).length) := by
  simp only [scalePayload, BinaryNaturalPower.powerPayload_formula,
    firstPayload_pack, secondPayload_pack, decode_encodeNat]

theorem scaledNumeratorPayload_formula (bits : Binary) :
    scaledNumeratorPayload bits = encodeNat ((partsValue bits).natAbs * 2 ^ (precisionClock bits).length) := by
  simp only [scaledNumeratorPayload, productPayload_pack, magnitudePayload_formula,
    scalePayload_formula, decode_encodeNat]

theorem quotientPayload_formula (bits : Binary) (hd : 0 < decodeNat (denominatorPayload bits)) :
    quotientPayload bits = encodeNat
      ((partsValue bits).natAbs * 2 ^ (precisionClock bits).length / decodeNat (denominatorPayload bits)) := by
  have h := BinaryNaturalDivision.divisionBlocks_formula
    (pack (scaledNumeratorPayload bits) (denominatorPayload bits))
    (by simpa only [secondPayload_pack] using hd)
  simp only [firstPayload_pack, secondPayload_pack] at h
  rw [quotientPayload, h]
  simp only [natCodec, firstPayload_block_append, scaledNumeratorPayload_formula, decode_encodeNat]

theorem exponentPayload_formula (bits : Binary) :
    exponentPayload bits = encodeNat (precisionClock bits).length := lengthPayload_formula _

theorem output_formula (bits : Binary) (hd : 0 < decodeNat (denominatorPayload bits)) :
    output bits = dyadicCodec.put
      (approximation (partsValue bits) (decodeNat (denominatorPayload bits)) (precisionClock bits).length) := by
  rw [output, signPayload_formula, quotientPayload_formula bits hd, exponentPayload_formula]
  rfl

/-- Exact output for every accepted raw fraction, including noncanonical
natural payloads and negative zero. Every precision payload bit is one
clock token; its bit value is irrelevant to the unary count. -/
theorem output_accepted_exact (bits numeratorTail denominatorTail suffix : Binary)
    (numerator : ℤ) (denominator : ℕ) (clock : Binary)
    (hn : integerCodec.get bits = some (numerator, numeratorTail))
    (hd : natCodec.get numeratorTail = some (denominator, denominatorTail))
    (hm : readBlock denominatorTail = some (clock, suffix)) (hpos : 0 < denominator) :
    output bits = dyadicCodec.put (approximation numerator denominator clock.length) := by
  have hn' := integerCodec_get_parts bits numeratorTail numerator hn
  have hd' := natCodec_get_payload numeratorTail denominatorTail denominator hd
  have hdv : decodeNat (denominatorPayload bits) = denominator := by
    simpa only [denominatorPayload, hn'.2] using hd'.1
  have hclock : precisionClock bits = clock := by
    simp only [precisionClock, hn'.2, secondPayload, hd'.2, firstPayload, hm,
      Option.map_some, Option.getD_some]
  rw [output_formula bits (by simpa only [hdv] using hpos), hn'.1, hdv, hclock]

theorem output_on_encoded_input (numerator : ℤ) (denominator precision : ℕ)
    (hd : 0 < denominator) :
    output (integerCodec.put numerator ++
      (natCodec.put denominator ++ block (List.replicate precision true))) =
      dyadicCodec.put (approximation numerator denominator precision) := by
  have h := output_accepted_exact _
    (natCodec.put denominator ++ block (List.replicate precision true))
    (block (List.replicate precision true)) [] numerator denominator (List.replicate precision true)
    (integerCodec.get_put numerator _) (natCodec.get_put denominator _)
    (by simpa using readBlock_block_append (List.replicate precision true) []) hd
  simpa only [List.length_replicate] using h

theorem output_accepted_decodes (bits numeratorTail denominatorTail suffix : Binary)
    (numerator : ℤ) (denominator : ℕ) (clock : Binary)
    (hn : integerCodec.get bits = some (numerator, numeratorTail))
    (hd : natCodec.get numeratorTail = some (denominator, denominatorTail))
    (hm : readBlock denominatorTail = some (clock, suffix)) (hpos : 0 < denominator) :
    dyadicCodec.decode (output bits) = some (approximation numerator denominator clock.length) := by
  rw [output_accepted_exact bits numeratorTail denominatorTail suffix numerator denominator clock hn hd hm hpos]
  exact dyadicCodec.decode_put _

theorem output_accepted_error (bits numeratorTail denominatorTail suffix : Binary)
    (numerator : ℤ) (denominator : ℕ) (clock : Binary)
    (hn : integerCodec.get bits = some (numerator, numeratorTail))
    (hd : natCodec.get numeratorTail = some (denominator, denominatorTail))
    (hm : readBlock denominatorTail = some (clock, suffix)) (hpos : 0 < denominator) :
    ∃ d : ComputationalBitModel.Dyadic, dyadicCodec.decode (output bits) = some d ∧
      |d.value - (numerator : ℝ) / denominator| ≤ (2 : ℝ) ^ (-(clock.length : ℤ)) :=
  ⟨approximation numerator denominator clock.length,
    output_accepted_decodes bits numeratorTail denominatorTail suffix numerator denominator clock hn hd hm hpos,
    approximation_error_le numerator denominator clock.length hpos⟩

end AdditiveDichotomyRebuild.RationalToDyadic
