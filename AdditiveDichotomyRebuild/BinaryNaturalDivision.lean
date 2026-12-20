import AdditiveDichotomyRebuild.BinaryNaturalDivisionSize

/-!
# Actual polynomial-time joint quotient and remainder

An initial divisor weight is computed as `b * 2^k`, where `k` is the actual
numerator payload length. Exactly `k + 1` unary clock tokens drive the
verified high-to-low arithmetic rounds. The extra round covers every
noncanonical natural payload's implicit high bit. The final two output
blocks are the canonical quotient and remainder. All decoding, power,
multiplication, subtraction, addition, comparison, shifting, and looping
are backed by the actual finite machines imported by this module.
-/
namespace AdditiveDichotomyRebuild.BinaryNaturalDivision

open ComputationalBitModel Computability BinaryAdditionMachine
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)
open BinaryNaturalMultiplication
open BinaryBlockDecoderMachine BinarySecondBlockDecoder
set_option maxHeartbeats 500000

def initialWeight (bits : Binary) : Binary :=
  productPayload (pack (secondPayload bits)
    (BinaryNaturalPower.powerPayload (pack (encodeNat 2) (firstPayload bits))))

def initialRemainder (bits : Binary) : Binary :=
  productPayload (pack (firstPayload bits) (encodeNat 1))

def divisionInitial (bits : Binary) : Binary :=
  state (initialWeight bits) (initialRemainder bits) (encodeNat 0)

/-- Every numerator bit is charged once, together with the implicit-high-bit
round required by accepted noncanonical natural payloads. -/
def divisionClock (bits : Binary) : Binary := firstPayload bits ++ [true]

def divisionInput (bits : Binary) : Binary := pack (divisionInitial bits) (divisionClock bits)

def divisionFinal (bits : Binary) : Binary := unaryIteration roundStep (divisionInput bits)

/-- Canonical quotient block followed by canonical remainder block. -/
def divisionBlocks (bits : Binary) : Binary :=
  pack (quotientPayload (divisionFinal bits)) (remainderPayload (divisionFinal bits))

def quotientBlocks (bits : Binary) : Binary := block (firstPayload (divisionBlocks bits))
def remainderBlocks (bits : Binary) : Binary := block (secondPayload (divisionBlocks bits))

theorem bitPolyTime_initialWeight : BitPolyTime initialWeight :=
  bitPolyTime_productPayload.comp (bitPolyTime_secondPayload.pair
    (BinaryNaturalPower.bitPolyTime_powerPayload.comp
      ((bitPolyTime_const (encodeNat 2)).pair bitPolyTime_firstPayload)))

theorem bitPolyTime_initialRemainder : BitPolyTime initialRemainder :=
  bitPolyTime_productPayload.comp (bitPolyTime_firstPayload.pair (bitPolyTime_const (encodeNat 1)))

theorem bitPolyTime_divisionInitial : BitPolyTime divisionInitial :=
  bitPolyTime_initialWeight.pair (bitPolyTime_initialRemainder.pair (bitPolyTime_const (encodeNat 0)))

theorem bitPolyTime_divisionClock : BitPolyTime divisionClock :=
  (BinarySuffixMachine.bitPolyTime_append_fixed [true]).comp bitPolyTime_firstPayload

theorem bitPolyTime_divisionInput : BitPolyTime divisionInput :=
  bitPolyTime_divisionInitial.pair bitPolyTime_divisionClock

theorem bitPolyTime_divisionFinal : BitPolyTime divisionFinal := by
  have h := bitPolyTime_iterateRound.comp bitPolyTime_divisionInput
  unfold divisionFinal
  simpa only [Function.comp_def] using h

/-- No runtime or intermediate-size hypothesis remains in this theorem. -/
theorem bitPolyTime_divisionBlocks : BitPolyTime divisionBlocks := by
  have h := (bitPolyTime_quotientPayload.comp bitPolyTime_divisionFinal).pair
    (bitPolyTime_remainderPayload.comp bitPolyTime_divisionFinal)
  unfold divisionBlocks
  simpa only [Function.comp_def, pack, binaryCodec] using h

theorem bitPolyTime_quotientBlocks : BitPolyTime quotientBlocks := by
  have h := BinaryCodecMachine.bitPolyTime_block.comp (bitPolyTime_firstPayload.comp bitPolyTime_divisionBlocks)
  unfold quotientBlocks
  simpa only [Function.comp_def] using h

theorem bitPolyTime_remainderBlocks : BitPolyTime remainderBlocks := by
  have h := BinaryCodecMachine.bitPolyTime_block.comp (bitPolyTime_secondPayload.comp bitPolyTime_divisionBlocks)
  unfold remainderBlocks
  simpa only [Function.comp_def] using h

theorem initialWeight_formula (bits : Binary) :
    initialWeight bits = encodeNat (decodeNat (secondPayload bits) * 2 ^ (firstPayload bits).length) := by
  simp only [initialWeight, BinaryNaturalPower.productPayload_pack,
    BinaryNaturalPower.powerPayload_formula, firstPayload_pack, secondPayload_pack, decode_encodeNat]

theorem initialRemainder_formula (bits : Binary) :
    initialRemainder bits = encodeNat (decodeNat (firstPayload bits)) := by
  simp only [initialRemainder, BinaryNaturalPower.productPayload_pack, decode_encodeNat, Nat.mul_one]

theorem divisionInitial_formula (bits : Binary) :
    divisionInitial bits = encodeState
      (decodeNat (secondPayload bits) * 2 ^ (firstPayload bits).length,
        decodeNat (firstPayload bits), 0) := by
  rw [divisionInitial, initialWeight_formula, initialRemainder_formula]
  rfl

theorem divisionFinal_formula (bits : Binary) :
    divisionFinal bits = encodeState
      (arithmeticRound^[(firstPayload bits).length + 1]
        (decodeNat (secondPayload bits) * 2 ^ (firstPayload bits).length,
          decodeNat (firstPayload bits), 0)) := by
  simp only [divisionFinal, unaryIteration, divisionInput, firstPayload_pack, secondPayload_pack,
    divisionClock, List.length_append, List.length_singleton, divisionInitial_formula,
    iterate_encodeState]

/-- The actual decoder can add at most one implicit high bit. -/
theorem decodeNat_lt_word_bound (bits : Binary) : decodeNat bits < 2 ^ (bits.length + 1) := by
  have hlength := BinaryNaturalPower.encode_decode_length bits
  have hvalue := BinaryNaturalPower.valueBits_lt_two_pow_length (encodeNat (decodeNat bits))
  rw [valueBits_encodeNat] at hvalue
  exact hvalue.trans_le (Nat.pow_le_pow_right (by decide) hlength)

/-- Exact numerical correctness for the actual decoded values, including
noncanonical inputs. Positive denominator is needed only for this numerical
specification; the machine itself halts on every bitstring. -/
theorem divisionBlocks_formula (bits : Binary) (hb : 0 < decodeNat (secondPayload bits)) :
    divisionBlocks bits =
      natCodec.put (decodeNat (firstPayload bits) / decodeNat (secondPayload bits)) ++
      natCodec.put (decodeNat (firstPayload bits) % decodeNat (secondPayload bits)) := by
  have ha := decodeNat_lt_word_bound (firstPayload bits)
  have hbound : decodeNat (firstPayload bits) <
      decodeNat (secondPayload bits) * 2 ^ ((firstPayload bits).length + 1) := by
    nlinarith
  have hresult := arithmeticRound_div_mod (decodeNat (firstPayload bits))
    (decodeNat (secondPayload bits)) (firstPayload bits).length hb hbound
  rw [divisionBlocks, divisionFinal_formula]
  simp only [encodeState, quotientPayload_state, remainderPayload_state]
  rw [hresult]
  rfl

/-- Every pair accepted by the natural codec is covered. Both payloads may
be noncanonical, and data following the second block are ignored. -/
theorem divisionBlocks_accepted_exact (bits tail suffix : Binary) (a b : ℕ)
    (ha : natCodec.get bits = some (a, tail))
    (hb : natCodec.get tail = some (b, suffix)) (hpos : 0 < b) :
    divisionBlocks bits = natCodec.put (a / b) ++ natCodec.put (a % b) := by
  cases hp : readBlock bits with
  | none => simp [natCodec, hp] at ha
  | some pair =>
      obtain ⟨apayload, rest⟩ := pair
      simp only [natCodec, hp, Option.map_some, Option.some.injEq, Prod.mk.injEq] at ha
      obtain ⟨rfl, rfl⟩ := ha
      cases hq : readBlock rest with
      | none => simp [natCodec, hq] at hb
      | some pair =>
          obtain ⟨bpayload, final⟩ := pair
          simp only [natCodec, hq, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
          obtain ⟨rfl, rfl⟩ := hb
          have hpositive : 0 < decodeNat (secondPayload bits) := by
            simpa [secondPayload, afterFirstBlock, firstPayload, hp, hq] using hpos
          simpa [firstPayload, secondPayload, afterFirstBlock, hp, hq] using
            divisionBlocks_formula bits hpositive

theorem divisionBlocks_on_encoded_pair (a b : ℕ) (hb : 0 < b) :
    divisionBlocks (natCodec.put a ++ natCodec.put b) =
      natCodec.put (a / b) ++ natCodec.put (a % b) := by
  apply divisionBlocks_accepted_exact _ (natCodec.put b) [] a b
  · exact natCodec.get_put a _
  · simpa using natCodec.get_put b []
  · exact hb

theorem divisionBlocks_natCodec_decodes (bits tail suffix : Binary) (a b : ℕ)
    (ha : natCodec.get bits = some (a, tail))
    (hb : natCodec.get tail = some (b, suffix)) (hpos : 0 < b) :
    (natCodec.pair natCodec).decode (divisionBlocks bits) = some (a / b, a % b) := by
  rw [divisionBlocks_accepted_exact bits tail suffix a b ha hb hpos]
  have hdecode := Codec.decode_put (natCodec.pair natCodec) (a / b, a % b)
  exact hdecode

theorem quotientBlocks_accepted_exact (bits tail suffix : Binary) (a b : ℕ)
    (ha : natCodec.get bits = some (a, tail))
    (hb : natCodec.get tail = some (b, suffix)) (hpos : 0 < b) :
    quotientBlocks bits = natCodec.put (a / b) := by
  rw [quotientBlocks, divisionBlocks_accepted_exact bits tail suffix a b ha hb hpos]
  change block (firstPayload (pack (encodeNat (a / b)) (encodeNat (a % b)))) = _
  rw [firstPayload_pack]
  rfl

theorem remainderBlocks_accepted_exact (bits tail suffix : Binary) (a b : ℕ)
    (ha : natCodec.get bits = some (a, tail))
    (hb : natCodec.get tail = some (b, suffix)) (hpos : 0 < b) :
    remainderBlocks bits = natCodec.put (a % b) := by
  rw [remainderBlocks, divisionBlocks_accepted_exact bits tail suffix a b ha hb hpos]
  change block (secondPayload (pack (encodeNat (a / b)) (encodeNat (a % b)))) = _
  rw [secondPayload_pack]
  rfl

end AdditiveDichotomyRebuild.BinaryNaturalDivision
