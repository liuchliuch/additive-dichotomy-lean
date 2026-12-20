import AdditiveDichotomyRebuild.BinaryIntegerArithmeticCodec

/-!
# Conversion between sign-magnitude integers and pairs of natural numbers

The machines represent an integer as the difference of two natural
numbers. Conversion back to sign-magnitude form sets the negative sign
only when the negative part exceeds the positive part by at least one.
Thus zero always has a canonical sign.
-/
namespace AdditiveDichotomyRebuild.BinaryIntegerArithmetic

open ComputationalBitModel Computability
open BinaryBlockDecoderMachine BinarySecondBlockDecoder
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack productPayload_pack)
open BinaryNaturalDivision (bitPolyTime_const sumPayload_pack differencePayload_pack compareBlocks_pack)
open BinaryNaturalAddition BinaryNaturalMultiplication BinaryNaturalSubtraction BinaryNaturalComparison

def positivePayload (bits : Binary) : Binary :=
  productPayload (pack (secondPayload bits)
    (differencePayload (pack (firstPayload bits) (encodeNat 1))))

def negativePayload (bits : Binary) : Binary :=
  productPayload (pack (secondPayload bits)
    (differencePayload (pack (encodeNat 2) (firstPayload bits))))

def partsValue (bits : Binary) : ℤ :=
  (decodeNat (positivePayload bits) : ℤ) - decodeNat (negativePayload bits)

def afterInteger (bits : Binary) : Binary := afterFirstBlock (afterFirstBlock bits)

theorem bitPolyTime_positivePayload : BitPolyTime positivePayload :=
  bitPolyTime_productPayload.comp (bitPolyTime_secondPayload.pair
    (bitPolyTime_differencePayload.comp (bitPolyTime_firstPayload.pair (bitPolyTime_const (encodeNat 1)))))

theorem bitPolyTime_negativePayload : BitPolyTime negativePayload :=
  bitPolyTime_productPayload.comp (bitPolyTime_secondPayload.pair
    (bitPolyTime_differencePayload.comp ((bitPolyTime_const (encodeNat 2)).pair bitPolyTime_firstPayload)))

theorem bitPolyTime_afterInteger : BitPolyTime afterInteger :=
  bitPolyTime_afterFirstBlock.comp bitPolyTime_afterFirstBlock

theorem positivePayload_formula (bits : Binary) :
    positivePayload bits = encodeNat
      (decodeNat (secondPayload bits) * (decodeNat (firstPayload bits) - 1)) := by
  simp only [positivePayload, productPayload_pack, differencePayload_pack, decode_encodeNat]

theorem negativePayload_formula (bits : Binary) :
    negativePayload bits = encodeNat
      (decodeNat (secondPayload bits) * (2 - decodeNat (firstPayload bits))) := by
  simp only [negativePayload, productPayload_pack, differencePayload_pack, decode_encodeNat]

theorem partsValue_signMagnitude (bits rest tail : Binary) (s : Bool) (n : ℕ)
    (hs : signCodec.get bits = some (s, rest))
    (hn : natCodec.get rest = some (n, tail)) :
    partsValue bits = signedValue s n ∧ afterInteger bits = tail := by
  have hr := (signCodec_get_iff bits rest s).mp hs
  have hn' := natCodec_get_payload rest tail n hn
  have hf : firstPayload bits = [s] := by simp [firstPayload, hr]
  have ht : afterFirstBlock bits = rest := by simp [afterFirstBlock, hr]
  have hm : decodeNat (secondPayload bits) = n := by simpa [secondPayload, ht] using hn'.1
  constructor
  · rw [partsValue, positivePayload_formula, negativePayload_formula,
      decode_encodeNat, decode_encodeNat, hf, hm]
    cases s <;> simp [show decodeNat [false] = 2 from by decide,
      show decodeNat [true] = 1 from by decide, signedValue]
  · simpa only [afterInteger, ht] using hn'.2

/-- Prefix correctness depends only on actual acceptance by the integer
codec, so noncanonical magnitude words and negative zero are included. -/
theorem integerCodec_get_parts (bits tail : Binary) (z : ℤ)
    (h : integerCodec.get bits = some (z, tail)) :
    partsValue bits = z ∧ afterInteger bits = tail := by
  obtain ⟨s, n, rest, hs, hn, rfl⟩ := (integerCodec_get_iff bits tail z).mp h
  exact partsValue_signMagnitude bits rest tail s n hs hn

def positiveDifference (bits : Binary) : Binary :=
  differencePayload (pack (firstPayload bits) (secondPayload bits))

def negativeDifference (bits : Binary) : Binary :=
  differencePayload (pack (secondPayload bits) (firstPayload bits))

def normalizedSign (bits : Binary) : Binary :=
  compareBlocks (pack (encodeNat 1) (negativeDifference bits))

def normalizedMagnitude (bits : Binary) : Binary :=
  sumPayload (pack (positiveDifference bits) (negativeDifference bits))

def normalizePair (bits : Binary) : Binary :=
  pack (normalizedSign bits) (normalizedMagnitude bits)

theorem bitPolyTime_positiveDifference : BitPolyTime positiveDifference :=
  bitPolyTime_differencePayload.comp (bitPolyTime_firstPayload.pair bitPolyTime_secondPayload)

theorem bitPolyTime_negativeDifference : BitPolyTime negativeDifference :=
  bitPolyTime_differencePayload.comp (bitPolyTime_secondPayload.pair bitPolyTime_firstPayload)

theorem bitPolyTime_normalizedSign : BitPolyTime normalizedSign :=
  bitPolyTime_compareBlocks.comp ((bitPolyTime_const (encodeNat 1)).pair bitPolyTime_negativeDifference)

theorem bitPolyTime_normalizedMagnitude : BitPolyTime normalizedMagnitude :=
  bitPolyTime_sumPayload.comp (bitPolyTime_positiveDifference.pair bitPolyTime_negativeDifference)

theorem bitPolyTime_normalizePair : BitPolyTime normalizePair :=
  bitPolyTime_normalizedSign.pair bitPolyTime_normalizedMagnitude

theorem normalizePair_exact (bits : Binary) :
    normalizePair bits = integerCodec.put
      ((decodeNat (firstPayload bits) : ℤ) - decodeNat (secondPayload bits)) := by
  simp only [normalizePair, normalizedSign, normalizedMagnitude, positiveDifference,
    negativeDifference, compareBlocks_pack, differencePayload_pack, sumPayload_pack,
    decode_encodeNat, integerCodec_put, natAbs_difference]
  have h : (1 ≤ decodeNat (secondPayload bits) - decodeNat (firstPayload bits)) ↔
      ((decodeNat (firstPayload bits) : ℤ) - decodeNat (secondPayload bits) < 0) := by omega
  simp only [h]

theorem normalizePair_pack (positive negative : Binary) :
    normalizePair (pack positive negative) =
      integerCodec.put ((decodeNat positive : ℤ) - decodeNat negative) := by
  simpa only [firstPayload_pack, secondPayload_pack] using normalizePair_exact (pack positive negative)

end AdditiveDichotomyRebuild.BinaryIntegerArithmetic
