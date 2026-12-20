import AdditiveDichotomyRebuild.BinaryIntegerArithmeticParts

/-! Signed addition, multiplication, and comparison as compositions of
actual finite bit machines. Operands are consecutive sign/magnitude integer
codes. Both arithmetic outputs use canonical sign and magnitude; comparison
returns exactly one Boolean bit. -/
namespace AdditiveDichotomyRebuild.BinaryIntegerArithmetic

open ComputationalBitModel Computability
open BinaryNaturalPower (pack productPayload_pack)
open BinaryNaturalDivision (sumPayload_pack compareBlocks_pack)
open BinaryNaturalAddition BinaryNaturalMultiplication BinaryNaturalComparison

def secondPositive (bits : Binary) : Binary := positivePayload (afterInteger bits)
def secondNegative (bits : Binary) : Binary := negativePayload (afterInteger bits)

theorem bitPolyTime_secondPositive : BitPolyTime secondPositive :=
  bitPolyTime_positivePayload.comp bitPolyTime_afterInteger

theorem bitPolyTime_secondNegative : BitPolyTime secondNegative :=
  bitPolyTime_negativePayload.comp bitPolyTime_afterInteger

def sumPositive (bits : Binary) : Binary :=
  sumPayload (pack (positivePayload bits) (secondPositive bits))

def sumNegative (bits : Binary) : Binary :=
  sumPayload (pack (negativePayload bits) (secondNegative bits))

def addOutput (bits : Binary) : Binary := normalizePair (pack (sumPositive bits) (sumNegative bits))

theorem bitPolyTime_sumPositive : BitPolyTime sumPositive := by
  unfold sumPositive
  simpa only [sumPositive, pack, binaryCodec, Function.comp_def] using
    bitPolyTime_sumPayload.comp (bitPolyTime_positivePayload.pair bitPolyTime_secondPositive)

theorem bitPolyTime_sumNegative : BitPolyTime sumNegative := by
  unfold sumNegative
  simpa only [sumNegative, pack, binaryCodec, Function.comp_def] using
    bitPolyTime_sumPayload.comp (bitPolyTime_negativePayload.pair bitPolyTime_secondNegative)

theorem bitPolyTime_addOutput : BitPolyTime addOutput := by
  unfold addOutput
  simpa only [addOutput, pack, binaryCodec, Function.comp_def] using
    bitPolyTime_normalizePair.comp (bitPolyTime_sumPositive.pair bitPolyTime_sumNegative)

def productPositive (bits : Binary) : Binary :=
  sumPayload (pack
    (productPayload (pack (positivePayload bits) (secondPositive bits)))
    (productPayload (pack (negativePayload bits) (secondNegative bits))))

def productNegative (bits : Binary) : Binary :=
  sumPayload (pack
    (productPayload (pack (positivePayload bits) (secondNegative bits)))
    (productPayload (pack (negativePayload bits) (secondPositive bits))))

def multiplyOutput (bits : Binary) : Binary :=
  normalizePair (pack (productPositive bits) (productNegative bits))

theorem bitPolyTime_productPositive : BitPolyTime productPositive := by
  unfold productPositive
  simpa only [productPositive, pack, binaryCodec, Function.comp_def] using
    bitPolyTime_sumPayload.comp
    ((bitPolyTime_productPayload.comp (bitPolyTime_positivePayload.pair bitPolyTime_secondPositive)).pair
      (bitPolyTime_productPayload.comp (bitPolyTime_negativePayload.pair bitPolyTime_secondNegative)))

theorem bitPolyTime_productNegative : BitPolyTime productNegative := by
  unfold productNegative
  simpa only [productNegative, pack, binaryCodec, Function.comp_def] using
    bitPolyTime_sumPayload.comp
    ((bitPolyTime_productPayload.comp (bitPolyTime_positivePayload.pair bitPolyTime_secondNegative)).pair
      (bitPolyTime_productPayload.comp (bitPolyTime_negativePayload.pair bitPolyTime_secondPositive)))

theorem bitPolyTime_multiplyOutput : BitPolyTime multiplyOutput := by
  unfold multiplyOutput
  simpa only [multiplyOutput, pack, binaryCodec, Function.comp_def] using
    bitPolyTime_normalizePair.comp (bitPolyTime_productPositive.pair bitPolyTime_productNegative)

def compareOutput (bits : Binary) : Binary :=
  compareBlocks (pack
    (sumPayload (pack (positivePayload bits) (secondNegative bits)))
    (sumPayload (pack (secondPositive bits) (negativePayload bits))))

theorem bitPolyTime_compareOutput : BitPolyTime compareOutput := by
  unfold compareOutput
  simpa only [compareOutput, pack, binaryCodec, Function.comp_def] using
    bitPolyTime_compareBlocks.comp
    ((bitPolyTime_sumPayload.comp (bitPolyTime_positivePayload.pair bitPolyTime_secondNegative)).pair
      (bitPolyTime_sumPayload.comp (bitPolyTime_secondPositive.pair bitPolyTime_negativePayload)))

theorem addOutput_formula (bits : Binary) :
    addOutput bits = integerCodec.put (partsValue bits + partsValue (afterInteger bits)) := by
  rw [addOutput, normalizePair_pack]
  simp only [sumPositive, sumNegative, sumPayload_pack, decode_encodeNat,
    secondPositive, secondNegative, partsValue, Nat.cast_add]
  congr 1
  ring

theorem multiplyOutput_formula (bits : Binary) :
    multiplyOutput bits = integerCodec.put (partsValue bits * partsValue (afterInteger bits)) := by
  rw [multiplyOutput, normalizePair_pack]
  simp only [productPositive, productNegative, sumPayload_pack, productPayload_pack,
    decode_encodeNat, secondPositive, secondNegative, partsValue, Nat.cast_add, Nat.cast_mul]
  congr 1
  ring

theorem compareOutput_formula (bits : Binary) :
    compareOutput bits = [decide (partsValue bits ≤ partsValue (afterInteger bits))] := by
  simp only [compareOutput, compareBlocks_pack, sumPayload_pack, decode_encodeNat,
    secondPositive, secondNegative]
  have h : (decodeNat (positivePayload bits) + decodeNat (negativePayload (afterInteger bits)) ≤
      decodeNat (positivePayload (afterInteger bits)) + decodeNat (negativePayload bits)) ↔
      partsValue bits ≤ partsValue (afterInteger bits) := by
    unfold partsValue
    omega
  simp only [h]

/-- Correct for every pair accepted by the streaming integer codec, with
arbitrary noncanonical natural magnitudes, either sign on zero, and any
suffix following the two operands. The result is the exact canonical code. -/
theorem addOutput_accepted_exact (bits tail suffix : Binary) (a b : ℤ)
    (ha : integerCodec.get bits = some (a, tail))
    (hb : integerCodec.get tail = some (b, suffix)) :
    addOutput bits = integerCodec.put (a + b) := by
  have ha' := integerCodec_get_parts bits tail a ha
  have hb' := integerCodec_get_parts tail suffix b hb
  rw [addOutput_formula, ha'.1, ha'.2, hb'.1]

theorem multiplyOutput_accepted_exact (bits tail suffix : Binary) (a b : ℤ)
    (ha : integerCodec.get bits = some (a, tail))
    (hb : integerCodec.get tail = some (b, suffix)) :
    multiplyOutput bits = integerCodec.put (a * b) := by
  have ha' := integerCodec_get_parts bits tail a ha
  have hb' := integerCodec_get_parts tail suffix b hb
  rw [multiplyOutput_formula, ha'.1, ha'.2, hb'.1]

theorem compareOutput_accepted_exact (bits tail suffix : Binary) (a b : ℤ)
    (ha : integerCodec.get bits = some (a, tail))
    (hb : integerCodec.get tail = some (b, suffix)) :
    compareOutput bits = [decide (a ≤ b)] := by
  have ha' := integerCodec_get_parts bits tail a ha
  have hb' := integerCodec_get_parts tail suffix b hb
  rw [compareOutput_formula, ha'.1, ha'.2, hb'.1]

theorem addOutput_on_encoded_pair (a b : ℤ) :
    addOutput (integerCodec.put a ++ integerCodec.put b) = integerCodec.put (a + b) := by
  apply addOutput_accepted_exact _ (integerCodec.put b) [] a b
  · exact integerCodec.get_put a _
  · simpa using integerCodec.get_put b []

theorem multiplyOutput_on_encoded_pair (a b : ℤ) :
    multiplyOutput (integerCodec.put a ++ integerCodec.put b) = integerCodec.put (a * b) := by
  apply multiplyOutput_accepted_exact _ (integerCodec.put b) [] a b
  · exact integerCodec.get_put a _
  · simpa using integerCodec.get_put b []

theorem compareOutput_on_encoded_pair (a b : ℤ) :
    compareOutput (integerCodec.put a ++ integerCodec.put b) = [decide (a ≤ b)] := by
  apply compareOutput_accepted_exact _ (integerCodec.put b) [] a b
  · exact integerCodec.get_put a _
  · simpa using integerCodec.get_put b []

theorem addOutput_decode (bits tail suffix : Binary) (a b : ℤ)
    (ha : integerCodec.get bits = some (a, tail))
    (hb : integerCodec.get tail = some (b, suffix)) :
    integerCodec.decode (addOutput bits) = some (a + b) := by
  rw [addOutput_accepted_exact bits tail suffix a b ha hb]
  exact integerCodec.decode_put _

theorem multiplyOutput_decode (bits tail suffix : Binary) (a b : ℤ)
    (ha : integerCodec.get bits = some (a, tail))
    (hb : integerCodec.get tail = some (b, suffix)) :
    integerCodec.decode (multiplyOutput bits) = some (a * b) := by
  rw [multiplyOutput_accepted_exact bits tail suffix a b ha hb]
  exact integerCodec.decode_put _

end AdditiveDichotomyRebuild.BinaryIntegerArithmetic
