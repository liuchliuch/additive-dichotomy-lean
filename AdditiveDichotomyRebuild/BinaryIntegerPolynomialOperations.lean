import AdditiveDichotomyRebuild.BinaryIntegerArithmetic

/-! Pointwise integer operations compiled from the finite positive/negative
part machines. The semantic formulas hold for every pair of output words,
including words that do not themselves parse as integer codes. -/
namespace AdditiveDichotomyRebuild.BinaryIntegerPolynomial

open ComputationalBitModel Computability BinaryIntegerArithmetic
open BinaryNaturalPower (pack productPayload_pack)
open BinaryNaturalDivision (sumPayload_pack)
open BinaryNaturalAddition BinaryNaturalMultiplication

def addFunctions (f g : Binary → Binary) (bits : Binary) : Binary :=
  normalizePair (pack
    (sumPayload (pack (positivePayload (f bits)) (positivePayload (g bits))))
    (sumPayload (pack (negativePayload (f bits)) (negativePayload (g bits)))))

def multiplyFunctions (f g : Binary → Binary) (bits : Binary) : Binary :=
  normalizePair (pack
    (sumPayload (pack
      (productPayload (pack (positivePayload (f bits)) (positivePayload (g bits))))
      (productPayload (pack (negativePayload (f bits)) (negativePayload (g bits))))))
    (sumPayload (pack
      (productPayload (pack (positivePayload (f bits)) (negativePayload (g bits))))
      (productPayload (pack (negativePayload (f bits)) (positivePayload (g bits)))))))

theorem bitPolyTime_addFunctions {f g : Binary → Binary} (hf : BitPolyTime f) (hg : BitPolyTime g) :
    BitPolyTime (addFunctions f g) := by
  have hp := bitPolyTime_sumPayload.comp
    ((bitPolyTime_positivePayload.comp hf).pair (bitPolyTime_positivePayload.comp hg))
  have hn := bitPolyTime_sumPayload.comp
    ((bitPolyTime_negativePayload.comp hf).pair (bitPolyTime_negativePayload.comp hg))
  have h := bitPolyTime_normalizePair.comp (hp.pair hn)
  unfold addFunctions
  simpa only [Function.comp_def, pack, binaryCodec] using h

theorem bitPolyTime_multiplyFunctions {f g : Binary → Binary} (hf : BitPolyTime f) (hg : BitPolyTime g) :
    BitPolyTime (multiplyFunctions f g) := by
  have pp := bitPolyTime_productPayload.comp
    ((bitPolyTime_positivePayload.comp hf).pair (bitPolyTime_positivePayload.comp hg))
  have nn := bitPolyTime_productPayload.comp
    ((bitPolyTime_negativePayload.comp hf).pair (bitPolyTime_negativePayload.comp hg))
  have pn := bitPolyTime_productPayload.comp
    ((bitPolyTime_positivePayload.comp hf).pair (bitPolyTime_negativePayload.comp hg))
  have np := bitPolyTime_productPayload.comp
    ((bitPolyTime_negativePayload.comp hf).pair (bitPolyTime_positivePayload.comp hg))
  have h := bitPolyTime_normalizePair.comp
    ((bitPolyTime_sumPayload.comp (pp.pair nn)).pair (bitPolyTime_sumPayload.comp (pn.pair np)))
  unfold multiplyFunctions
  simpa only [Function.comp_def, pack, binaryCodec] using h

theorem addFunctions_formula (f g : Binary → Binary) (bits : Binary) :
    addFunctions f g bits = integerCodec.put (partsValue (f bits) + partsValue (g bits)) := by
  rw [addFunctions, normalizePair_pack]
  simp only [sumPayload_pack, decode_encodeNat, partsValue, Nat.cast_add]
  congr 1
  ring

theorem multiplyFunctions_formula (f g : Binary → Binary) (bits : Binary) :
    multiplyFunctions f g bits = integerCodec.put (partsValue (f bits) * partsValue (g bits)) := by
  rw [multiplyFunctions, normalizePair_pack]
  simp only [sumPayload_pack, productPayload_pack, decode_encodeNat, partsValue, Nat.cast_add, Nat.cast_mul]
  congr 1
  ring

end AdditiveDichotomyRebuild.BinaryIntegerPolynomial
