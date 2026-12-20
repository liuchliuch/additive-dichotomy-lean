import AdditiveDichotomyRebuild.BinaryAlgebraicComplexFixedPrecisionShrink
import AdditiveDichotomyRebuild.BinaryProductEndpointContextMap

/-! Actual rounding of a variable integer pair using a variable positive
denominator and unary precision. The denominator and precision are read
from the retained context; both rational divisions are finite machines. -/
namespace AdditiveDichotomyRebuild.BinaryProductEndpoint

open ComputationalBitModel Computability BinaryIntegerArithmetic
open BinaryBlockDecoderMachine BinarySecondBlockDecoder
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)
open BinaryNaturalDivision (bitPolyTime_const)
open BinaryComplexFixedPrecision (Numerator pairCodec)
open BinaryAlgebraicComplexFixedPrecision (roundRational normalizedNumerator_dyadic_accepted)
noncomputable section

def roundPair (a : Numerator) (denominator precision : ℕ) : Numerator :=
  (roundRational a.1 denominator precision,roundRational a.2 denominator precision)

def shrinkFactor (a : Numerator) (precision budget : ℕ) : Numerator :=
  roundPair a (2^precision+48*budget) precision

def roundingClock (bits : Binary) : Binary := firstPayload (firstPayload bits)
def roundingDenominator (bits : Binary) : Binary := secondPayload (firstPayload bits)
def roundingReal (bits : Binary) : Binary := RationalToDyadic.normalizedNumerator (secondPayload bits)
def roundingImag (bits : Binary) : Binary :=
  RationalToDyadic.normalizedNumerator (afterInteger (secondPayload bits))

theorem bitPolyTime_roundingClock : BitPolyTime roundingClock := bitPolyTime_firstPayload.comp bitPolyTime_firstPayload
theorem bitPolyTime_roundingDenominator : BitPolyTime roundingDenominator :=
  bitPolyTime_secondPayload.comp bitPolyTime_firstPayload
theorem bitPolyTime_roundingReal : BitPolyTime roundingReal :=
  RationalToDyadic.bitPolyTime_normalizedNumerator.comp bitPolyTime_secondPayload
theorem bitPolyTime_roundingImag : BitPolyTime roundingImag :=
  RationalToDyadic.bitPolyTime_normalizedNumerator.comp (bitPolyTime_afterInteger.comp bitPolyTime_secondPayload)

def roundCoordinate (f : Binary → Binary) (bits : Binary) : Binary :=
  RationalToDyadic.normalizedNumerator (RationalToDyadic.output
    (f bits ++ (block (roundingDenominator bits) ++ block (roundingClock bits))))

theorem bitPolyTime_roundCoordinate {f : Binary → Binary} (hf : BitPolyTime f) :
    BitPolyTime (roundCoordinate f) := by
  unfold roundCoordinate
  simpa only [Function.comp_def] using RationalToDyadic.bitPolyTime_normalizedNumerator.comp
    (RationalToDyadic.bitPolyTime_output.comp
      (hf.append ((BinaryCodecMachine.bitPolyTime_block.comp bitPolyTime_roundingDenominator).append
        (BinaryCodecMachine.bitPolyTime_block.comp bitPolyTime_roundingClock))))

def roundPairOutput (bits : Binary) : Binary :=
  roundCoordinate roundingReal bits ++ roundCoordinate roundingImag bits

theorem bitPolyTime_roundPairOutput : BitPolyTime roundPairOutput :=
  (bitPolyTime_roundCoordinate bitPolyTime_roundingReal).append
    (bitPolyTime_roundCoordinate bitPolyTime_roundingImag)

theorem roundCoordinate_exact (f : Binary → Binary) (bits clock : Binary) (a : ℤ) (den : ℕ)
    (hf : f bits = integerCodec.put a) (hc : roundingClock bits = clock)
    (hd : roundingDenominator bits = encodeNat den) (hpos : 0 < den) :
    roundCoordinate f bits = integerCodec.put (roundRational a den clock.length) := by
  rw [roundCoordinate,hf,hc,hd]
  change RationalToDyadic.normalizedNumerator (RationalToDyadic.output
    (integerCodec.put a ++ (natCodec.put den ++ block clock))) = _
  have h := RationalToDyadic.output_accepted_exact
    (integerCodec.put a ++ (natCodec.put den ++ block clock))
    (natCodec.put den ++ block clock) (block clock) [] a den clock
    (integerCodec.get_put a _) (natCodec.get_put den _)
    (by simpa using readBlock_block_append clock []) hpos
  rw [h]
  exact normalizedNumerator_dyadic_accepted _ [] _
    (by simpa using (dyadicCodec.get_put (RationalToDyadic.approximation a den clock.length) []))

theorem roundPairOutput_encoded (a : Numerator) (clock : Binary) (den : ℕ) (hd : 0 < den) :
    roundPairOutput (pack (pack clock (encodeNat den)) (pairCodec.put a)) =
      pairCodec.put (roundPair a den clock.length) := by
  let bits := pack (pack clock (encodeNat den)) (pairCodec.put a)
  have hc : roundingClock bits = clock := by simp [bits,roundingClock]
  have hden : roundingDenominator bits = encodeNat den := by simp [bits,roundingDenominator]
  have ha := integerCodec_get_parts _ _ a.1 (integerCodec.get_put a.1 (integerCodec.put a.2))
  have hb : partsValue (integerCodec.put a.2) = a.2 :=
    (integerCodec_get_parts _ [] a.2 (by simpa using integerCodec.get_put a.2 [])).1
  have hr : roundingReal bits = integerCodec.put a.1 := by
    simp only [roundingReal,bits,secondPayload_pack,RationalToDyadic.normalizedNumerator_formula]
    exact congrArg integerCodec.put ha.1
  have hi : roundingImag bits = integerCodec.put a.2 := by
    simp only [roundingImag,bits,secondPayload_pack,RationalToDyadic.normalizedNumerator_formula]
    change integerCodec.put (partsValue (afterInteger (integerCodec.put a.1 ++ integerCodec.put a.2))) = _
    rw [ha.2,hb]
  change roundPairOutput bits = _
  rw [roundPairOutput,roundCoordinate_exact _ bits clock a.1 den hr hc hden hd,
    roundCoordinate_exact _ bits clock a.2 den hi hc hden hd]
  rfl

/-- Remove outer item framing with an actual physically charged fold. -/
def flattenStep (bits : Binary) : Binary := firstPayload bits ++ secondPayload bits

theorem bitPolyTime_flattenStep : BitPolyTime flattenStep :=
  bitPolyTime_firstPayload.append bitPolyTime_secondPayload

theorem flattenStep_growth : BinaryFramedListFold.LinearAccumulatorGrowth flattenStep 1 := by
  intro acc item
  simp only [flattenStep,firstPayload_pack,secondPayload_pack,List.length_append]
  omega

def flattenStream (bits : Binary) : Binary := BinaryFramedListFold.foldStream flattenStep (pack [] bits)

theorem bitPolyTime_flattenStream : BitPolyTime flattenStream := by
  have hf := BinaryFramedListFold.bitPolyTime_foldStream_linear bitPolyTime_flattenStep flattenStep_growth (by decide)
  unfold flattenStream
  simpa only [Function.comp_def,pack,binaryCodec,id_eq] using
    hf.comp ((bitPolyTime_const []).pair bitPolyTime_id)

theorem flatten_fold (items : List Binary) (acc : Binary) :
    items.foldl (fun a item => flattenStep (pack a item)) acc = acc ++ items.flatten := by
  induction items generalizing acc with
  | nil => simp
  | cons item items ih =>
    rw [List.foldl_cons,ih]
    simp only [flattenStep,firstPayload_pack,secondPayload_pack,
      List.flatten_cons,List.append_assoc]

theorem flattenStream_encoded (items : List Binary) :
    flattenStream (BinaryFramedListFold.stream items) = items.flatten := by
  simp only [flattenStream,BinaryFramedListFold.foldStream_pack,flatten_fold,List.nil_append]

end
end AdditiveDichotomyRebuild.BinaryProductEndpoint
