import AdditiveDichotomyRebuild.BinaryDyadicFixedPrecisionMachine

/-! Multiplication of two signed dyadics at one shared unary precision.
The result is available either as a canonical signed numerator or as the
existing framed dyadic output. -/
namespace AdditiveDichotomyRebuild.BinaryDyadicFixedPrecision

open ComputationalBitModel Computability BinaryIntegerArithmetic
open BinaryBlockDecoderMachine BinarySecondBlockDecoder

def productClock (bits : Binary) : Binary := firstPayload (afterInteger (afterInteger bits))

def multiplyRequest (bits : Binary) : Binary := multiplyOutput bits ++ block (productClock bits)

def multiplyFixedOutput (bits : Binary) : Binary := truncateOutput (multiplyRequest bits)

def multiplyDyadicOutput (bits : Binary) : Binary :=
  multiplyFixedOutput bits ++ block (RationalToDyadic.lengthPayload (productClock bits))

theorem bitPolyTime_productClock : BitPolyTime productClock :=
  bitPolyTime_firstPayload.comp (bitPolyTime_afterInteger.comp bitPolyTime_afterInteger)

theorem bitPolyTime_multiplyRequest : BitPolyTime multiplyRequest := by
  unfold multiplyRequest
  simpa only [Function.comp_def] using bitPolyTime_multiplyOutput.append
    (BinaryCodecMachine.bitPolyTime_block.comp bitPolyTime_productClock)

theorem bitPolyTime_multiplyFixedOutput : BitPolyTime multiplyFixedOutput := by
  unfold multiplyFixedOutput
  simpa only [Function.comp_def] using bitPolyTime_truncateOutput.comp bitPolyTime_multiplyRequest

theorem bitPolyTime_multiplyDyadicOutput : BitPolyTime multiplyDyadicOutput := by
  unfold multiplyDyadicOutput
  simpa only [Function.comp_def] using bitPolyTime_multiplyFixedOutput.append
    (BinaryCodecMachine.bitPolyTime_block.comp
      (RationalToDyadic.bitPolyTime_lengthPayload.comp bitPolyTime_productClock))

theorem multiplyFixedOutput_formula (bits : Binary) :
    multiplyFixedOutput bits = integerCodec.put
      (multiplyValue (partsValue bits) (partsValue (afterInteger bits)) (productClock bits).length) := by
  rw [multiplyFixedOutput, multiplyRequest, multiplyOutput_formula, truncateOutput_on_encoded]
  rfl

theorem multiplyDyadicOutput_formula (bits : Binary) :
    multiplyDyadicOutput bits = dyadicCodec.put (dyadicOfFixed
      (multiplyValue (partsValue bits) (partsValue (afterInteger bits)) (productClock bits).length)
      (productClock bits).length) := by
  rw [multiplyDyadicOutput, multiplyFixedOutput_formula, RationalToDyadic.lengthPayload_formula]
  simp only [dyadicCodec, dyadicOfFixed, integerCodec, Codec.pair, binaryCodec, natCodec,
    List.append_assoc]

theorem productClock_accepted (bits tail clockTail suffix clock : Binary) (a b : ℤ)
    (ha : integerCodec.get bits = some (a, tail))
    (hb : integerCodec.get tail = some (b, clockTail))
    (hc : readBlock clockTail = some (clock, suffix)) : productClock bits = clock := by
  have ha' := (integerCodec_get_parts bits tail a ha).2
  have hb' := (integerCodec_get_parts tail clockTail b hb).2
  simp only [productClock, ha', hb', firstPayload, hc, Option.map_some, Option.getD_some]

theorem multiplyFixedOutput_accepted_exact (bits tail clockTail suffix clock : Binary) (a b : ℤ)
    (ha : integerCodec.get bits = some (a, tail))
    (hb : integerCodec.get tail = some (b, clockTail))
    (hc : readBlock clockTail = some (clock, suffix)) :
    multiplyFixedOutput bits = integerCodec.put (multiplyValue a b clock.length) := by
  have ha' := integerCodec_get_parts bits tail a ha
  have hb' := integerCodec_get_parts tail clockTail b hb
  rw [multiplyFixedOutput_formula, productClock_accepted bits tail clockTail suffix clock a b ha hb hc,
    ha'.1, ha'.2, hb'.1]

theorem multiplyDyadicOutput_accepted_exact (bits tail clockTail suffix clock : Binary) (a b : ℤ)
    (ha : integerCodec.get bits = some (a, tail))
    (hb : integerCodec.get tail = some (b, clockTail))
    (hc : readBlock clockTail = some (clock, suffix)) :
    multiplyDyadicOutput bits = dyadicCodec.put (dyadicOfFixed (multiplyValue a b clock.length) clock.length) := by
  have ha' := integerCodec_get_parts bits tail a ha
  have hb' := integerCodec_get_parts tail clockTail b hb
  rw [multiplyDyadicOutput_formula, productClock_accepted bits tail clockTail suffix clock a b ha hb hc,
    ha'.1, ha'.2, hb'.1]

theorem multiplyDyadicOutput_error (bits tail clockTail suffix clock : Binary) (a b : ℤ)
    (ha : integerCodec.get bits = some (a, tail))
    (hb : integerCodec.get tail = some (b, clockTail))
    (hc : readBlock clockTail = some (clock, suffix)) :
    ∃ dy : ComputationalBitModel.Dyadic, dyadicCodec.decode (multiplyDyadicOutput bits) = some dy ∧
      |dy.value - fixedValue a clock.length * fixedValue b clock.length| < 1 / (2 : ℝ) ^ clock.length := by
  refine ⟨dyadicOfFixed (multiplyValue a b clock.length) clock.length, ?_, ?_⟩
  · rw [multiplyDyadicOutput_accepted_exact bits tail clockTail suffix clock a b ha hb hc]
    exact dyadicCodec.decode_put _
  · rw [dyadicOfFixed_value]
    exact multiplyValue_error a b clock.length

end AdditiveDichotomyRebuild.BinaryDyadicFixedPrecision
