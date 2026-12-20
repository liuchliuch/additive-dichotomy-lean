import AdditiveDichotomyRebuild.BinaryComplexFixedPrecisionCore

/-! Actual common-precision complex multiplication. Two consecutive signed
numerator pairs are followed by one escaped unary precision word. Exact
integer polynomial arithmetic precedes the two real truncation machines. -/
namespace AdditiveDichotomyRebuild.BinaryComplexFixedPrecision

open ComputationalBitModel BinaryIntegerArithmetic BinaryIntegerPolynomial
open BinaryBlockDecoderMachine BinarySecondBlockDecoder
open BinaryComplexRationalArithmetic (negateFunction bitPolyTime_negateFunction negateFunction_formula)
noncomputable section
set_option backward.isDefEq.respectTransparency false

def afterPair (bits : Binary) : Binary := afterInteger (afterInteger bits)

def rawNumerator (bits : Binary) : Numerator :=
  (partsValue bits, partsValue (afterInteger bits))

def precisionClock (bits : Binary) : Binary := firstPayload (afterPair (afterPair bits))

def realNumeratorOutput : Binary → Binary :=
  addFunctions (multiplyFunctions id afterPair)
    (negateFunction (multiplyFunctions afterInteger (afterInteger ∘ afterPair)))

def imagNumeratorOutput : Binary → Binary :=
  addFunctions (multiplyFunctions id (afterInteger ∘ afterPair))
    (multiplyFunctions afterInteger afterPair)

def truncateFunction (f : Binary → Binary) (bits : Binary) : Binary :=
  BinaryDyadicFixedPrecision.truncateOutput (f bits ++ block (precisionClock bits))

def multiplyOutput (bits : Binary) : Binary :=
  truncateFunction realNumeratorOutput bits ++ truncateFunction imagNumeratorOutput bits

theorem bitPolyTime_afterPair : BitPolyTime afterPair :=
  bitPolyTime_afterInteger.comp bitPolyTime_afterInteger

theorem bitPolyTime_precisionClock : BitPolyTime precisionClock :=
  bitPolyTime_firstPayload.comp (bitPolyTime_afterPair.comp bitPolyTime_afterPair)

theorem bitPolyTime_realNumeratorOutput : BitPolyTime realNumeratorOutput :=
  bitPolyTime_addFunctions
    (bitPolyTime_multiplyFunctions bitPolyTime_id bitPolyTime_afterPair)
    (bitPolyTime_negateFunction (bitPolyTime_multiplyFunctions bitPolyTime_afterInteger
      (bitPolyTime_afterInteger.comp bitPolyTime_afterPair)))

theorem bitPolyTime_imagNumeratorOutput : BitPolyTime imagNumeratorOutput :=
  bitPolyTime_addFunctions
    (bitPolyTime_multiplyFunctions bitPolyTime_id (bitPolyTime_afterInteger.comp bitPolyTime_afterPair))
    (bitPolyTime_multiplyFunctions bitPolyTime_afterInteger bitPolyTime_afterPair)

theorem bitPolyTime_truncateFunction {f : Binary → Binary} (hf : BitPolyTime f) :
    BitPolyTime (truncateFunction f) :=
  BinaryDyadicFixedPrecision.bitPolyTime_truncateOutput.comp
    (hf.append (BinaryCodecMachine.bitPolyTime_block.comp bitPolyTime_precisionClock))

theorem bitPolyTime_multiplyOutput : BitPolyTime multiplyOutput :=
  (bitPolyTime_truncateFunction bitPolyTime_realNumeratorOutput).append
    (bitPolyTime_truncateFunction bitPolyTime_imagNumeratorOutput)

theorem realNumeratorOutput_formula (bits : Binary) :
    realNumeratorOutput bits = integerCodec.put
      (realProduct (rawNumerator bits) (rawNumerator (afterPair bits))) := by
  simp only [realNumeratorOutput, addFunctions_formula, multiplyFunctions_formula,
    negateFunction_formula, partsValue_integerCodec_put, rawNumerator, realProduct,
    Function.comp_apply, id_eq, sub_eq_add_neg]

theorem imagNumeratorOutput_formula (bits : Binary) :
    imagNumeratorOutput bits = integerCodec.put
      (imagProduct (rawNumerator bits) (rawNumerator (afterPair bits))) := by
  simp only [imagNumeratorOutput, addFunctions_formula, multiplyFunctions_formula,
    partsValue_integerCodec_put, rawNumerator, imagProduct, Function.comp_apply, id_eq]

theorem multiplyOutput_formula (bits : Binary) :
    multiplyOutput bits = pairCodec.put
      (multiply (rawNumerator bits) (rawNumerator (afterPair bits)) (precisionClock bits).length) := by
  simp only [multiplyOutput, truncateFunction, realNumeratorOutput_formula,
    imagNumeratorOutput_formula, BinaryDyadicFixedPrecision.truncateOutput_on_encoded,
    pairCodec, Codec.pair, multiply]

theorem pairCodec_get_components (bits tail : Binary) (a : Numerator)
    (ha : pairCodec.get bits = some (a,tail)) :
    rawNumerator bits = a ∧ afterPair bits = tail := by
  cases hr : integerCodec.get bits with
  | none => simp [pairCodec, Codec.pair, hr] at ha
  | some p =>
    rcases p with ⟨re,rest⟩
    cases hi : integerCodec.get rest with
    | none => simp [pairCodec, Codec.pair, hr, hi] at ha
    | some q =>
      rcases q with ⟨im,final⟩
      have he : ((re,im),final) = (a,tail) := by
        simpa [pairCodec, Codec.pair, hr, hi] using ha
      cases he
      have hre := integerCodec_get_parts bits rest re hr
      have him := integerCodec_get_parts rest tail im hi
      simp only [rawNumerator, afterPair, hre.1, hre.2, him.1, him.2]
      exact ⟨True.intro,True.intro⟩

theorem multiplyOutput_accepted_exact (bits tail clockTail suffix clock : Binary)
    (a b : Numerator)
    (ha : pairCodec.get bits = some (a,tail))
    (hb : pairCodec.get tail = some (b,clockTail))
    (hc : readBlock clockTail = some (clock,suffix)) :
    multiplyOutput bits = pairCodec.put (multiply a b clock.length) := by
  have ha' := pairCodec_get_components bits tail a ha
  have hb' := pairCodec_get_components tail clockTail b hb
  have hclock : precisionClock bits = clock := by
    simp only [precisionClock, ha'.2, hb'.2, firstPayload, hc,
      Option.map_some, Option.getD_some]
  rw [multiplyOutput_formula, ha'.1, ha'.2, hb'.1, hclock]

theorem multiplyOutput_correct (bits tail clockTail suffix clock : Binary)
    (a b : Numerator)
    (ha : pairCodec.get bits = some (a,tail))
    (hb : pairCodec.get tail = some (b,clockTail))
    (hc : readBlock clockTail = some (clock,suffix)) :
    ∃ out : Numerator, pairCodec.decode (multiplyOutput bits) = some out ∧
      ‖value out clock.length - value a clock.length * value b clock.length‖ <
        2/(2:ℝ)^clock.length ∧
      ‖value out clock.length‖ ≤ ‖value a clock.length‖ * ‖value b clock.length‖ := by
  refine ⟨multiply a b clock.length, ?_, multiply_error a b clock.length,
    multiply_norm_le a b clock.length⟩
  rw [multiplyOutput_accepted_exact bits tail clockTail suffix clock a b ha hb hc]
  exact pairCodec.decode_put _

theorem multiplyOutput_on_encoded (a b : Numerator) (clock : Binary) :
    multiplyOutput (pairCodec.put a ++ (pairCodec.put b ++ block clock)) =
      pairCodec.put (multiply a b clock.length) :=
  multiplyOutput_accepted_exact _ (pairCodec.put b ++ block clock) (block clock) [] clock a b
    (pairCodec.get_put a _) (pairCodec.get_put b _)
    (by simpa using readBlock_block_append clock [])

end
end AdditiveDichotomyRebuild.BinaryComplexFixedPrecision
