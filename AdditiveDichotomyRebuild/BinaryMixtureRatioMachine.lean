import AdditiveDichotomyRebuild.BinaryMixtureRatioData
import AdditiveDichotomyRebuild.BinaryConditionalMachineLookup

/-! The bounded mixture quotient is an actual total bit program. Fixed
signed arithmetic computes the cubic numerator and quadratic denominator;
the existing rational-rounding machine performs both divisions. -/
namespace AdditiveDichotomyRebuild.BinaryMixtureRatio
open ComputationalBitModel Computability BinaryIntegerArithmetic BinaryIntegerPolynomial
open BinaryBlockDecoderMachine BinarySecondBlockDecoder
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack productPayload_pack)
open BinaryNaturalDivision (bitPolyTime_const)
open BinaryComplexFixedPrecision (Numerator pairCodec rawNumerator value)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

abbrev RData := BinaryComplexRationalArithmetic.Data
abbrev rationalCodec := BinaryComplexRationalArithmetic.codec

def clockPayload (bits : Binary) : Binary := firstPayload bits
def aPayload (bits : Binary) : Binary := firstPayload (secondPayload bits)
def bPayload (bits : Binary) : Binary := firstPayload (secondPayload (secondPayload bits))
def phasePayload (bits : Binary) : Binary := secondPayload (secondPayload (secondPayload bits))

def request (clock : Binary) (a b ω : Numerator) : Binary :=
  pack clock (pack (pairCodec.put a) (pack (pairCodec.put b) (pairCodec.put ω)))

def bareOutput (bits : Binary) : Binary :=
  RationalToDyadic.normalizedNumerator bits ++
    (RationalToDyadic.normalizedNumerator (afterInteger bits) ++ natCodec.put 1)

theorem bitPolyTime_bareOutput : BitPolyTime bareOutput :=
  RationalToDyadic.bitPolyTime_normalizedNumerator.append
    ((RationalToDyadic.bitPolyTime_normalizedNumerator.comp bitPolyTime_afterInteger).append
      (bitPolyTime_const (natCodec.put 1)))

theorem bareOutput_formula (bits : Binary) :
    bareOutput bits = rationalCodec.put (bareData (rawNumerator bits)) := by
  simp only [bareOutput,RationalToDyadic.normalizedNumerator_formula,
    BinaryComplexRationalArithmetic.codec_put,bareData,rawNumerator]

/-- These combinators call the existing exact rational machines, preserving
all physical concatenation and normalization costs. -/
def productFields (f g : Binary → Binary) (bits : Binary) : Binary :=
  BinaryComplexRationalArithmetic.multiplyOutput (f bits ++ g bits)
def conjugateField (f : Binary → Binary) (bits : Binary) : Binary :=
  BinaryComplexRationalArithmetic.conjugateOutput (f bits)

theorem bitPolyTime_productFields {f g : Binary → Binary} (hf : BitPolyTime f) (hg : BitPolyTime g) :
    BitPolyTime (productFields f g) := by
  unfold productFields
  simpa only [Function.comp_def] using BinaryComplexRationalArithmetic.bitPolyTime_multiplyOutput.comp (hf.append hg)

theorem bitPolyTime_conjugateField {f : Binary → Binary} (hf : BitPolyTime f) :
    BitPolyTime (conjugateField f) := by
  unfold conjugateField
  simpa only [Function.comp_def] using BinaryComplexRationalArithmetic.bitPolyTime_conjugateOutput.comp hf

theorem productFields_exact (f g : Binary → Binary) (bits : Binary) (a b : RData)
    (hf : f bits = rationalCodec.put a) (hg : g bits = rationalCodec.put b) :
    productFields f g bits = rationalCodec.put (BinaryComplexRationalArithmetic.multiplyData a b) := by
  rw [productFields,hf,hg]
  exact BinaryComplexRationalArithmetic.multiplyOutput_of_get
    (rationalCodec.get_put a (rationalCodec.put b)) (by simpa using rationalCodec.get_put b [])

theorem conjugateField_exact (f : Binary → Binary) (bits : Binary) (a : RData)
    (hf : f bits = rationalCodec.put a) :
    conjugateField f bits = rationalCodec.put (BinaryComplexRationalArithmetic.conjugateData a) := by
  rw [conjugateField,hf]
  exact BinaryComplexRationalArithmetic.conjugateOutput_of_get (by simpa using rationalCodec.get_put a [])

def aDataOutput : Binary → Binary := bareOutput ∘ aPayload
def bDataOutput : Binary → Binary := bareOutput ∘ bPayload
def phaseDataOutput : Binary → Binary := bareOutput ∘ phasePayload

def numeratorDataOutput : Binary → Binary :=
  productFields (fun _ => rationalCodec.put (2,0,1))
    (productFields (conjugateField bDataOutput) (productFields phaseDataOutput aDataOutput))

def pairOutput (bits : Binary) : Binary :=
  RationalToDyadic.normalizedNumerator bits ++ RationalToDyadic.normalizedNumerator (afterInteger bits)

theorem bitPolyTime_pairOutput : BitPolyTime pairOutput :=
  RationalToDyadic.bitPolyTime_normalizedNumerator.append
    (RationalToDyadic.bitPolyTime_normalizedNumerator.comp bitPolyTime_afterInteger)

theorem pairOutput_formula (bits : Binary) : pairOutput bits = pairCodec.put (rawNumerator bits) := by
  simp only [pairOutput,RationalToDyadic.normalizedNumerator_formula,rawNumerator,pairCodec,Codec.pair]

def numeratorOutput (bits : Binary) : Binary := pairOutput (numeratorDataOutput bits)

def squaresOutput : Binary → Binary :=
  addFunctions (BinaryComplexRationalArithmetic.normSqReal ∘ aPayload)
    (BinaryComplexRationalArithmetic.normSqReal ∘ bPayload)

def denominatorOutput (bits : Binary) : Binary :=
  BinaryNaturalMultiplication.productPayload
    (pack (BinaryNaturalPower.powerPayload (pack (encodeNat 2) (clockPayload bits)))
      (RationalToDyadic.magnitudePayload (squaresOutput bits)))

def nonzeroOutput (bits : Binary) : Binary :=
  BinaryProductEndpoint.roundPairOutput
    (pack (pack (clockPayload bits) (denominatorOutput bits)) (numeratorOutput bits))

/-- Zero denominator is a literal equality test and finite branch. -/
def output (bits : Binary) : Binary :=
  if decodeNat (denominatorOutput bits) = 0 then pairCodec.put (0,0)
  else nonzeroOutput bits

theorem bitPolyTime_clockPayload : BitPolyTime clockPayload := bitPolyTime_firstPayload
theorem bitPolyTime_aPayload : BitPolyTime aPayload := bitPolyTime_firstPayload.comp bitPolyTime_secondPayload
theorem bitPolyTime_bPayload : BitPolyTime bPayload :=
  bitPolyTime_firstPayload.comp (bitPolyTime_secondPayload.comp bitPolyTime_secondPayload)
theorem bitPolyTime_phasePayload : BitPolyTime phasePayload :=
  bitPolyTime_secondPayload.comp (bitPolyTime_secondPayload.comp bitPolyTime_secondPayload)

theorem bitPolyTime_aDataOutput : BitPolyTime aDataOutput := bitPolyTime_bareOutput.comp bitPolyTime_aPayload
theorem bitPolyTime_bDataOutput : BitPolyTime bDataOutput := bitPolyTime_bareOutput.comp bitPolyTime_bPayload
theorem bitPolyTime_phaseDataOutput : BitPolyTime phaseDataOutput := bitPolyTime_bareOutput.comp bitPolyTime_phasePayload

theorem bitPolyTime_numeratorDataOutput : BitPolyTime numeratorDataOutput :=
  bitPolyTime_productFields (bitPolyTime_const _)
    (bitPolyTime_productFields (bitPolyTime_conjugateField bitPolyTime_bDataOutput)
      (bitPolyTime_productFields bitPolyTime_phaseDataOutput bitPolyTime_aDataOutput))

theorem bitPolyTime_numeratorOutput : BitPolyTime numeratorOutput := by
  unfold numeratorOutput
  simpa only [Function.comp_def] using bitPolyTime_pairOutput.comp bitPolyTime_numeratorDataOutput

theorem bitPolyTime_squaresOutput : BitPolyTime squaresOutput :=
  bitPolyTime_addFunctions
    (BinaryComplexRationalArithmetic.bitPolyTime_normSqReal.comp bitPolyTime_aPayload)
    (BinaryComplexRationalArithmetic.bitPolyTime_normSqReal.comp bitPolyTime_bPayload)

theorem bitPolyTime_denominatorOutput : BitPolyTime denominatorOutput := by
  unfold denominatorOutput
  simpa only [Function.comp_def,pack,binaryCodec] using BinaryNaturalMultiplication.bitPolyTime_productPayload.comp
    ((BinaryNaturalPower.bitPolyTime_powerPayload.comp
      ((bitPolyTime_const (encodeNat 2)).pair bitPolyTime_clockPayload)).pair
      (RationalToDyadic.bitPolyTime_magnitudePayload.comp bitPolyTime_squaresOutput))

theorem bitPolyTime_nonzeroOutput : BitPolyTime nonzeroOutput := by
  unfold nonzeroOutput
  simpa only [Function.comp_def,pack,binaryCodec] using BinaryProductEndpoint.bitPolyTime_roundPairOutput.comp
    ((bitPolyTime_clockPayload.pair bitPolyTime_denominatorOutput).pair bitPolyTime_numeratorOutput)

/-- Every raw request runs on the actual finite bit machine within one
polynomial, independently of denominator size, signs or well-formedness. -/
theorem bitPolyTime_output : BitPolyTime output := by
  have he := (BinaryConditionalMachine.bitPolyTime_natPayloadEq_fixed 0).comp bitPolyTime_denominatorOutput
  unfold output
  simpa only [Function.comp_def] using he.ite (bitPolyTime_const (pairCodec.put (0,0))) bitPolyTime_nonzeroOutput

@[simp] theorem request_clock (clock : Binary) (a b ω : Numerator) :
    clockPayload (request clock a b ω) = clock := by simp [request,clockPayload]
@[simp] theorem request_a (clock : Binary) (a b ω : Numerator) :
    aPayload (request clock a b ω) = pairCodec.put a := by simp [request,aPayload]
@[simp] theorem request_b (clock : Binary) (a b ω : Numerator) :
    bPayload (request clock a b ω) = pairCodec.put b := by simp [request,bPayload]
@[simp] theorem request_phase (clock : Binary) (a b ω : Numerator) :
    phasePayload (request clock a b ω) = pairCodec.put ω := by simp [request,phasePayload]

@[simp] theorem rawNumerator_put (a : Numerator) : rawNumerator (pairCodec.put a) = a :=
  (BinaryComplexFixedPrecision.pairCodec_get_components (pairCodec.put a) [] a
    (by simpa using pairCodec.get_put a [])).1

@[simp] theorem rawNumerator_rationalCodec_put (a : RData) : rawNumerator (rationalCodec.put a) = (a.1,a.2.1) := by
  have h := BinaryComplexRationalArithmetic.rawData_codec_put a
  exact congrArg (fun q : RData => (q.1,q.2.1)) h

theorem numeratorDataOutput_request (clock : Binary) (a b ω : Numerator) :
    numeratorDataOutput (request clock a b ω) = rationalCodec.put (numeratorData a b ω) := by
  have ha : aDataOutput (request clock a b ω) = rationalCodec.put (bareData a) := by
    simp [aDataOutput,bareOutput_formula]
  have hb : bDataOutput (request clock a b ω) = rationalCodec.put (bareData b) := by
    simp [bDataOutput,bareOutput_formula]
  have hw : phaseDataOutput (request clock a b ω) = rationalCodec.put (bareData ω) := by
    simp [phaseDataOutput,bareOutput_formula]
  exact productFields_exact _ _ _ _ _ rfl
    (productFields_exact _ _ _ _ _ (conjugateField_exact _ _ _ hb) (productFields_exact _ _ _ _ _ hw ha))

theorem numeratorOutput_request (clock : Binary) (a b ω : Numerator) :
    numeratorOutput (request clock a b ω) = pairCodec.put (numeratorPair a b ω) := by
  rw [numeratorOutput,numeratorDataOutput_request,pairOutput_formula,rawNumerator_rationalCodec_put]
  rfl

theorem squaresOutput_request (clock : Binary) (a b ω : Numerator) :
    squaresOutput (request clock a b ω) = integerCodec.put (sumSquares a b) := by
  simp only [squaresOutput,addFunctions_formula,Function.comp_apply,request_a,request_b]
  simp only [BinaryComplexRationalArithmetic.normSqReal,addFunctions_formula,multiplyFunctions_formula,
    id_eq,partsValue_integerCodec_put]
  have ha := integerCodec_get_parts (pairCodec.put a) (integerCodec.put a.2) a.1
    (integerCodec.get_put a.1 (integerCodec.put a.2))
  have hb := integerCodec_get_parts (pairCodec.put b) (integerCodec.put b.2) b.1
    (integerCodec.get_put b.1 (integerCodec.put b.2))
  rw [ha.1,ha.2,hb.1,hb.2,partsValue_integerCodec_put,partsValue_integerCodec_put]
  rfl

theorem denominatorOutput_request (clock : Binary) (a b ω : Numerator) :
    denominatorOutput (request clock a b ω) = encodeNat (denominator a b clock.length) := by
  simp only [denominatorOutput,request_clock,squaresOutput_request,RationalToDyadic.magnitudePayload_formula,
    partsValue_integerCodec_put,productPayload_pack,BinaryNaturalPower.powerPayload_formula,
    firstPayload_pack,secondPayload_pack,decode_encodeNat,denominator]

/-- Exact encoded semantics, before numerical error bounds are applied. -/
theorem output_request (clock : Binary) (a b ω : Numerator) :
    output (request clock a b ω) = pairCodec.put (approximation a b ω clock.length) := by
  rw [output,denominatorOutput_request,decode_encodeNat]
  by_cases hd : denominator a b clock.length = 0
  · simp only [hd,ite_true,approximation]
  · simp only [hd,ite_false,approximation]
    rw [nonzeroOutput,request_clock,denominatorOutput_request,numeratorOutput_request]
    exact BinaryProductEndpoint.roundPairOutput_encoded _ clock _ (Nat.pos_of_ne_zero hd)

/-- Concrete unit-disk output and approximation guarantee for this machine. -/
theorem output_correct (clock : Binary) (a b ω : Numerator)
    (hω : ‖value ω clock.length‖ ≤ 1) :
    ∃ r : Numerator, output (request clock a b ω) = pairCodec.put r ∧
      ‖value r clock.length‖ ≤ 1 ∧
      ‖value r clock.length-ratio (value a clock.length) (value b clock.length) (value ω clock.length)‖ ≤
        2/(2:ℝ)^clock.length :=
  ⟨approximation a b ω clock.length,output_request clock a b ω,approximation_safe a b ω clock.length hω⟩

end
end AdditiveDichotomyRebuild.BinaryMixtureRatio
