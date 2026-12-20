import AdditiveDichotomyRebuild.BinaryProductEndpointSelection
import AdditiveDichotomyRebuild.BinaryProductEndpointRounding
import AdditiveDichotomyRebuild.BinaryFixedPrecisionModulus

/-! The actual product endpoint. Its input is
`pack clock (pack array (pack outputBits gateBudgetClock))`.
Every selected coordinate is contracted with denominator
`2^(clock.length+2) + 48*gateBudgetClock.length` and rounded at the common
precision before the actual variable-factor product and modulus machines. -/
namespace AdditiveDichotomyRebuild.BinaryProductEndpoint

open ComputationalBitModel Computability BinaryIntegerArithmetic
open BinaryBlockDecoderMachine BinarySecondBlockDecoder
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)
open BinaryNaturalDivision (bitPolyTime_const)
open BinaryComplexFixedPrecision (Numerator pairCodec)
open BinaryUnaryFixedPrecisionUpdate (VectorData vectorCodec)
open BinaryFramedListFold (stream)
open BinaryComplexFixedPrecisionIteration (encodeFactors)
noncomputable section

def request (clock array outputBits budget : Binary) : Binary := pack clock (pack array (pack outputBits budget))
def clockInput (bits : Binary) : Binary := firstPayload bits
def arrayInput (bits : Binary) : Binary := firstPayload (secondPayload bits)
def basisInput (bits : Binary) : Binary := firstPayload (secondPayload (secondPayload bits))
def budgetInput (bits : Binary) : Binary := secondPayload (secondPayload (secondPayload bits))
def precisionClock (bits : Binary) : Binary := clockInput bits ++ [true,true]

@[simp] theorem clockInput_request (c a y k : Binary) : clockInput (request c a y k) = c := by simp [clockInput,request]
@[simp] theorem arrayInput_request (c a y k : Binary) : arrayInput (request c a y k) = a := by simp [arrayInput,request]
@[simp] theorem basisInput_request (c a y k : Binary) : basisInput (request c a y k) = y := by simp [basisInput,request]
@[simp] theorem budgetInput_request (c a y k : Binary) : budgetInput (request c a y k) = k := by simp [budgetInput,request]
@[simp] theorem precisionClock_length (bits : Binary) :
    (precisionClock bits).length = (clockInput bits).length+2 := by simp [precisionClock]

theorem bitPolyTime_clockInput : BitPolyTime clockInput := bitPolyTime_firstPayload
theorem bitPolyTime_arrayInput : BitPolyTime arrayInput := bitPolyTime_firstPayload.comp bitPolyTime_secondPayload
theorem bitPolyTime_basisInput : BitPolyTime basisInput :=
  bitPolyTime_firstPayload.comp (bitPolyTime_secondPayload.comp bitPolyTime_secondPayload)
theorem bitPolyTime_budgetInput : BitPolyTime budgetInput :=
  bitPolyTime_secondPayload.comp (bitPolyTime_secondPayload.comp bitPolyTime_secondPayload)
theorem bitPolyTime_precisionClock : BitPolyTime precisionClock :=
  (BinarySuffixMachine.bitPolyTime_append_fixed [true,true]).comp bitPolyTime_clockInput

def powerPayload (bits : Binary) : Binary :=
  BinaryNaturalPower.powerPayload (pack (encodeNat 2) (precisionClock bits))

theorem bitPolyTime_powerPayload : BitPolyTime powerPayload := by
  unfold powerPayload
  simpa only [Function.comp_def,pack,binaryCodec] using BinaryNaturalPower.bitPolyTime_powerPayload.comp
    ((bitPolyTime_const (encodeNat 2)).pair bitPolyTime_precisionClock)

def budgetPayload (bits : Binary) : Binary :=
  BinaryNaturalMultiplication.productPayload
    (pack (encodeNat 48) (RationalToDyadic.lengthPayload (budgetInput bits)))

theorem bitPolyTime_budgetPayload : BitPolyTime budgetPayload := by
  unfold budgetPayload
  simpa only [Function.comp_def,pack,binaryCodec] using BinaryNaturalMultiplication.bitPolyTime_productPayload.comp
    ((bitPolyTime_const (encodeNat 48)).pair (RationalToDyadic.bitPolyTime_lengthPayload.comp bitPolyTime_budgetInput))

def denominatorPayload (bits : Binary) : Binary :=
  BinaryNaturalAddition.sumPayload (pack (powerPayload bits) (budgetPayload bits))

theorem bitPolyTime_denominatorPayload : BitPolyTime denominatorPayload := by
  unfold denominatorPayload
  simpa only [Function.comp_def,pack,binaryCodec] using BinaryNaturalAddition.bitPolyTime_sumPayload.comp
    (bitPolyTime_powerPayload.pair bitPolyTime_budgetPayload)

def roundingContext (bits : Binary) : Binary := pack (precisionClock bits) (denominatorPayload bits)

theorem bitPolyTime_roundingContext : BitPolyTime roundingContext := by
  unfold roundingContext
  simpa only [pack,binaryCodec] using bitPolyTime_precisionClock.pair bitPolyTime_denominatorPayload

def selectedOutput (bits : Binary) : Binary := selectFactors (pack (arrayInput bits) (basisInput bits))

theorem bitPolyTime_selectedOutput : BitPolyTime selectedOutput := by
  unfold selectedOutput
  simpa only [Function.comp_def,pack,binaryCodec] using bitPolyTime_selectFactors.comp
    (bitPolyTime_arrayInput.pair bitPolyTime_basisInput)

def factorsOutput (bits : Binary) : Binary :=
  flattenStream (ContextMap.output roundPairOutput (pack (roundingContext bits) (selectedOutput bits)))

theorem bitPolyTime_factorsOutput : BitPolyTime factorsOutput := by
  unfold factorsOutput
  simpa only [Function.comp_def,pack,binaryCodec] using bitPolyTime_flattenStream.comp
    ((ContextMap.bitPolyTime_output bitPolyTime_roundPairOutput).comp
      (bitPolyTime_roundingContext.pair bitPolyTime_selectedOutput))

def initialPair (precision : ℕ) : Numerator := ((2^precision : ℕ),0)

def initialPairOutput (bits : Binary) : Binary :=
  block [false] ++ (block (powerPayload bits) ++ integerCodec.put 0)

theorem bitPolyTime_initialPairOutput : BitPolyTime initialPairOutput := by
  unfold initialPairOutput
  simpa only [Function.comp_def] using (bitPolyTime_const (block [false])).append
    ((BinaryCodecMachine.bitPolyTime_block.comp bitPolyTime_powerPayload).append (bitPolyTime_const (integerCodec.put 0)))

def productRequest (bits : Binary) : Binary :=
  pack (BinaryDyadicFixedPrecision.frameState (factorsOutput bits) (initialPairOutput bits) (precisionClock bits))
    (basisInput bits)

theorem bitPolyTime_productRequest : BitPolyTime productRequest := by
  unfold productRequest BinaryDyadicFixedPrecision.frameState
  simpa only [pack,binaryCodec] using
    (bitPolyTime_factorsOutput.pair (bitPolyTime_initialPairOutput.pair bitPolyTime_precisionClock)).pair bitPolyTime_basisInput

def productOutput (bits : Binary) : Binary :=
  BinaryComplexFixedPrecisionIteration.streamProductOutput (productRequest bits)

theorem bitPolyTime_productOutput : BitPolyTime productOutput := by
  unfold productOutput
  simpa only [Function.comp_def] using BinaryComplexFixedPrecisionIteration.bitPolyTime_streamProductOutput.comp
    bitPolyTime_productRequest

def output (bits : Binary) : Binary :=
  BinaryFixedPrecisionModulus.outputNorm (productOutput bits ++ block (precisionClock bits))

/-- Runtime is unconditional on raw arrays, clock words, output lengths,
unit-disk bounds, and any simulation-error premise. -/
theorem bitPolyTime_output : BitPolyTime output := by
  unfold output
  simpa only [Function.comp_def] using BinaryFixedPrecisionModulus.bitPolyTime_outputNorm.comp
    (bitPolyTime_productOutput.append (BinaryCodecMachine.bitPolyTime_block.comp bitPolyTime_precisionClock))

theorem powerPayload_formula (bits : Binary) :
    powerPayload bits = encodeNat (2^(precisionClock bits).length) := by
  simp only [powerPayload,BinaryNaturalPower.powerPayload_formula,firstPayload_pack,secondPayload_pack,decode_encodeNat]

theorem budgetPayload_formula (bits : Binary) :
    budgetPayload bits = encodeNat (48*(budgetInput bits).length) := by
  simp only [budgetPayload,BinaryNaturalPower.productPayload_pack,
    RationalToDyadic.lengthPayload_formula,decode_encodeNat]

theorem denominatorPayload_formula (bits : Binary) :
    denominatorPayload bits = encodeNat (2^(precisionClock bits).length+48*(budgetInput bits).length) := by
  simp only [denominatorPayload,BinaryNaturalDivision.sumPayload_pack,powerPayload_formula,
    budgetPayload_formula,decode_encodeNat]

theorem initialPairOutput_formula (bits : Binary) :
    initialPairOutput bits = pairCodec.put (initialPair (precisionClock bits).length) := by
  have hs : decide (((2^(precisionClock bits).length : ℕ) : ℤ) < 0) = false := by
    simp only [decide_eq_false_iff_not]
    exact not_lt_of_ge (Int.natCast_nonneg _)
  simp only [initialPairOutput,powerPayload_formula,pairCodec,Codec.pair,initialPair,integerCodec_put]
  simp only [hs,Int.natAbs_natCast,BinaryNaturalPower.pack,List.append_assoc]

theorem selectedOutput_encoded (clock budget ys : Binary) (states : List VectorData) :
    selectedOutput (request clock (stream (states.map vectorCodec.put)) ys budget) =
      stream ((selectedFactors states ys).map pairCodec.put) := by
  simp only [selectedOutput,arrayInput_request,basisInput_request,selectFactors_encoded]

theorem factorsOutput_encoded (clock budget ys : Binary) (states : List VectorData) :
    factorsOutput (request clock (stream (states.map vectorCodec.put)) ys budget) =
      encodeFactors ((selectedFactors states ys).map
        (fun a => shrinkFactor a (clock.length+2) budget.length)) := by
  let input := request clock (stream (states.map vectorCodec.put)) ys budget
  have hc : precisionClock input = clock ++ [true,true] := by simp [precisionClock,input]
  have hlen : (clock ++ [true,true]).length = clock.length+2 := by simp
  have hd : 0 < 2^(clock.length+2)+48*budget.length := by positivity
  rw [factorsOutput,selectedOutput_encoded,roundingContext,denominatorPayload_formula]
  rw [show precisionClock (request clock (stream (states.map vectorCodec.put)) ys budget) = clock ++ [true,true] from hc,
    budgetInput_request,ContextMap.output_pack]
  rw [flattenStream_encoded,List.map_map]
  have hm : ∀ a : Numerator,
      roundPairOutput (pack (pack (clock ++ [true,true]) (encodeNat (2^(clock ++ [true,true]).length+48*budget.length)))
        (pairCodec.put a)) = pairCodec.put (shrinkFactor a (clock.length+2) budget.length) := by
    intro a
    rw [roundPairOutput_encoded a _ _ (by simpa only [hlen] using hd),hlen]
    rfl
  simp only [Function.comp_def,hm,encodeFactors,List.flatMap,List.map_map]

end
end AdditiveDichotomyRebuild.BinaryProductEndpoint
