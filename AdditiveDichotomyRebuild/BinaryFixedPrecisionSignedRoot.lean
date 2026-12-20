import AdditiveDichotomyRebuild.BinaryDyadicSquareRoot
import AdditiveDichotomyRebuild.BinaryDyadicFixedPrecisionCore
import AdditiveDichotomyRebuild.BinaryIntegerPolynomialOperations
import AdditiveDichotomyRebuild.PerfectCommutatorCorrection

/-! Actual positive and signed square roots of a variable shared-precision
integer coefficient. Normalizing the signed integer supplies both the true
sign and magnitude, including malformed words and negative-zero encodings. -/
namespace AdditiveDichotomyRebuild.BinaryFixedPrecisionSignedRoot
open ComputationalBitModel Computability BinaryIntegerArithmetic
open BinaryBlockDecoderMachine BinarySecondBlockDecoder
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)
open BinaryNaturalDivision (bitPolyTime_const)
open BinaryDyadicFixedPrecision (fixedValue)
noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

def absoluteData (z : ℤ) (m : ℕ) : ComputationalBitModel.Dyadic := (false,z.natAbs,m)
def positiveData (z : ℤ) (m r : ℕ) : ComputationalBitModel.Dyadic :=
  BinaryDyadicSquareRoot.approximation (absoluteData z m) r
def signedData (z : ℤ) (m r : ℕ) : ComputationalBitModel.Dyadic :=
  (decide (z<0),(positiveData z m r).2)

def request (outputClock sourceClock integerWord : Binary) : Binary :=
  pack outputClock (pack sourceClock integerWord)
def outputClock : Binary → Binary := firstPayload
def sourceClock (bits : Binary) : Binary := firstPayload (secondPayload bits)
def integerWord (bits : Binary) : Binary := secondPayload (secondPayload bits)

theorem bitPolyTime_outputClock : BitPolyTime outputClock := bitPolyTime_firstPayload
theorem bitPolyTime_sourceClock : BitPolyTime sourceClock :=
  bitPolyTime_firstPayload.comp bitPolyTime_secondPayload
theorem bitPolyTime_integerWord : BitPolyTime integerWord :=
  bitPolyTime_secondPayload.comp bitPolyTime_secondPayload

def absoluteOutput (bits : Binary) : Binary :=
  block [false] ++ (block (RationalToDyadic.magnitudePayload (integerWord bits)) ++
    block (RationalToDyadic.lengthPayload (sourceClock bits)))

theorem bitPolyTime_absoluteOutput : BitPolyTime absoluteOutput := by
  have hm := BinaryCodecMachine.bitPolyTime_block.comp
    (RationalToDyadic.bitPolyTime_magnitudePayload.comp bitPolyTime_integerWord)
  have he := BinaryCodecMachine.bitPolyTime_block.comp
    (RationalToDyadic.bitPolyTime_lengthPayload.comp bitPolyTime_sourceClock)
  unfold absoluteOutput
  simpa only [Function.comp_def] using (bitPolyTime_const (block [false])).append (hm.append he)

theorem absoluteOutput_formula (bits : Binary) :
    absoluteOutput bits = dyadicCodec.put
      (absoluteData (partsValue (integerWord bits)) (sourceClock bits).length) := by
  simp only [absoluteOutput,RationalToDyadic.magnitudePayload_formula,
    RationalToDyadic.lengthPayload_formula,absoluteData,dyadicCodec,Codec.pair,binaryCodec,natCodec]

def positiveOutput (bits : Binary) : Binary :=
  BinaryDyadicSquareRoot.outputSqrt (absoluteOutput bits ++ block (outputClock bits))

theorem bitPolyTime_positiveOutput : BitPolyTime positiveOutput := by
  unfold positiveOutput
  simpa only [Function.comp_def] using BinaryDyadicSquareRoot.bitPolyTime_outputSqrt.comp
    (bitPolyTime_absoluteOutput.append (BinaryCodecMachine.bitPolyTime_block.comp bitPolyTime_outputClock))

theorem positiveOutput_formula (bits : Binary) :
    positiveOutput bits = dyadicCodec.put
      (positiveData (partsValue (integerWord bits)) (sourceClock bits).length (outputClock bits).length) := by
  rw [positiveOutput,absoluteOutput_formula]
  exact BinaryDyadicSquareRoot.outputSqrt_accepted_exact _ (block (outputClock bits)) []
    (outputClock bits) _ (dyadicCodec.get_put _ _) (by simpa using readBlock_block_append (outputClock bits) [])

/-- The signed output copies the true sign of the normalized input integer
and keeps the square-root machine's exact magnitude and binary exponent. -/
def signedOutput (bits : Binary) : Binary :=
  block (RationalToDyadic.signPayload (integerWord bits)) ++ afterFirstBlock (positiveOutput bits)

theorem bitPolyTime_signedOutput : BitPolyTime signedOutput :=
  (BinaryCodecMachine.bitPolyTime_block.comp
    (RationalToDyadic.bitPolyTime_signPayload.comp bitPolyTime_integerWord)).append
    (bitPolyTime_afterFirstBlock.comp bitPolyTime_positiveOutput)

theorem signedOutput_formula (bits : Binary) :
    signedOutput bits = dyadicCodec.put
      (signedData (partsValue (integerWord bits)) (sourceClock bits).length (outputClock bits).length) := by
  simp only [signedOutput,RationalToDyadic.signPayload_formula,positiveOutput_formula,
    dyadicCodec,Codec.pair,binaryCodec,afterFirstBlock_block_append,signedData]

def output (bits : Binary) : Binary := pack (positiveOutput bits) (signedOutput bits)

theorem bitPolyTime_output : BitPolyTime output := by
  unfold output
  simpa only [pack,binaryCodec] using bitPolyTime_positiveOutput.pair bitPolyTime_signedOutput

theorem output_formula (bits : Binary) :
    output bits = pack
      (dyadicCodec.put (positiveData (partsValue (integerWord bits))
        (sourceClock bits).length (outputClock bits).length))
      (dyadicCodec.put (signedData (partsValue (integerWord bits))
        (sourceClock bits).length (outputClock bits).length)) := by
  rw [output,positiveOutput_formula,signedOutput_formula]

theorem output_on_encoded (z : ℤ) (source out : Binary) :
    output (request out source (integerCodec.put z)) =
      pack (dyadicCodec.put (positiveData z source.length out.length))
        (dyadicCodec.put (signedData z source.length out.length)) := by
  simp only [output_formula,request,integerWord,sourceClock,outputClock,
    firstPayload_pack,secondPayload_pack,BinaryIntegerPolynomial.partsValue_integerCodec_put]

theorem output_decodes (bits : Binary) :
    dyadicCodec.decode (firstPayload (output bits)) = some
      (positiveData (partsValue (integerWord bits)) (sourceClock bits).length (outputClock bits).length) ∧
    dyadicCodec.decode (secondPayload (output bits)) = some
      (signedData (partsValue (integerWord bits)) (sourceClock bits).length (outputClock bits).length) := by
  rw [output_formula,firstPayload_pack,secondPayload_pack]
  exact ⟨dyadicCodec.decode_put _,dyadicCodec.decode_put _⟩

theorem absoluteData_value (z : ℤ) (m : ℕ) :
    (absoluteData z m).value = |fixedValue z m| := by
  have habs : |(z : ℝ)| = (z.natAbs : ℝ) := by
    simpa only [Int.cast_natCast,Int.cast_abs] using
      congrArg (fun n : ℤ => (n : ℝ)) (Int.natCast_natAbs z).symm
  simp only [absoluteData,Dyadic.value,Bool.false_eq_true,ite_false,one_mul,
    fixedValue,abs_div,abs_of_pos (by positivity : 0<(2:ℝ)^m),habs]

theorem positiveData_nonnegative (z : ℤ) (m r : ℕ) : 0 ≤ (positiveData z m r).value :=
  BinaryDyadicSquareRoot.approximation_nonnegative _ _

theorem positiveData_error (z : ℤ) (m r : ℕ) :
    |(positiveData z m r).value - Real.sqrt (abs (fixedValue z m))| ≤ (2:ℝ)^(-(r:ℤ)) := by
  have h := BinaryDyadicSquareRoot.approximation_error (absoluteData z m) r
  rw [absoluteData_value,max_eq_right (abs_nonneg _)] at h
  exact h

theorem signedData_value (z : ℤ) (m r : ℕ) :
    (signedData z m r).value = if z<0 then -(positiveData z m r).value else (positiveData z m r).value := by
  by_cases hz : z<0 <;>
    simp [signedData,positiveData,BinaryDyadicSquareRoot.approximation,Dyadic.value,hz,neg_div]

theorem signedData_error (z : ℤ) (m r : ℕ) :
    |(signedData z m r).value - PerfectCommutatorCorrection.signedRoot (fixedValue z m)| ≤
      (2:ℝ)^(-(r:ℤ)) := by
  by_cases hz : z<0
  · have hc : fixedValue z m < 0 :=
      div_neg_of_neg_of_pos (by exact_mod_cast hz) (by positivity)
    rw [signedData_value,ite_eq_left hz,PerfectCommutatorCorrection.signedRoot,ite_eq_right (not_le_of_gt hc)]
    have he : -(positiveData z m r).value - -Real.sqrt (abs (fixedValue z m)) =
        -((positiveData z m r).value - Real.sqrt (abs (fixedValue z m))) := by ring
    rw [he,abs_neg]
    exact positiveData_error z m r
  · have hc : 0 ≤ fixedValue z m :=
      div_nonneg (by exact_mod_cast (le_of_not_gt hz)) (by positivity)
    rw [signedData_value,ite_eq_right hz,PerfectCommutatorCorrection.signedRoot,ite_eq_left hc]
    exact positiveData_error z m r

theorem output_correct (bits : Binary) :
    ∃ qplus qminus : ComputationalBitModel.Dyadic,
      output bits = pack (dyadicCodec.put qplus) (dyadicCodec.put qminus) ∧
      0 ≤ qplus.value ∧
      |qplus.value - Real.sqrt (abs (fixedValue (partsValue (integerWord bits)) (sourceClock bits).length))| ≤
        (2:ℝ)^(-((outputClock bits).length:ℤ)) ∧
      |qminus.value - PerfectCommutatorCorrection.signedRoot
        (fixedValue (partsValue (integerWord bits)) (sourceClock bits).length)| ≤
        (2:ℝ)^(-((outputClock bits).length:ℤ)) :=
  ⟨_,_,output_formula bits,positiveData_nonnegative _ _ _,positiveData_error _ _ _,signedData_error _ _ _⟩

end
end AdditiveDichotomyRebuild.BinaryFixedPrecisionSignedRoot
