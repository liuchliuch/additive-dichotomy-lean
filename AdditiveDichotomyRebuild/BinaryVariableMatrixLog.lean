import AdditiveDichotomyRebuild.BinaryVariableMatrixLogError
import AdditiveDichotomyRebuild.BinaryProductStateSizeClock
import AdditiveDichotomyRebuild.BinaryFixedComplexMatrixLogTaylor

/-! A variable-matrix principal-log program.  The source matrix is read
from actual signed numerator records.  Its shared exponent, the desired
accuracy, the rescaling precision and the Taylor count are physical words;
the only fixed precision constant depends on the matrix dimension. -/
namespace AdditiveDichotomyRebuild.BinaryVariableMatrixLog

open ComputationalBitModel NativeLocalMatrixLog BinaryFixedComplexMatrix
open FixedMatrixLogPrecision (δ coefficientExponent workingPrecision)
open BinaryBlockDecoderMachine BinarySecondBlockDecoder
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)
open BinaryNaturalDivision (bitPolyTime_const)
open BinaryProductStateSize (repeatFixed bitPolyTime_repeatFixed repeatFixed_length)
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

def request (accuracy sourceClock matrixWord : Binary) : Binary := pack accuracy (pack sourceClock matrixWord)
def accuracyClock (bits : Binary) : Binary := firstPayload bits
def inputClock (bits : Binary) : Binary := firstPayload (secondPayload bits)
def inputWord (bits : Binary) : Binary := secondPayload (secondPayload bits)

theorem bitPolyTime_accuracyClock : BitPolyTime accuracyClock := bitPolyTime_firstPayload
theorem bitPolyTime_inputClock : BitPolyTime inputClock := bitPolyTime_firstPayload.comp bitPolyTime_secondPayload
theorem bitPolyTime_inputWord : BitPolyTime inputWord := bitPolyTime_secondPayload.comp bitPolyTime_secondPayload

def precisionClock (d : ℕ) (bits : Binary) : Binary :=
  repeatFixed 3 bits ++ List.replicate (coefficientExponent d + 12) true
def countClock (bits : Binary) : Binary := bits ++ List.replicate 5 true

theorem bitPolyTime_precisionClock (d : ℕ) : BitPolyTime (precisionClock d) :=
  (bitPolyTime_repeatFixed 3).append (bitPolyTime_const _)
theorem bitPolyTime_countClock : BitPolyTime countClock :=
  BinarySuffixMachine.bitPolyTime_append_fixed _

@[simp] theorem precisionClock_length (d : ℕ) (bits : Binary) :
    (precisionClock d bits).length = workingPrecision bits.length (coefficientExponent d) := by
  simp only [precisionClock,List.length_append,repeatFixed_length,List.length_replicate,
    FixedMatrixLogPrecision.workingPrecision,FixedMatrixLogPrecision.basePrecision]
  omega

@[simp] theorem countClock_length (bits : Binary) : (countClock bits).length = bits.length+5 := by
  simp only [countClock,List.length_append,List.length_replicate]

def rescaledOutput (d : ℕ) (bits : Binary) : Binary :=
  rescaleOutput d (BinaryFixedComplexMatrix.request (precisionClock d bits) (inputClock bits) (inputWord bits))

theorem bitPolyTime_rescaledOutput (d : ℕ) : BitPolyTime (rescaledOutput d) := by
  unfold rescaledOutput
  simpa only [BinaryFixedComplexMatrix.request,pack,binaryCodec,Function.comp_def] using
    (bitPolyTime_rescaleOutput d).comp
      ((bitPolyTime_precisionClock d).pair (bitPolyTime_inputClock.pair bitPolyTime_inputWord))

def shiftOutput (d : ℕ) (bits : Binary) : Binary :=
  subtractOutput d (pack (rescaledOutput d bits) (identityOutput d (precisionClock d bits)))

theorem bitPolyTime_shiftOutput (d : ℕ) : BitPolyTime (shiftOutput d) := by
  unfold shiftOutput
  simpa only [pack,binaryCodec,Function.comp_def] using (bitPolyTime_subtractOutput d).comp
    ((bitPolyTime_rescaledOutput d).pair ((bitPolyTime_identityOutput d).comp (bitPolyTime_precisionClock d)))

theorem shiftOutput_encoded (d : ℕ) (bits : Binary) :
    shiftOutput d bits = (matrixCodec d).put
      (shiftData (rawMatrix d (inputWord bits)) (inputClock bits).length (precisionClock d bits).length) := by
  simp only [shiftOutput,rescaledOutput,rescaleOutput_formula,BinaryFixedComplexMatrix.request,
    clockField,leftField,rightField,firstPayload_pack,secondPayload_pack,
    identityOutput_formula,subtractOutput_on_encoded,shiftData]

def output (d : ℕ) (bits : Binary) : Binary :=
  logTaylorOutput d (BinaryFixedComplexMatrix.request
    (precisionClock d bits) (countClock bits) (shiftOutput d bits))

theorem bitPolyTime_output (d : ℕ) : BitPolyTime (output d) := by
  unfold output
  simpa only [BinaryFixedComplexMatrix.request,pack,binaryCodec,Function.comp_def] using
    (bitPolyTime_logTaylorOutput d).comp
      ((bitPolyTime_precisionClock d).pair (bitPolyTime_countClock.pair (bitPolyTime_shiftOutput d)))

def data (d : ℕ) (bits : Binary) : Data d :=
  logData (rawMatrix d (inputWord bits)) (inputClock bits).length bits.length

theorem output_encoded (d : ℕ) (bits : Binary) :
    output d bits = (matrixCodec d).put (data d bits) := by
  rw [output,shiftOutput_encoded,logTaylorOutput_on_encoded,precisionClock_length,countClock_length]
  rfl

theorem output_decodes (d : ℕ) (bits : Binary) :
    (matrixCodec d).decode (output d bits) = some (data d bits) := by
  rw [output_encoded,Codec.decode_put]

def inputValue (d : ℕ) (bits : Binary) : Matrix (Fin d) (Fin d) ℂ :=
  matrixValue (rawMatrix d (inputWord bits)) (inputClock bits).length

theorem inputValue_on_encoded {d : ℕ} (A : Data d) (accuracy sourceClock : Binary) :
    inputValue d (request accuracy sourceClock ((matrixCodec d).put A)) =
      matrixValue A sourceClock.length := by
  simp only [inputValue,request,inputWord,inputClock,firstPayload_pack,secondPayload_pack,rawMatrix_put]

theorem output_on_encoded {d : ℕ} (A : Data d) (accuracy sourceClock : Binary) :
    output d (request accuracy sourceClock ((matrixCodec d).put A)) = (matrixCodec d).put
      (logData A sourceClock.length (request accuracy sourceClock ((matrixCodec d).put A)).length) := by
  simp only [output_encoded,data,inputWord,inputClock,request,firstPayload_pack,secondPayload_pack,rawMatrix_put]

/-- The target alone is normal. The actual decoded and rounded matrices
may be nonnormal; their error is charged explicitly. -/
theorem output_correct_robust (d : ℕ) (bits : Binary) (U : Matrix (Fin d) (Fin d) ℂ)
    [IsStarNormal U] (hnear : operatorNorm (U-1) ≤ 1/2)
    (hinput : operatorNorm (inputValue d bits-U) ≤ 1/4) :
    ∃ R : Data d, output d bits = (matrixCodec d).put R ∧
      operatorNorm (matrixValue R (precisionClock d bits).length-principalLog U) ≤
        (2:ℝ)^(-((accuracyClock bits).length:ℤ))+
          ((bits.length+5:ℕ):ℝ)*operatorNorm (inputValue d bits-U) := by
  refine ⟨data d bits,output_encoded d bits,?_⟩
  have he := logData_error (rawMatrix d (inputWord bits)) (inputClock bits).length bits.length U hnear hinput
  have hlen : (accuracyClock bits).length ≤ bits.length := BinaryNaturalPower.firstPayload_length_le bits
  have hd : δ bits.length ≤ δ (accuracyClock bits).length := by
    unfold δ
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) hlen)
  rw [precisionClock_length]
  change operatorNorm (matrixValue (logData (rawMatrix d (inputWord bits))
    (inputClock bits).length bits.length) (workingPrecision bits.length (coefficientExponent d))-principalLog U) ≤ _
  apply he.trans
  simpa only [FixedMatrixLogPrecision.δ_eq_zpow,inputValue] using
    add_le_add hd (le_refl (((bits.length+5:ℕ):ℝ)*operatorNorm (inputValue d bits-U)))

/-- Exact decoded input needs only the original normal half-radius chart. -/
theorem output_correct (d : ℕ) (bits : Binary) [IsStarNormal (inputValue d bits)]
    (hnear : operatorNorm (inputValue d bits-1) ≤ 1/2) :
    ∃ R : Data d, output d bits = (matrixCodec d).put R ∧
      operatorNorm (matrixValue R (precisionClock d bits).length-principalLog (inputValue d bits)) ≤
        (2:ℝ)^(-((accuracyClock bits).length:ℤ)) := by
  have he := output_correct_robust d bits (inputValue d bits) hnear
    (by simp only [sub_self,operatorNorm_eq,norm_zero]; norm_num)
  simpa only [sub_self,operatorNorm_eq,norm_zero,mul_zero,add_zero] using he

/-- A residual request places the two original matrix words in the source
matrix field. The actual product program evaluates the left matrix times
the adjoint of the right matrix. -/
def residualRequest (accuracy sourceClock leftWord rightWord : Binary) : Binary :=
  request accuracy sourceClock (pack leftWord rightWord)
def residualLeft (bits : Binary) : Binary := firstPayload (inputWord bits)
def residualRight (bits : Binary) : Binary := secondPayload (inputWord bits)
def residualData (d : ℕ) (bits : Binary) : Data d :=
  multiplyData (rawMatrix d (residualLeft bits)) (adjointData (rawMatrix d (residualRight bits)))
    (inputClock bits).length
def residualProductOutput (d : ℕ) (bits : Binary) : Binary :=
  multiplyOutput d (BinaryFixedComplexMatrix.request (inputClock bits) (residualLeft bits)
    (adjointOutput d (residualRight bits)))

theorem bitPolyTime_residualProductOutput (d : ℕ) : BitPolyTime (residualProductOutput d) := by
  have hl : BitPolyTime residualLeft := bitPolyTime_firstPayload.comp bitPolyTime_inputWord
  have hr : BitPolyTime residualRight := bitPolyTime_secondPayload.comp bitPolyTime_inputWord
  unfold residualProductOutput
  simpa only [BinaryFixedComplexMatrix.request,pack,binaryCodec,Function.comp_def] using
    (bitPolyTime_multiplyOutput d).comp
      (bitPolyTime_inputClock.pair (hl.pair ((bitPolyTime_adjointOutput d).comp hr)))

theorem residualProductOutput_encoded (d : ℕ) (bits : Binary) :
    residualProductOutput d bits = (matrixCodec d).put (residualData d bits) := by
  simp only [residualProductOutput,multiplyOutput_formula,BinaryFixedComplexMatrix.request,
    clockField,leftField,rightField,firstPayload_pack,secondPayload_pack,
    adjointOutput_formula,rawMatrix_put,residualData]

def residualLogInput (d : ℕ) (bits : Binary) : Binary :=
  request (accuracyClock bits) (inputClock bits) (residualProductOutput d bits)
def residualLogProgram (d : ℕ) : Binary → Binary := output d ∘ residualLogInput d

theorem bitPolyTime_residualLogInput (d : ℕ) : BitPolyTime (residualLogInput d) := by
  unfold residualLogInput
  simpa only [request,pack,binaryCodec,Function.comp_def] using
    bitPolyTime_accuracyClock.pair (bitPolyTime_inputClock.pair (bitPolyTime_residualProductOutput d))

theorem bitPolyTime_residualLogProgram (d : ℕ) : BitPolyTime (residualLogProgram d) :=
  (bitPolyTime_output d).comp (bitPolyTime_residualLogInput d)

theorem residual_inputValue (d : ℕ) (bits : Binary) :
    inputValue d (residualLogInput d bits) = matrixValue (residualData d bits) (inputClock bits).length := by
  simp only [inputValue,residualLogInput,request,inputWord,inputClock,
    firstPayload_pack,secondPayload_pack,residualProductOutput_encoded,rawMatrix_put]

theorem residual_accuracyClock (d : ℕ) (bits : Binary) :
    accuracyClock (residualLogInput d bits) = accuracyClock bits := by
  simp only [accuracyClock,residualLogInput,request,firstPayload_pack]

theorem residualData_error (d : ℕ) (bits : Binary) :
    operatorNorm (matrixValue (residualData d bits) (inputClock bits).length-
      matrixValue (rawMatrix d (residualLeft bits)) (inputClock bits).length*
        (matrixValue (rawMatrix d (residualRight bits)) (inputClock bits).length).conjTranspose) ≤
      2*(d:ℝ)^3/(2:ℝ)^(inputClock bits).length := by
  simpa only [residualData,matrixValue_adjoint] using
    multiplyData_operator_error (rawMatrix d (residualLeft bits))
      (adjointData (rawMatrix d (residualRight bits))) (inputClock bits).length

attribute [local irreducible] output residualLogInput residualProductOutput

theorem residualLogProgram_correct_robust (d : ℕ) (bits : Binary)
    (U : Matrix (Fin d) (Fin d) ℂ) [IsStarNormal U]
    (hnear : operatorNorm (U-1) ≤ 1/2)
    (hinput : operatorNorm (matrixValue (residualData d bits) (inputClock bits).length-U) ≤ 1/4) :
    ∃ R : Data d, residualLogProgram d bits = (matrixCodec d).put R ∧
      operatorNorm (matrixValue R (precisionClock d (residualLogInput d bits)).length-principalLog U) ≤
        (2:ℝ)^(-((accuracyClock bits).length:ℤ))+
          (((residualLogInput d bits).length+5:ℕ):ℝ)*
            operatorNorm (matrixValue (residualData d bits) (inputClock bits).length-U) := by
  obtain ⟨R,hR,he⟩ := output_correct_robust d (residualLogInput d bits) U hnear
    (by simpa only [residual_inputValue] using hinput)
  refine ⟨R,?_,?_⟩
  · simpa only [residualLogProgram,Function.comp_apply] using hR
  · simpa only [residual_accuracyClock,residual_inputValue] using he

end
end AdditiveDichotomyRebuild.BinaryVariableMatrixLog
