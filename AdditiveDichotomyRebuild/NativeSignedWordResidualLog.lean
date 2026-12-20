import AdditiveDichotomyRebuild.NativeSignedWordResidualLogError
import AdditiveDichotomyRebuild.NativeSignedWordEvaluation

/-! A variable target and an encoded original signed word produce the
rounded residual logarithm. The input independently supplies its desired
accuracy and the exponent of the encoded target. All clocks are physical. -/
namespace AdditiveDichotomyRebuild.NativeSignedWordResidualLog
open GateSemantics ComputationalBitModel PositiveWordSubstitution PositiveNativeWordCodec
open BinaryFiniteAlgebraicMatrixLog NativeLocalMatrixLog BinaryFixedComplexMatrix
open BinaryBlockDecoderMachine BinarySecondBlockDecoder
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)
open BinaryNaturalDivision (bitPolyTime_const)
open FixedMatrixLogPrecision (δ coefficientExponent)
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

attribute [local irreducible] BinaryVariableMatrixLog.logData BinaryVariableMatrixLog.residualLogInput
  BinaryVariableMatrixLog.output BinaryVariableMatrixLog.precisionClock
  BinaryFixedComplexMatrix.matrixValue BinaryFixedComplexMatrix.rawMatrix
  BinaryFixedComplexMatrix.rescaleData BinaryFixedComplexMatrix.multiplyData
  NativeSignedWordEvaluation.wordEvaluationClock NativeSignedWordEvaluation.wordEvaluationMatrix

abbrev dimension (n : ℕ) := Fintype.card (Bits n)

def request (accuracy sourceClock targetMatrixWord signedWordBits : Binary) : Binary :=
  pack accuracy (pack sourceClock (pack targetMatrixWord signedWordBits))
def accuracyClock : Binary → Binary := firstPayload
def sourceClock : Binary → Binary := firstPayload ∘ secondPayload
def targetWord : Binary → Binary := firstPayload ∘ secondPayload ∘ secondPayload
def signedWord : Binary → Binary := secondPayload ∘ secondPayload ∘ secondPayload

theorem bitPolyTime_accuracyClock : BitPolyTime accuracyClock := bitPolyTime_firstPayload
theorem bitPolyTime_sourceClock : BitPolyTime sourceClock := bitPolyTime_firstPayload.comp bitPolyTime_secondPayload
theorem bitPolyTime_targetWord : BitPolyTime targetWord :=
  bitPolyTime_firstPayload.comp (bitPolyTime_secondPayload.comp bitPolyTime_secondPayload)
theorem bitPolyTime_signedWord : BitPolyTime signedWord :=
  bitPolyTime_secondPayload.comp (bitPolyTime_secondPayload.comp bitPolyTime_secondPayload)

def targetValue (n : ℕ) (bits : Binary) : QubitMatrix n :=
  unindexedValue (Bits n) (rawMatrix (dimension n) (targetWord bits)) (sourceClock bits).length

@[simp] theorem targetValue_request (n : ℕ) (accuracy sourceClock targetMatrixWord signedWordBits : Binary) :
    targetValue n (request accuracy sourceClock targetMatrixWord signedWordBits) =
      unindexedValue (Bits n) (rawMatrix (dimension n) targetMatrixWord) sourceClock.length := by
  simp only [targetValue,request,NativeSignedWordResidualLog.sourceClock,targetWord,
    Function.comp_apply,firstPayload_pack,secondPayload_pack]

def productClock (n : ℕ) (bits : Binary) : Binary :=
  accuracyClock bits ++ List.replicate (coefficientExponent (dimension n) + 8) true
def logAccuracyClock (bits : Binary) : Binary := accuracyClock bits ++ [true]

theorem bitPolyTime_productClock (n : ℕ) : BitPolyTime (productClock n) :=
  bitPolyTime_accuracyClock.append (bitPolyTime_const _)
theorem bitPolyTime_logAccuracyClock : BitPolyTime logAccuracyClock :=
  bitPolyTime_accuracyClock.append (bitPolyTime_const _)

@[simp] theorem productClock_length (n : ℕ) (bits : Binary) :
    (productClock n bits).length = precision (dimension n) (accuracyClock bits).length := by
  simp only [productClock,precision,List.length_append,List.length_replicate]
  omega

@[simp] theorem logAccuracyClock_length (bits : Binary) :
    (logAccuracyClock bits).length = (accuracyClock bits).length+1 := by
  simp [logAccuracyClock]

def evaluationRequest (n : ℕ) (bits : Binary) : Binary :=
  NativeSignedWordEvaluation.request (productClock n bits) (signedWord bits)
def wordClock (n : ℕ) (bits : Binary) : Binary :=
  NativeSignedWordEvaluation.wordEvaluationClock n (evaluationRequest n bits)
def wordMatrix (G : GateLibrary) (n : ℕ) (bits : Binary) : Binary :=
  NativeSignedWordEvaluation.wordEvaluationMatrix G n (evaluationRequest n bits)

theorem bitPolyTime_evaluationRequest (n : ℕ) : BitPolyTime (evaluationRequest n) := by
  unfold evaluationRequest NativeSignedWordEvaluation.request
  simpa only [pack,binaryCodec] using
    (bitPolyTime_productClock n).pair bitPolyTime_signedWord

theorem bitPolyTime_wordClock (n : ℕ) : BitPolyTime (wordClock n) :=
  (NativeSignedWordEvaluation.bitPolyTime_wordEvaluationClock n).comp (bitPolyTime_evaluationRequest n)
theorem bitPolyTime_wordMatrix (G : GateLibrary) (n : ℕ) : BitPolyTime (wordMatrix G n) :=
  (NativeSignedWordEvaluation.bitPolyTime_wordEvaluationMatrix G n).comp (bitPolyTime_evaluationRequest n)

def scaledTarget (n : ℕ) (bits : Binary) : Binary :=
  rescaleOutput (dimension n)
    (BinaryFixedComplexMatrix.request (productClock n bits) (sourceClock bits) (targetWord bits))
def scaledWord (G : GateLibrary) (n : ℕ) (bits : Binary) : Binary :=
  rescaleOutput (dimension n)
    (BinaryFixedComplexMatrix.request (productClock n bits) (wordClock n bits) (wordMatrix G n bits))

theorem bitPolyTime_scaledTarget (n : ℕ) : BitPolyTime (scaledTarget n) := by
  unfold scaledTarget BinaryFixedComplexMatrix.request
  simpa only [pack,binaryCodec,Function.comp_def] using
    (bitPolyTime_rescaleOutput (dimension n)).comp
      ((bitPolyTime_productClock n).pair (bitPolyTime_sourceClock.pair bitPolyTime_targetWord))

theorem bitPolyTime_scaledWord (G : GateLibrary) (n : ℕ) : BitPolyTime (scaledWord G n) := by
  unfold scaledWord BinaryFixedComplexMatrix.request
  simpa only [pack,binaryCodec,Function.comp_def] using
    (bitPolyTime_rescaleOutput (dimension n)).comp
      ((bitPolyTime_productClock n).pair ((bitPolyTime_wordClock n).pair (bitPolyTime_wordMatrix G n)))

def productRequest (G : GateLibrary) (n : ℕ) (bits : Binary) : Binary :=
  BinaryVariableMatrixLog.residualRequest (logAccuracyClock bits) (productClock n bits)
    (scaledTarget n bits) (scaledWord G n bits)
def logRequest (G : GateLibrary) (n : ℕ) (bits : Binary) : Binary :=
  BinaryVariableMatrixLog.residualLogInput (dimension n) (productRequest G n bits)
def outputClock (G : GateLibrary) (n : ℕ) (bits : Binary) : Binary :=
  BinaryVariableMatrixLog.precisionClock (dimension n) (logRequest G n bits)
def outputMatrix (G : GateLibrary) (n : ℕ) (bits : Binary) : Binary :=
  BinaryVariableMatrixLog.output (dimension n) (logRequest G n bits)
def output (G : GateLibrary) (n : ℕ) (bits : Binary) : Binary :=
  pack (outputClock G n bits) (outputMatrix G n bits)

theorem bitPolyTime_productRequest (G : GateLibrary) (n : ℕ) : BitPolyTime (productRequest G n) := by
  unfold productRequest BinaryVariableMatrixLog.residualRequest BinaryVariableMatrixLog.request
  simpa only [pack,binaryCodec] using bitPolyTime_logAccuracyClock.pair
      ((bitPolyTime_productClock n).pair ((bitPolyTime_scaledTarget n).pair (bitPolyTime_scaledWord G n)))
theorem bitPolyTime_logRequest (G : GateLibrary) (n : ℕ) : BitPolyTime (logRequest G n) :=
  (BinaryVariableMatrixLog.bitPolyTime_residualLogInput _).comp (bitPolyTime_productRequest G n)
theorem bitPolyTime_outputClock (G : GateLibrary) (n : ℕ) : BitPolyTime (outputClock G n) :=
  (BinaryVariableMatrixLog.bitPolyTime_precisionClock _).comp (bitPolyTime_logRequest G n)
theorem bitPolyTime_outputMatrix (G : GateLibrary) (n : ℕ) : BitPolyTime (outputMatrix G n) :=
  (BinaryVariableMatrixLog.bitPolyTime_output _).comp (bitPolyTime_logRequest G n)
theorem bitPolyTime_output (G : GateLibrary) (n : ℕ) : BitPolyTime (output G n) :=
  (bitPolyTime_outputClock G n).pair (bitPolyTime_outputMatrix G n)

def outputData (G : GateLibrary) (n : ℕ) (bits : Binary) : Data (dimension n) :=
  BinaryVariableMatrixLog.data (dimension n) (logRequest G n bits)

theorem outputMatrix_encoded (G : GateLibrary) (n : ℕ) (bits : Binary) :
    outputMatrix G n bits = (matrixCodec (dimension n)).put (outputData G n bits) :=
  BinaryVariableMatrixLog.output_encoded _ _

theorem output_encoded (G : GateLibrary) (n : ℕ) (bits : Binary) :
    output G n bits = pack (outputClock G n bits) ((matrixCodec (dimension n)).put (outputData G n bits)) :=
  congrArg (pack (outputClock G n bits)) (outputMatrix_encoded G n bits)

theorem logRequest_accuracyLength (G : GateLibrary) (n : ℕ) (bits : Binary) :
    (BinaryVariableMatrixLog.accuracyClock (logRequest G n bits)).length = (accuracyClock bits).length+1 := by
  rw [logRequest,BinaryVariableMatrixLog.residual_accuracyClock]
  simpa only [productRequest,BinaryVariableMatrixLog.residualRequest,BinaryVariableMatrixLog.request,
    BinaryVariableMatrixLog.accuracyClock,firstPayload_pack] using logAccuracyClock_length bits

theorem logRequest_value (G : GateLibrary) (n : ℕ) (bits : Binary) :
    let d := dimension n
    let M := (productClock n bits).length
    let A := rescaleData (rawMatrix d (targetWord bits)) (sourceClock bits).length M
    let B := rescaleData (rawMatrix d (wordMatrix G n bits)) (wordClock n bits).length M
    BinaryVariableMatrixLog.inputValue d (logRequest G n bits) =
      matrixValue (multiplyData A (adjointData B) M) M := by
  simp only [logRequest,BinaryVariableMatrixLog.residual_inputValue,BinaryVariableMatrixLog.residualData,
    BinaryVariableMatrixLog.residualLeft,BinaryVariableMatrixLog.residualRight,productRequest,
    BinaryVariableMatrixLog.residualRequest,BinaryVariableMatrixLog.request,BinaryVariableMatrixLog.inputClock,
    BinaryVariableMatrixLog.inputWord,firstPayload_pack,secondPayload_pack,scaledTarget,scaledWord,
    rescaleOutput_formula,BinaryFixedComplexMatrix.request,clockField,leftField,rightField,rawMatrix_put]

theorem indexedMatrix_norm_sub_target (n : ℕ) (bits : Binary) (U : QubitMatrix n) :
    ‖matrixValue (rawMatrix (dimension n) (targetWord bits)) (sourceClock bits).length-indexedMatrix U‖ =
      operatorNorm (targetValue n bits-U) := by
  have h := StarAlgEquiv.norm_map (indexEquiv (Bits n)) (targetValue n bits-U)
  rw [map_sub] at h
  simpa only [targetValue,indexEquiv_unindexedValue,indexedMatrix,operatorNorm_eq] using h

theorem product_error {G : GateLibrary} {n : ℕ} (bits : Binary) (w : SignedWord G n)
    (hword : signedWord bits = encodeSignedWord w) (U : QubitMatrix n) (hU : IsUnitary U) :
    operatorNorm (BinaryVariableMatrixLog.inputValue (dimension n) (logRequest G n bits) -
      indexedMatrix (U*(evaluateSigned w).conjTranspose)) ≤
      2*operatorNorm (targetValue n bits-U)+δ (accuracyClock bits).length/64 := by
  obtain ⟨B,hB,hBerr⟩ := NativeSignedWordEvaluation.wordEvaluation_correct (productClock n bits) w
  have heval : evaluationRequest n bits =
      NativeSignedWordEvaluation.request (productClock n bits) (encodeSignedWord w) := by
    rw [evaluationRequest,hword]
  have hB' : wordMatrix G n bits = (matrixCodec (dimension n)).put B := by
    simpa only [wordMatrix,heval] using hB
  have hBerr' : ‖matrixValue B (wordClock n bits).length-indexedMatrix (evaluateSigned w)‖ ≤
      δ (precision (dimension n) (accuracyClock bits).length) := by
    have h := StarAlgEquiv.norm_map (indexEquiv (Bits n))
      (unindexedValue (Bits n) B (wordClock n bits).length-evaluateSigned w)
    rw [map_sub,indexEquiv_unindexedValue] at h
    rw [show indexedMatrix (evaluateSigned w) = indexEquiv (Bits n) (evaluateSigned w) from rfl,h]
    simpa only [wordClock,heval,productClock_length,operatorNorm_eq] using hBerr
  have hU' : ‖indexedMatrix U‖ ≤ 1 := by
    change ‖indexEquiv (Bits n) U‖ ≤ 1
    rw [StarAlgEquiv.norm_map (indexEquiv (Bits n)), CStarRing.norm_of_mem_unitary (Unitary.mem_iff.mpr hU)]
  have hW' : ‖indexedMatrix (evaluateSigned w)‖ ≤ 1 :=
    (NativeSignedWordEvaluation.indexed_word_norm w).le
  have hprod := scaled_residual_error (rawMatrix (dimension n) (targetWord bits)) B
    (sourceClock bits).length (wordClock n bits).length (accuracyClock bits).length
      (indexedMatrix U) (indexedMatrix (evaluateSigned w)) hU' hW' hBerr'
  have hindex : indexedMatrix (U*(evaluateSigned w).conjTranspose) =
      indexedMatrix U*(indexedMatrix (evaluateSigned w)).conjTranspose := by
    change indexEquiv (Bits n) (U*star (evaluateSigned w)) =
      indexEquiv (Bits n) U*star (indexEquiv (Bits n) (evaluateSigned w))
    rw [map_mul,map_star]
  rw [logRequest_value,hindex,hB',rawMatrix_put,productClock_length,operatorNorm_eq,
    ← indexedMatrix_norm_sub_target n bits U]
  exact hprod

/-- The numerical logarithm approximates the original residual, with a
uniform constant for inherited error in the decoded target. -/
theorem output_correct_raw {G : GateLibrary} {n : ℕ} (bits : Binary) (w : SignedWord G n)
    (hword : signedWord bits = encodeSignedWord w) (U : QubitMatrix n) (hU : IsUnitary U)
    (hnear : operatorNorm (U*(evaluateSigned w).conjTranspose-1) ≤ 1/2)
    (hinput : operatorNorm (targetValue n bits-U) ≤ 1/32) :
    operatorNorm (unindexedValue (Bits n) (outputData G n bits) (outputClock G n bits).length -
      matrixLog (U*(evaluateSigned w).conjTranspose)) ≤
      δ (accuracyClock bits).length+8*operatorNorm (targetValue n bits-U) := by
  let R := U*(evaluateSigned w).conjTranspose
  have hR : R ∈ unitary (QubitMatrix n) :=
    (unitary (QubitMatrix n)).mul_mem (Unitary.mem_iff.mpr hU)
      (Unitary.star_mem (Unitary.mem_iff.mpr (evaluateSigned_isUnitary w)))
  have hRi : indexedMatrix R ∈ unitary (Matrix (Fin (dimension n)) (Fin (dimension n)) ℂ) :=
    matrix_unitary _ (indexedMatrix_left_unitary _ (Unitary.mem_iff.mp hR).1)
      (indexedMatrix_right_unitary _ (Unitary.mem_iff.mp hR).2)
  let := isStarNormal_of_mem_unitary hRi
  have hprod := product_error bits w hword U hU
  change operatorNorm (BinaryVariableMatrixLog.inputValue (dimension n) (logRequest G n bits)-
    indexedMatrix R) ≤ _ at hprod
  have hprod' : operatorNorm (BinaryVariableMatrixLog.inputValue (dimension n) (logRequest G n bits)-
      indexedMatrix R) ≤ 1/8 := by linarith [delta_le_one (accuracyClock bits).length]
  have he := BinaryVariableMatrixLog.output_correct_interior (dimension n) (logRequest G n bits)
    (indexedMatrix R) (indexedMatrix_near_identity _ hnear) hprod'
  rw [logRequest_accuracyLength,delta_succ] at he
  have hnorm := StarAlgEquiv.norm_map (indexEquiv (Bits n))
    (unindexedValue (Bits n) (outputData G n bits) (outputClock G n bits).length-matrixLog R)
  have hlog := matrixLog_reindex (Fintype.equivFin (Bits n)) R (Unitary.mem_iff.mp hR).1
    (Unitary.mem_iff.mp hR).2 hnear
  change indexEquiv (Bits n) (matrixLog R) = principalLog (indexedMatrix R) at hlog
  rw [map_sub,indexEquiv_unindexedValue,hlog] at hnorm
  rw [operatorNorm_eq,← hnorm]
  change operatorNorm _ ≤ _
  apply he.trans
  have hδ : 0 ≤ δ (accuracyClock bits).length := by unfold δ; positivity
  linarith

theorem output_correct {G : GateLibrary} {n : ℕ} (accuracy clock targetMatrixWord : Binary)
    (w : SignedWord G n) (U : QubitMatrix n) (hU : IsUnitary U)
    (hnear : operatorNorm (U*(evaluateSigned w).conjTranspose-1) ≤ 1/2)
    (hinput : operatorNorm (unindexedValue (Bits n) (rawMatrix (dimension n) targetMatrixWord) clock.length-U)
      ≤ 1/32) :
    let bits := request accuracy clock targetMatrixWord (encodeSignedWord w)
    ∃ A : Data (dimension n), output G n bits = pack (outputClock G n bits) ((matrixCodec (dimension n)).put A) ∧
      operatorNorm (unindexedValue (Bits n) A (outputClock G n bits).length-
        matrixLog (U*(evaluateSigned w).conjTranspose)) ≤ δ accuracy.length+8*
          operatorNorm (unindexedValue (Bits n) (rawMatrix (dimension n) targetMatrixWord) clock.length-U) := by
  let bits := request accuracy clock targetMatrixWord (encodeSignedWord w)
  refine ⟨outputData G n bits,output_encoded G n bits,?_⟩
  have hword : signedWord bits = encodeSignedWord w := by
    simp only [bits,request,signedWord,Function.comp_apply,secondPayload_pack]
  have he := output_correct_raw bits w hword U hU hnear (by simpa only [bits,targetValue_request] using hinput)
  have hacc : accuracyClock bits = accuracy := firstPayload_pack _ _
  rw [hacc,show targetValue n bits = _ from targetValue_request _ _ _ _ _] at he
  exact he

end
end AdditiveDichotomyRebuild.NativeSignedWordResidualLog
