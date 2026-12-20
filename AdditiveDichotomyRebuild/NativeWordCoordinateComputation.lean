import AdditiveDichotomyRebuild.NativeWordCoordinateComputationPrecision
import AdditiveDichotomyRebuild.NativeEffectiveWordBracketPreprocessing
import AdditiveDichotomyRebuild.BinaryFixedComplexMatrixRescale
import AdditiveDichotomyRebuild.NativeFixedMatrixRawNorm
import AdditiveDichotomyRebuild.BinaryProductStateSizeClock

/-! Actual coordinates in the original signed-word bracket basis.  The
input contains physical accuracy and source-exponent words together with
the raw matrix record. Precision is generated from the whole physical
request, so arbitrary decoded matrix norms require no domain certificate. -/
namespace AdditiveDichotomyRebuild.NativeWordCoordinateComputation

open GateSemantics ComputationalBitModel PositiveWordSubstitution NativeLocalMatrixLog
open BinaryFixedComplexMatrix BinaryFiniteAlgebraicMatrixLog NativeWordBracketCoordinates
open NativeWordGramComputation NativeWordBracketComputation NativeEffectiveWordBracketPreprocessing
open FixedMatrixLogPrecision (δ coefficientExponent)
open BinaryBlockDecoderMachine BinarySecondBlockDecoder
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)
open BinaryNaturalDivision (bitPolyTime_const)
open BinaryProductStateSize (repeatFixed bitPolyTime_repeatFixed repeatFixed_length)
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {G : GateLibrary} {n : ℕ} {H : Submonoid (QubitMatrix n)}
  {hclosed : IsClosed (H : Set (QubitMatrix n))}

def request (accuracy sourceClock matrixWord : Binary) : Binary :=
  pack accuracy (pack sourceClock matrixWord)
def accuracyClock (bits : Binary) : Binary := firstPayload bits
def inputClock (bits : Binary) : Binary := firstPayload (secondPayload bits)
def inputWord (bits : Binary) : Binary := secondPayload (secondPayload bits)

theorem bitPolyTime_accuracyClock : BitPolyTime accuracyClock := bitPolyTime_firstPayload
theorem bitPolyTime_inputClock : BitPolyTime inputClock :=
  bitPolyTime_firstPayload.comp bitPolyTime_secondPayload
theorem bitPolyTime_inputWord : BitPolyTime inputWord :=
  bitPolyTime_secondPayload.comp bitPolyTime_secondPayload

theorem accuracyClock_length_le (bits : Binary) : (accuracyClock bits).length ≤ bits.length :=
  BinaryNaturalPower.firstPayload_length_le bits

theorem inputWord_length_le (bits : Binary) : (inputWord bits).length ≤ bits.length :=
  (BinaryNaturalPower.secondPayload_length_le _).trans
    (BinaryNaturalPower.secondPayload_length_le bits)

def inverseGramTarget (p : Preprocessing G n H hclosed) : Matrix (Fin p.size) (Fin p.size) ℂ :=
  ((realGram p.left p.right)⁻¹).map (algebraMap ℝ ℂ)

def guardBits (p : Preprocessing G n H hclosed) : ℕ :=
  coordinateShift (Fintype.card (Bits n)) p.size ‖inverseGramTarget p‖

def bracketInput (p : Preprocessing G n H hclosed) (bits : Binary) : Binary :=
  repeatFixed 4 bits ++ List.replicate (coefficientExponent p.size + guardBits p) true

def commonClock (p : Preprocessing G n H hclosed) : Binary → Binary :=
  bracketPrecisionClock n ∘ bracketInput p

def inverseInput (p : Preprocessing G n H hclosed) (bits : Binary) : Binary :=
  repeatFixed 12 bits ++ List.replicate
    (2*coefficientExponent p.size+3*guardBits p+coefficientExponent (Fintype.card (Bits n))+19) true

theorem bitPolyTime_bracketInput (p : Preprocessing G n H hclosed) : BitPolyTime (bracketInput p) :=
  (bitPolyTime_repeatFixed 4).append (bitPolyTime_const _)
theorem bitPolyTime_commonClock (p : Preprocessing G n H hclosed) : BitPolyTime (commonClock p) :=
  (bitPolyTime_bracketPrecisionClock n).comp (bitPolyTime_bracketInput p)
theorem bitPolyTime_inverseInput (p : Preprocessing G n H hclosed) : BitPolyTime (inverseInput p) :=
  (bitPolyTime_repeatFixed 12).append (bitPolyTime_const _)

@[simp] theorem bracketInput_length (p : Preprocessing G n H hclosed) (bits : Binary) :
    (bracketInput p bits).length = 4*bits.length+coefficientExponent p.size+guardBits p := by
  simp only [bracketInput, List.length_append, repeatFixed_length, List.length_replicate]
  omega

@[simp] theorem commonClock_length (p : Preprocessing G n H hclosed) (bits : Binary) :
    (commonClock p bits).length = 12*bits.length+3*coefficientExponent p.size+
      3*guardBits p+coefficientExponent (Fintype.card (Bits n))+21 := by
  simp only [commonClock, Function.comp_apply, bracketPrecisionClock_length, bracketInput_length]
  omega

@[simp] theorem inverseInput_length (p : Preprocessing G n H hclosed) (bits : Binary) :
    (inverseInput p bits).length = 12*bits.length+2*coefficientExponent p.size+
      3*guardBits p+coefficientExponent (Fintype.card (Bits n))+19 := by
  simp only [inverseInput, List.length_append, repeatFixed_length, List.length_replicate]
  omega

theorem inverse_precision_eq (p : Preprocessing G n H hclosed) (bits : Binary) :
    (inverseInput p bits).length+coefficientExponent p.size+2 = (commonClock p bits).length := by
  rw [inverseInput_length, commonClock_length]
  omega

theorem bracket_length_le_inverse (p : Preprocessing G n H hclosed) (bits : Binary) :
    (bracketInput p bits).length ≤ (inverseInput p bits).length := by
  rw [bracketInput_length, inverseInput_length]
  omega

theorem bracket_length_le_common (p : Preprocessing G n H hclosed) (bits : Binary) :
    (bracketInput p bits).length ≤ (commonClock p bits).length := by
  rw [bracketInput_length, commonClock_length]
  omega

def familyProgram (p : Preprocessing G n H hclosed) (i : Fin p.size) : Binary → Binary :=
  wordBracketAlgorithm (p.left i) (p.right i) ∘ bracketInput p
def familyData (p : Preprocessing G n H hclosed) (bits : Binary) : Fin p.size → Data (Fintype.card (Bits n)) :=
  fun i => wordBracketData (p.left i) (p.right i) (bracketInput p bits)
def inverseOutput (p : Preprocessing G n H hclosed) : Binary → Binary :=
  inverseGramProgram p ∘ inverseInput p
def inverseData (p : Preprocessing G n H hclosed) (bits : Binary) : Data p.size :=
  rawMatrix p.size (inverseOutput p bits)
def inputOutput (p : Preprocessing G n H hclosed) (bits : Binary) : Binary :=
  rescaleOutput (Fintype.card (Bits n))
    (BinaryFixedComplexMatrix.request (commonClock p bits) (inputClock bits) (inputWord bits))
def inputData (p : Preprocessing G n H hclosed) (bits : Binary) : Data (Fintype.card (Bits n)) :=
  rescaleData (rawMatrix (Fintype.card (Bits n)) (inputWord bits))
    (inputClock bits).length (commonClock p bits).length
def sourceX (bits : Binary) : Matrix (Fin (Fintype.card (Bits n))) (Fin (Fintype.card (Bits n))) ℂ :=
  matrixValue (rawMatrix (Fintype.card (Bits n)) (inputWord bits)) (inputClock bits).length

theorem bitPolyTime_familyProgram (p : Preprocessing G n H hclosed) (i : Fin p.size) :
    BitPolyTime (familyProgram p i) :=
  (bitPolyTime_wordBracketAlgorithm _ _).comp (bitPolyTime_bracketInput p)
theorem bitPolyTime_inverseOutput (p : Preprocessing G n H hclosed) : BitPolyTime (inverseOutput p) :=
  (bitPolyTime_inverseGramProgram p).comp (bitPolyTime_inverseInput p)
theorem bitPolyTime_inputOutput (p : Preprocessing G n H hclosed) : BitPolyTime (inputOutput p) := by
  unfold inputOutput
  simpa only [BinaryFixedComplexMatrix.request, pack, binaryCodec, Function.comp_def] using
    (bitPolyTime_rescaleOutput (Fintype.card (Bits n))).comp
      ((bitPolyTime_commonClock p).pair (bitPolyTime_inputClock.pair bitPolyTime_inputWord))

theorem familyProgram_encoded (p : Preprocessing G n H hclosed) (i : Fin p.size) (bits : Binary) :
    familyProgram p i bits = (matrixCodec (Fintype.card (Bits n))).put (familyData p bits i) :=
  wordBracketAlgorithm_encoded _ _ (p.left_near i) (p.right_near i) _

theorem inverseOutput_correct (p : Preprocessing G n H hclosed) (bits : Binary) :
    ∃ Γ : Data p.size, inverseOutput p bits = (matrixCodec p.size).put Γ ∧
      ‖matrixValue Γ (commonClock p bits).length-inverseGramTarget p‖ ≤ δ (bracketInput p bits).length := by
  obtain ⟨Γ,hΓ,he⟩ := inverseGramProgram_correct p (inverseInput p bits)
  refine ⟨Γ,hΓ,?_⟩
  have he' : ‖matrixValue Γ (commonClock p bits).length-inverseGramTarget p‖ ≤
      δ (inverseInput p bits).length := by
    simpa only [operatorNorm_eq, inverse_precision_eq, FixedMatrixLogPrecision.δ_eq_zpow,
      inverseGramTarget] using he
  exact he'.trans (delta_mono _ _ (bracket_length_le_inverse p bits))

theorem inverseOutput_encoded (p : Preprocessing G n H hclosed) (bits : Binary) :
    inverseOutput p bits = (matrixCodec p.size).put (inverseData p bits) := by
  obtain ⟨Γ,hΓ,_⟩ := inverseOutput_correct p bits
  simp only [inverseData, hΓ, rawMatrix_put]

theorem inverseData_error (p : Preprocessing G n H hclosed) (bits : Binary) :
    ‖matrixValue (inverseData p bits) (commonClock p bits).length-inverseGramTarget p‖ ≤
      δ (bracketInput p bits).length := by
  obtain ⟨Γ,hΓ,he⟩ := inverseOutput_correct p bits
  simpa only [inverseData, hΓ, rawMatrix_put] using he

theorem inputOutput_encoded (p : Preprocessing G n H hclosed) (bits : Binary) :
    inputOutput p bits = (matrixCodec (Fintype.card (Bits n))).put (inputData p bits) := by
  simp only [inputOutput,rescaleOutput_formula,BinaryFixedComplexMatrix.request,
    clockField,leftField,rightField,firstPayload_pack,secondPayload_pack,inputData]

def programInput (p : Preprocessing G n H hclosed) (bits : Binary) : Binary :=
  BinaryFixedComplexMatrix.request (commonClock p bits) (inverseOutput p bits)
    (pack (fixedFramedStream (familyProgram p) bits) (inputOutput p bits))
def coordinateProgram (p : Preprocessing G n H hclosed) : Binary → Binary :=
  coordinatesOutput (Fintype.card (Bits n)) p.size ∘ programInput p
def coordinateData (p : Preprocessing G n H hclosed) (bits : Binary) : Data p.size :=
  coordinatesData (inverseData p bits) (familyData p bits) (inputData p bits) (commonClock p bits).length

theorem bitPolyTime_programInput (p : Preprocessing G n H hclosed) : BitPolyTime (programInput p) := by
  unfold programInput
  simpa only [BinaryFixedComplexMatrix.request, pack, binaryCodec, Function.comp_def] using
    (bitPolyTime_commonClock p).pair ((bitPolyTime_inverseOutput p).pair
      ((bitPolyTime_fixedFramedStream (familyProgram p) (bitPolyTime_familyProgram p)).pair
        (bitPolyTime_inputOutput p)))

theorem bitPolyTime_coordinateProgram (p : Preprocessing G n H hclosed) :
    BitPolyTime (coordinateProgram p) :=
  (bitPolyTime_coordinatesOutput (Fintype.card (Bits n)) p.size).comp (bitPolyTime_programInput p)

theorem coordinateProgram_encoded (p : Preprocessing G n H hclosed) (bits : Binary) :
    coordinateProgram p bits = (matrixCodec p.size).put (coordinateData p bits) := by
  have hf : fixedFramedStream (familyProgram p) bits =
      BinaryFramedListFold.stream (List.ofFn (fun i =>
        (matrixCodec (Fintype.card (Bits n))).put (familyData p bits i))) := by
    unfold fixedFramedStream
    congr 1
    apply List.ofFn_inj.mpr
    funext i
    exact familyProgram_encoded p i bits
  unfold coordinateProgram programInput
  rw [Function.comp_apply, inverseOutput_encoded, inputOutput_encoded, hf]
  simpa only [coordinatesRequest,coordinateData] using
    coordinatesOutput_on_encoded (commonClock p bits) (inverseData p bits)
      (familyData p bits) (inputData p bits)

theorem familyData_error (p : Preprocessing G n H hclosed) (bits : Binary) (i : Fin p.size) :
    ‖matrixValue (familyData p bits i) (commonClock p bits).length -
      indexedBracketFamily p.left p.right i‖ ≤ δ (bracketInput p bits).length := by
  simpa only [operatorNorm_eq, FixedMatrixLogPrecision.δ_eq_zpow, familyData,
    commonClock, Function.comp_apply, indexedBracketFamily] using
    wordBracketData_indexed_error (p.left i) (p.right i) (p.left_near i) (p.right_near i)
      (bracketInput p bits)

theorem inputData_error (p : Preprocessing G n H hclosed) (bits : Binary) :
    ‖matrixValue (inputData p bits) (commonClock p bits).length-sourceX (n := n) bits‖ ≤
      2*(Fintype.card (Bits n):ℝ)^2*δ (bracketInput p bits).length := by
  have h := rescaleData_operator_error
    (rawMatrix (Fintype.card (Bits n)) (inputWord bits))
    (inputClock bits).length (commonClock p bits).length
  have hm := delta_mono _ _ (bracket_length_le_common p bits)
  have hs := mul_le_mul_of_nonneg_left hm
    (by positivity : (0:ℝ) ≤ 2*(Fintype.card (Bits n):ℝ)^2)
  change ‖matrixValue (inputData p bits) (commonClock p bits).length-sourceX (n := n) bits‖ ≤ _ at h
  apply h.trans
  simpa only [δ, mul_one_div] using hs

theorem sourceX_norm (bits : Binary) :
    ‖sourceX (n := n) bits‖ ≤ (Fintype.card (Bits n):ℝ)^2*(2:ℝ)^(2*bits.length+4) := by
  simpa only [operatorNorm_eq,sourceX] using
    NativeFixedMatrixRawNorm.rawMatrix_operatorNorm_le_of_length (Fintype.card (Bits n))
      (inputWord bits) (inputClock bits).length bits.length (inputWord_length_le bits)

theorem coordinateData_error (p : Preprocessing G n H hclosed) (bits : Binary) :
    operatorNorm (matrixValue (coordinateData p bits) (commonClock p bits).length-
      sourceTarget (inverseGramTarget p) (indexedBracketFamily p.left p.right) (sourceX (n := n) bits)) ≤
        δ bits.length := by
  have he := coordinatesData_source_error (inverseGramTarget p)
    (indexedBracketFamily p.left p.right) (sourceX (n := n) bits)
    (inverseData p bits) (familyData p bits) (inputData p bits) (commonClock p bits).length
    ((Fintype.card (Bits n):ℝ)^2*(2:ℝ)^(2*bits.length+4)) (δ (bracketInput p bits).length)
    (fun i => indexed_bracket_norm_le (p.left i) (p.right i) (p.left_near i) (p.right_near i))
    (sourceX_norm bits) (inverseData_error p bits) (familyData_error p bits)
    (inputData_error p bits) (delta_mono _ _ (bracket_length_le_common p bits))
    (delta_le_one _)
  apply he.trans
  simpa only [bracketInput_length,guardBits] using
    coordinate_total_precision (Fintype.card (Bits n)) p.size ‖inverseGramTarget p‖
      bits.length (coefficientExponent p.size) (norm_nonneg _)

def originalX (bits : Binary) : QubitMatrix n :=
  unindexedValue (Bits n) (rawMatrix (Fintype.card (Bits n)) (inputWord bits)) (inputClock bits).length

theorem indexed_originalX (bits : Binary) : indexedMatrix (originalX (n := n) bits) = sourceX (n := n) bits :=
  indexEquiv_unindexedValue _ _

theorem sourceTarget_coordinate (p : Preprocessing G n H hclosed) (bits : Binary)
    (i j : Fin p.size) (hj : j.val = 0) :
    sourceTarget (inverseGramTarget p) (indexedBracketFamily p.left p.right) (sourceX (n := n) bits) i j =
      (gramCoordinate (fun k => wordLogBracket (p.left k) (p.right k)) (originalX (n := n) bits) i:ℂ) := by
  rw [← indexed_originalX]
  simpa only [inverseGramTarget,hj,ite_true] using
    sourceTarget_original_apply p.left p.right (originalX (n := n) bits) i j

/-- All raw requests are covered. The matrix size bound comes from the
actual encoded word, and the first column approximates the literal original
inverse-Gram coordinate formula. -/
theorem coordinateProgram_correct (p : Preprocessing G n H hclosed) (bits : Binary) :
    ∃ C : Data p.size, coordinateProgram p bits = (matrixCodec p.size).put C ∧
      ∀ (i j : Fin p.size), j.val = 0 →
        ‖matrixValue C (commonClock p bits).length i j-
          (gramCoordinate (fun k => wordLogBracket (p.left k) (p.right k))
            (originalX (n := n) bits) i:ℂ)‖ ≤ (2:ℝ)^(-((accuracyClock bits).length:ℤ)) := by
  refine ⟨coordinateData p bits,coordinateProgram_encoded p bits,?_⟩
  intro i j hj
  have h := (norm_matrix_entry_le
    (matrixValue (coordinateData p bits) (commonClock p bits).length-
      sourceTarget (inverseGramTarget p) (indexedBracketFamily p.left p.right) (sourceX (n := n) bits)) i j).trans
        (coordinateData_error p bits)
  have ht := h.trans (delta_mono _ _ (accuracyClock_length_le bits))
  simpa only [Matrix.sub_apply,sourceTarget_coordinate p bits i j hj,
    FixedMatrixLogPrecision.δ_eq_zpow] using ht

theorem coordinateProgram_decodes (p : Preprocessing G n H hclosed) (bits : Binary) :
    (matrixCodec p.size).decode (coordinateProgram p bits) = some (coordinateData p bits) := by
  rw [coordinateProgram_encoded,Codec.decode_put]

end
end AdditiveDichotomyRebuild.NativeWordCoordinateComputation
