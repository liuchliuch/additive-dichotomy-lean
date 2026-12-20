import AdditiveDichotomyRebuild.BinaryFixedComplexMatrixGram

/-! Fixed-dimensional trace coordinates from a shared-precision inverse
Gram matrix, a fixed matrix family, and an input matrix. The mixed trace
column reuses the actual Gram-entry program after fixed-prefix reframing
and appending the input as the last family item. -/
namespace AdditiveDichotomyRebuild.BinaryFixedComplexMatrix
open ComputationalBitModel Computability BinaryComplexFixedPrecision
open BinaryIntegerArithmetic BinaryBlockDecoderMachine BinarySecondBlockDecoder
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)
open BinaryNaturalDivision (bitPolyTime_const)
open scoped BigOperators Matrix.Norms.L2Operator
noncomputable section
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

def traceColumnData {d r : ℕ} (E : Fin r → Data d) (X : Data d) (m : ℕ) : Data r :=
  fun i j => if j.val=0 then gramData (Fin.snoc E X) m i.castSucc (Fin.last r) else 0

def coordinatesData {d r : ℕ} (Γ : Data r) (E : Fin r → Data d) (X : Data d) (m : ℕ) : Data r :=
  multiplyData Γ (traceColumnData E X m) m

def coordinatesFamilyField (bits : Binary) : Binary := firstPayload (rightField bits)
def coordinatesXField (bits : Binary) : Binary := secondPayload (rightField bits)
def coordinatesFamilyInput (bits : Binary) : Binary := pack (clockField bits) (coordinatesFamilyField bits)

theorem bitPolyTime_coordinatesFamilyField : BitPolyTime coordinatesFamilyField :=
  bitPolyTime_firstPayload.comp bitPolyTime_rightField
theorem bitPolyTime_coordinatesXField : BitPolyTime coordinatesXField :=
  bitPolyTime_secondPayload.comp bitPolyTime_rightField
theorem bitPolyTime_coordinatesFamilyInput : BitPolyTime coordinatesFamilyInput := by
  unfold coordinatesFamilyInput
  simpa only [pack,binaryCodec] using
    bitPolyTime_clockField.pair bitPolyTime_coordinatesFamilyField

def coordinatesItem {r : ℕ} (i : Fin r) : Binary → Binary := gramItem i ∘ coordinatesFamilyInput

theorem bitPolyTime_coordinatesItem {r : ℕ} (i : Fin r) : BitPolyTime (coordinatesItem i) :=
  (bitPolyTime_gramItem i).comp bitPolyTime_coordinatesFamilyInput

def coordinatesRawFamily (d r : ℕ) (bits : Binary) : Fin r → Data d :=
  fun i => rawMatrix d (coordinatesItem i bits)

/-- A finite list of entry programs is fixed program data. No input count
is decoded to determine the number of framing compositions. -/
def fixedFramedStream {r : ℕ} (f : Fin r → Binary → Binary) (bits : Binary) : Binary :=
  BinaryFramedListFold.stream (List.ofFn (fun i => f i bits))

theorem bitPolyTime_fixedFramedStream {r : ℕ} (f : Fin r → Binary → Binary)
    (hf : ∀ i, BitPolyTime (f i)) : BitPolyTime (fixedFramedStream f) := by
  induction r with
  | zero =>
    unfold fixedFramedStream
    simp only [List.ofFn_zero,BinaryFramedListFold.stream_nil]
    exact bitPolyTime_const []
  | succ r ih =>
    have h := (BinaryCodecMachine.bitPolyTime_block.comp (hf 0)).append
      (ih (fun i => f i.succ) (fun i => hf i.succ))
    unfold fixedFramedStream
    simpa only [fixedFramedStream,List.ofFn_succ,BinaryFramedListFold.stream_cons,Function.comp_def] using h

def coordinatesGramInput (r : ℕ) (bits : Binary) : Binary :=
  pack (clockField bits) (fixedFramedStream (fun i : Fin r => coordinatesItem i) bits++block (coordinatesXField bits))

theorem bitPolyTime_coordinatesGramInput (r : ℕ) : BitPolyTime (coordinatesGramInput r) := by
  unfold coordinatesGramInput
  have hs := (bitPolyTime_fixedFramedStream (fun i : Fin r => coordinatesItem i)
    (fun i => bitPolyTime_coordinatesItem i)).append
    (BinaryCodecMachine.bitPolyTime_block.comp bitPolyTime_coordinatesXField)
  simpa only [pack,binaryCodec,Function.comp_def] using bitPolyTime_clockField.pair hs

theorem coordinatesGramInput_as_stream (r : ℕ) (bits : Binary) :
    coordinatesGramInput r bits = pack (clockField bits)
      (BinaryFramedListFold.stream (List.ofFn
        (Fin.snoc (fun i : Fin r => coordinatesItem i bits) (coordinatesXField bits)))) := by
  rw [List.ofFn_succ_last]
  simp only [Fin.snoc_castSucc,Fin.snoc_last,coordinatesGramInput,fixedFramedStream,
    BinaryFramedListFold.stream,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil]

theorem gramRawFamily_fixedStream (d r : ℕ) (clock : Binary) (f : Fin r → Binary) :
    gramRawFamily d r (pack clock (BinaryFramedListFold.stream (List.ofFn f))) =
      fun i => rawMatrix d (f i) := by
  funext i
  simp only [gramRawFamily,gramItem,secondPayload_pack,BinaryFramedArray.readStream_encoded,
    List.getElem?_ofFn,i.isLt,↓reduceDIte,Option.getD_some]

theorem gramRawFamily_coordinatesGramInput (d r : ℕ) (bits : Binary) :
    gramRawFamily d (r+1) (coordinatesGramInput r bits) =
      Fin.snoc (coordinatesRawFamily d r bits) (rawMatrix d (coordinatesXField bits)) := by
  rw [coordinatesGramInput_as_stream,gramRawFamily_fixedStream]
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Fin.snoc_last]
  · simp only [Fin.snoc_castSucc,coordinatesRawFamily]

def traceColumnEntryOutput (d r : ℕ) (i j : Fin r) : Binary → Binary :=
  if j.val=0 then gramEntryOutput d (r+1) i.castSucc (Fin.last r) ∘ coordinatesGramInput r
  else fun _ => pairCodec.put 0

theorem bitPolyTime_traceColumnEntryOutput (d r : ℕ) (i j : Fin r) :
    BitPolyTime (traceColumnEntryOutput d r i j) := by
  unfold traceColumnEntryOutput
  split_ifs
  · exact (bitPolyTime_gramEntryOutput d (r+1) i.castSucc (Fin.last r)).comp
      (bitPolyTime_coordinatesGramInput r)
  · exact bitPolyTime_const _

theorem traceColumnEntryOutput_formula (d r : ℕ) (i j : Fin r) (bits : Binary) :
    traceColumnEntryOutput d r i j bits = pairCodec.put
      (traceColumnData (coordinatesRawFamily d r bits) (rawMatrix d (coordinatesXField bits))
        (clockField bits).length i j) := by
  by_cases h : j.val=0
  · simp only [traceColumnEntryOutput,h,ite_true,Function.comp_apply,gramEntryOutput_formula,
      gramRawFamily_coordinatesGramInput,traceColumnData]
    simp only [coordinatesGramInput,firstPayload_pack]
  · simp only [traceColumnEntryOutput,h,ite_false,traceColumnData]

def traceColumnOutput (d r : ℕ) : Binary → Binary := matrixAssemble r (traceColumnEntryOutput d r)

theorem bitPolyTime_traceColumnOutput (d r : ℕ) : BitPolyTime (traceColumnOutput d r) :=
  bitPolyTime_matrixAssemble r _ (fun i j => bitPolyTime_traceColumnEntryOutput d r i j)

theorem traceColumnOutput_formula (d r : ℕ) (bits : Binary) :
    traceColumnOutput d r bits = (matrixCodec r).put
      (traceColumnData (coordinatesRawFamily d r bits) (rawMatrix d (coordinatesXField bits)) (clockField bits).length) :=
  matrixAssemble_formula r _ bits _ (fun i j => traceColumnEntryOutput_formula d r i j bits)

def coordinatesOutput (d r : ℕ) (bits : Binary) : Binary :=
  multiplyOutput r (request (clockField bits) (leftField bits) (traceColumnOutput d r bits))

theorem bitPolyTime_coordinatesOutput (d r : ℕ) : BitPolyTime (coordinatesOutput d r) := by
  unfold coordinatesOutput
  simpa only [request,pack,binaryCodec,Function.comp_def] using (bitPolyTime_multiplyOutput r).comp
    (bitPolyTime_clockField.pair (bitPolyTime_leftField.pair (bitPolyTime_traceColumnOutput d r)))

theorem coordinatesOutput_formula (d r : ℕ) (bits : Binary) :
    coordinatesOutput d r bits = (matrixCodec r).put
      (coordinatesData (rawMatrix r (leftField bits)) (coordinatesRawFamily d r bits)
        (rawMatrix d (coordinatesXField bits)) (clockField bits).length) := by
  simp only [coordinatesOutput,multiplyOutput_formula,request,clockField,leftField,rightField,
    firstPayload_pack,secondPayload_pack,traceColumnOutput_formula,rawMatrix_put,coordinatesData]

def coordinatesRequest {d r : ℕ} (clock : Binary) (Γ : Data r) (E : Fin r → Data d) (X : Data d) : Binary :=
  request clock ((matrixCodec r).put Γ)
    (pack (BinaryFramedListFold.stream (List.ofFn (fun i => (matrixCodec d).put (E i)))) ((matrixCodec d).put X))

theorem coordinatesRawFamily_on_encoded {d r : ℕ} (clock : Binary) (Γ : Data r)
    (E : Fin r → Data d) (X : Data d) :
    coordinatesRawFamily d r (coordinatesRequest clock Γ E X) = E := by
  have hi : coordinatesFamilyInput (coordinatesRequest clock Γ E X) = gramRequest clock E := by
    simp only [coordinatesFamilyInput,coordinatesFamilyField,coordinatesRequest,request,
      clockField,rightField,firstPayload_pack,secondPayload_pack,gramRequest]
  unfold coordinatesRawFamily coordinatesItem
  simp only [Function.comp_apply,hi]
  exact gramRawFamily_on_encoded E clock

theorem coordinatesOutput_on_encoded {d r : ℕ} (clock : Binary) (Γ : Data r)
    (E : Fin r → Data d) (X : Data d) :
    coordinatesOutput d r (coordinatesRequest clock Γ E X) =
      (matrixCodec r).put (coordinatesData Γ E X clock.length) := by
  rw [coordinatesOutput_formula,coordinatesRawFamily_on_encoded]
  simp only [coordinatesRequest,coordinatesXField,request,clockField,leftField,rightField,
    firstPayload_pack,secondPayload_pack,rawMatrix_put]

theorem coordinatesOutput_decodes {d r : ℕ} (clock : Binary) (Γ : Data r)
    (E : Fin r → Data d) (X : Data d) :
    (matrixCodec r).decode (coordinatesOutput d r (coordinatesRequest clock Γ E X)) =
      some (coordinatesData Γ E X clock.length) := by
  rw [coordinatesOutput_on_encoded]
  exact (matrixCodec r).decode_put _

/-- The right-hand side is the literal real trace column in the first
matrix column, with all remaining columns equal to zero. -/
def traceColumnTarget {d r : ℕ} (E : Fin r → Data d) (X : Data d) (m : ℕ) :
    Matrix (Fin r) (Fin r) ℂ :=
  fun i j => if j.val=0 then ((Matrix.trace ((matrixValue (E i) m).conjTranspose*matrixValue X m)).re:ℂ) else 0

def coordinatesTarget {d r : ℕ} (Γ : Data r) (E : Fin r → Data d) (X : Data d) (m : ℕ) :
    Matrix (Fin r) (Fin r) ℂ := matrixValue Γ m*traceColumnTarget E X m

theorem traceColumnData_entry_error {d r : ℕ} (E : Fin r → Data d) (X : Data d) (m : ℕ) (i j : Fin r) :
    ‖matrixValue (traceColumnData E X m) m i j-traceColumnTarget E X m i j‖ ≤ 2*(d:ℝ)^2/(2:ℝ)^m := by
  by_cases h : j.val=0
  · simpa only [traceColumnData,traceColumnTarget,h,ite_true,matrixValue,gramTarget,
      Fin.snoc_castSucc,Fin.snoc_last] using
        gramData_entry_error (Fin.snoc E X) m i.castSucc (Fin.last r)
  · simp only [matrixValue,traceColumnData,traceColumnTarget,h,ite_false,value_zero,sub_self,norm_zero]
    positivity

theorem traceColumnData_operator_error {d r : ℕ} (E : Fin r → Data d) (X : Data d) (m : ℕ) :
    NativeLocalMatrixLog.operatorNorm (matrixValue (traceColumnData E X m) m-traceColumnTarget E X m) ≤
      2*(r:ℝ)^2*(d:ℝ)^2/(2:ℝ)^m := by
  have h := NativeFixedMatrixEntryError.operatorNorm_sub_le_of_fin_entries r
    (matrixValue (traceColumnData E X m) m) (traceColumnTarget E X m) (2*(d:ℝ)^2/(2:ℝ)^m)
    (traceColumnData_entry_error E X m)
  apply h.trans_eq
  ring

theorem coordinatesData_operator_error {d r : ℕ} (Γ : Data r) (E : Fin r → Data d) (X : Data d) (m : ℕ) :
    NativeLocalMatrixLog.operatorNorm (matrixValue (coordinatesData Γ E X m) m-coordinatesTarget Γ E X m) ≤
      2*(r:ℝ)^3/(2:ℝ)^m+
        NativeLocalMatrixLog.operatorNorm (matrixValue Γ m)*(2*(r:ℝ)^2*(d:ℝ)^2/(2:ℝ)^m) := by
  have hr := multiplyData_operator_error Γ (traceColumnData E X m) m
  have hc := traceColumnData_operator_error E X m
  change ‖matrixValue (traceColumnData E X m) m-traceColumnTarget E X m‖ ≤ _ at hc
  have hm : ‖matrixValue Γ m*matrixValue (traceColumnData E X m) m-
      matrixValue Γ m*traceColumnTarget E X m‖ ≤
        ‖matrixValue Γ m‖*(2*(r:ℝ)^2*(d:ℝ)^2/(2:ℝ)^m) := by
    rw [← mul_sub]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hc (norm_nonneg _))
  change ‖matrixValue (coordinatesData Γ E X m) m-coordinatesTarget Γ E X m‖ ≤ _
  apply (norm_sub_le_norm_sub_add_norm_sub _
    (matrixValue Γ m*matrixValue (traceColumnData E X m) m) _).trans
  exact add_le_add hr hm

theorem coordinatesTarget_apply {d r : ℕ} (Γ : Data r) (E : Fin r → Data d) (X : Data d)
    (m : ℕ) (i j : Fin r) : coordinatesTarget Γ E X m i j =
      if j.val=0 then ∑ k, matrixValue Γ m i k*
        ((Matrix.trace ((matrixValue (E k) m).conjTranspose*matrixValue X m)).re:ℂ) else 0 := by
  by_cases h : j.val=0 <;> simp only [coordinatesTarget,Matrix.mul_apply,traceColumnTarget,h,
    ite_true,ite_false,mul_zero,Finset.sum_const_zero]

end
end AdditiveDichotomyRebuild.BinaryFixedComplexMatrix
