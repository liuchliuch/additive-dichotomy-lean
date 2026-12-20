import AdditiveDichotomyRebuild.BinaryPauliEndpointAmplitudeData
import AdditiveDichotomyRebuild.BinaryFramedEndpointAmplitudeZip

/-! Physical scanning of one endpoint bit and two Pauli-label bits. The
fixed eight-word table is selected with actual finite Boolean branches;
the existing four-word selection machine is reused for each label. -/
namespace AdditiveDichotomyRebuild.BinaryPauliEndpointAmplitude
open ComputationalBitModel BinaryBlockDecoderMachine BinarySecondBlockDecoder
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)
open BinaryNaturalDivision (bitPolyTime_const bitPolyTime_tail)
open BinaryFramedArray
open BinaryFramedEndpointAmplitude (fourWords selectWord selectWord_length)
noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

def localCode (j : Fin 4) : Binary := [decide (2 ≤ j.val),decide (j.val % 2 = 1)]
def labelWords (js : List (Fin 4)) : Binary := (js.map localCode).flatten
def tupleCode {n : ℕ} (p : PauliSamplingCoordinates.Label n) : Binary :=
  (List.ofFn (fun i => localCode (p i))).flatten

def selectTable (table : Binary) (x : Bool) : Binary := if x then secondPayload table else firstPayload table
def selectLabel (table : Binary) (x : Bool) (j : Fin 4) : Binary :=
  selectWord (selectTable table x) (decide (2 ≤ j.val)) (decide (j.val % 2 = 1))

theorem selectTable_length (table : Binary) (x : Bool) :
    (selectTable table x).length ≤ table.length := by
  cases x
  · exact BinaryNaturalPower.firstPayload_length_le table
  · exact BinaryNaturalPower.secondPayload_length_le table

def chosenTable (bits : Binary) : Binary :=
  selectTable (countdown bits) ((remaining bits).head?.getD false)

theorem bitPolyTime_chosenTable : BitPolyTime chosenTable := by
  have hx := (BinaryConditionalMachine.HeadTest.bitPolyTime_output (fun b => b.getD false)).comp
    bitPolyTime_remaining
  unfold chosenTable selectTable
  simpa only [Function.comp_def] using hx.cond
    (bitPolyTime_secondPayload.comp bitPolyTime_countdown)
    (bitPolyTime_firstPayload.comp bitPolyTime_countdown)

def selectedWord (bits : Binary) : Binary :=
  BinaryFramedEndpointAmplitude.selectedWord
    (state (chosenTable bits) (replacement bits).tail [] (replacement bits))

theorem selectedWord_formula (bits : Binary) :
    selectedWord bits = selectWord (chosenTable bits)
      ((replacement bits).head?.getD false) ((replacement bits).tail.head?.getD false) := by
  simp only [selectedWord,BinaryFramedEndpointAmplitude.selectedWord,
    countdown_state,replacement_state,remaining_state]

theorem bitPolyTime_selectedWord : BitPolyTime selectedWord := by
  have hi := bitPolyTime_state bitPolyTime_chosenTable
    (bitPolyTime_tail.comp bitPolyTime_replacement) (bitPolyTime_const []) bitPolyTime_replacement
  unfold selectedWord
  simpa only [Function.comp_def] using BinaryFramedEndpointAmplitude.bitPolyTime_selectedWord.comp hi

theorem selectedWord_length (bits : Binary) : (selectedWord bits).length ≤ (countdown bits).length := by
  rw [selectedWord_formula]
  exact (selectWord_length _ _ _).trans (selectTable_length _ _)

def zipStep (bits : Binary) : Binary :=
  state (countdown bits) (replacement bits).tail.tail
    (accumulator bits ++ selectedWord bits) (remaining bits).tail

theorem bitPolyTime_zipStep : BitPolyTime zipStep :=
  bitPolyTime_state bitPolyTime_countdown
    (bitPolyTime_tail.comp (bitPolyTime_tail.comp bitPolyTime_replacement))
    (bitPolyTime_accumulator.append bitPolyTime_selectedWord)
    (bitPolyTime_tail.comp bitPolyTime_remaining)

theorem zipStep_fields (bits : Binary) :
    countdown (zipStep bits) = countdown bits ∧
      (replacement (zipStep bits)).length ≤ (replacement bits).length ∧
      (remaining (zipStep bits)).length ≤ (remaining bits).length ∧
      (accumulator (zipStep bits)).length ≤ (accumulator bits).length+(countdown bits).length := by
  simp only [zipStep,countdown_state,replacement_state,remaining_state,accumulator_state,List.length_append]
  exact ⟨trivial,(by simp only [List.length_tail]; omega),(by simp only [List.length_tail]; omega),
    Nat.add_le_add_left (selectedWord_length bits) _⟩

theorem zipIterate_fields (bits : Binary) (k : ℕ) :
    countdown (zipStep^[k] bits) = countdown bits ∧
      (replacement (zipStep^[k] bits)).length ≤ (replacement bits).length ∧
      (remaining (zipStep^[k] bits)).length ≤ (remaining bits).length ∧
      (accumulator (zipStep^[k] bits)).length ≤ (accumulator bits).length+k*(countdown bits).length := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hs := zipStep_fields (zipStep^[k] bits)
    rw [ih.1] at hs
    refine ⟨hs.1,hs.2.1.trans ih.2.1,hs.2.2.1.trans ih.2.2.1,?_⟩
    nlinarith [hs.2.2.2,ih.2.2.2]

theorem zipIterate_length (bits : Binary) (k : ℕ) :
    (zipStep^[k] bits).length ≤ 8*bits.length+2*k*bits.length+4 := by
  cases k with
  | zero => simp; omega
  | succ k =>
    have hi := zipIterate_fields bits (k+1)
    have hf := BinaryFramedArray.fields_length_le bits
    have he : (zipStep^[k+1] bits).length =
        2*((countdown (zipStep^[k+1] bits)).length+
          (replacement (zipStep^[k+1] bits)).length+
          (accumulator (zipStep^[k+1] bits)).length+
          (remaining (zipStep^[k+1] bits)).length)+4 := by
      rw [Function.iterate_succ_apply',zipStep,state_length]
      simp only [countdown_state,replacement_state,accumulator_state,remaining_state]
    rw [he,hi.1]
    have hm := Nat.mul_le_mul_left (k+1) hf.1
    nlinarith [hi.2.1,hi.2.2.1,hi.2.2.2]

theorem zipIntermediateSize : PolynomialIntermediateSize zipStep
    (2*Polynomial.X^2+8*Polynomial.X+4) := by
  intro bits count stage hs
  have h := zipIterate_length bits stage
  have hm := Nat.mul_le_mul (show stage ≤ bits.length+count by omega)
    (show bits.length ≤ bits.length+count by omega)
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_X,Polynomial.eval_ofNat]
  nlinarith

theorem bitPolyTime_zipLoop : BitPolyTime (unaryIteration zipStep) :=
  bitPolyTime_zipStep.unaryIteration _ zipIntermediateSize

def zipWords (table x p : Binary) : Binary :=
  accumulator (unaryIteration zipStep
    (pack (state table p [] x) (BinaryUnaryLengthMachine.lengthClock x)))

theorem zipStep_state (table rest acc xs : Binary) (b : Bool) (j : Fin 4) :
    zipStep (state table (localCode j ++ rest) acc (b::xs)) =
      state table rest (acc ++ selectLabel table b j) xs := by
  simp only [zipStep,selectedWord_formula,chosenTable,countdown_state,replacement_state,
    accumulator_state,remaining_state,localCode,List.cons_append,List.nil_append,
    List.head?_cons,Option.getD_some,List.tail_cons,selectLabel]

theorem zipLoop_formula (table x acc : Binary) (js : List (Fin 4)) (hj : js.length = x.length) :
    zipStep^[x.length] (state table (labelWords js) acc x) =
      state table [] (acc ++ (x.zipWith (selectLabel table) js).flatten) [] := by
  induction x generalizing js acc with
  | nil => have : js=[] := List.length_eq_zero_iff.mp hj; subst js; simp [labelWords]
  | cons b xs ih =>
    cases js with
    | nil => simp at hj
    | cons j js =>
      change zipStep^[(b::xs).length] (state table (localCode j ++ labelWords js) acc (b::xs)) = _
      rw [List.length_cons,Function.iterate_succ_apply,zipStep_state,
        ih _ js (by simpa using hj)]
      simp only [List.zipWith_cons_cons,List.flatten_cons,List.append_assoc]

theorem zipWords_formula (table x : Binary) (js : List (Fin 4)) (hj : js.length = x.length) :
    zipWords table x (labelWords js) = (x.zipWith (selectLabel table) js).flatten := by
  simp only [zipWords,unaryIteration,firstPayload_pack,secondPayload_pack,
    BinaryUnaryLengthMachine.lengthClock_length,zipLoop_formula _ _ _ _ hj,
    accumulator_state,List.nil_append]

end
end AdditiveDichotomyRebuild.BinaryPauliEndpointAmplitude
