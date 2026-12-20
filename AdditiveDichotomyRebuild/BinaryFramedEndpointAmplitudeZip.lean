import AdditiveDichotomyRebuild.BinaryFramedEndpointAmplitudeData

/-! Physical two-word scanning and fixed four-word substitution.  The
loop consumes one bit of each word per physically counted input bit. -/
namespace AdditiveDichotomyRebuild.BinaryFramedEndpointAmplitude
open ComputationalBitModel BinaryBlockDecoderMachine BinarySecondBlockDecoder
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)
open BinaryNaturalDivision (bitPolyTime_const bitPolyTime_tail)
open BinaryFramedArray
noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

def fourWords (a b c d : Binary) : Binary := pack a (pack b (pack c d))

def word00 (table : Binary) : Binary := firstPayload table
def word01 (table : Binary) : Binary := firstPayload (secondPayload table)
def word10 (table : Binary) : Binary := firstPayload (secondPayload (secondPayload table))
def word11 (table : Binary) : Binary := secondPayload (secondPayload (secondPayload table))

def selectWord (table : Binary) (x z : Bool) : Binary :=
  if x then (if z then word11 table else word10 table)
  else (if z then word01 table else word00 table)

theorem selectWord_fourWords (a b c d : Binary) (x z : Bool) :
    selectWord (fourWords a b c d) x z = if x then (if z then d else c) else (if z then b else a) := by
  cases x <;> cases z <;> simp [selectWord,fourWords,word00,word01,word10,word11]

theorem selectWord_length (table : Binary) (x z : Bool) :
    (selectWord table x z).length ≤ table.length := by
  have h1 := BinaryNaturalPower.firstPayload_length_le
  have h2 := BinaryNaturalPower.secondPayload_length_le
  cases x <;> cases z <;> dsimp [selectWord,word00,word01,word10,word11]
  · exact h1 _
  · exact (h1 _).trans (h2 _)
  · exact (h1 _).trans ((h2 _).trans (h2 _))
  · exact (h2 _).trans ((h2 _).trans (h2 _))

def selectedWord (bits : Binary) : Binary :=
  selectWord (countdown bits) ((remaining bits).head?.getD false)
    ((replacement bits).head?.getD false)

theorem bitPolyTime_selectedWord : BitPolyTime selectedWord := by
  have hx := (BinaryConditionalMachine.HeadTest.bitPolyTime_output (fun b => b.getD false)).comp
    bitPolyTime_remaining
  have hz := (BinaryConditionalMachine.HeadTest.bitPolyTime_output (fun b => b.getD false)).comp
    bitPolyTime_replacement
  have h00 := bitPolyTime_firstPayload.comp bitPolyTime_countdown
  have h01 := bitPolyTime_firstPayload.comp (bitPolyTime_secondPayload.comp bitPolyTime_countdown)
  have h10 := bitPolyTime_firstPayload.comp
    (bitPolyTime_secondPayload.comp (bitPolyTime_secondPayload.comp bitPolyTime_countdown))
  have h11 := bitPolyTime_secondPayload.comp
    (bitPolyTime_secondPayload.comp (bitPolyTime_secondPayload.comp bitPolyTime_countdown))
  unfold selectedWord selectWord word00 word01 word10 word11
  simpa only [Function.comp_def] using
    hx.cond (hz.cond h11 h10) (hz.cond h01 h00)

def zipStep (bits : Binary) : Binary :=
  state (countdown bits) (replacement bits).tail
    (accumulator bits ++ selectedWord bits) (remaining bits).tail

theorem bitPolyTime_zipStep : BitPolyTime zipStep :=
  bitPolyTime_state bitPolyTime_countdown
    (bitPolyTime_tail.comp bitPolyTime_replacement)
    (bitPolyTime_accumulator.append bitPolyTime_selectedWord)
    (bitPolyTime_tail.comp bitPolyTime_remaining)

theorem zipStep_fields (bits : Binary) :
    countdown (zipStep bits) = countdown bits ∧
      (replacement (zipStep bits)).length ≤ (replacement bits).length ∧
      (remaining (zipStep bits)).length ≤ (remaining bits).length ∧
      (accumulator (zipStep bits)).length ≤ (accumulator bits).length + (countdown bits).length := by
  simp only [zipStep,countdown_state,replacement_state,remaining_state,accumulator_state,
    List.length_append]
  exact ⟨trivial,(by simp only [List.length_tail]; omega),(by simp only [List.length_tail]; omega),
    Nat.add_le_add_left (selectWord_length _ _ _) _⟩

theorem zipIterate_fields (bits : Binary) (k : ℕ) :
    countdown (zipStep^[k] bits) = countdown bits ∧
      (replacement (zipStep^[k] bits)).length ≤ (replacement bits).length ∧
      (remaining (zipStep^[k] bits)).length ≤ (remaining bits).length ∧
      (accumulator (zipStep^[k] bits)).length ≤ (accumulator bits).length + k*(countdown bits).length := by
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
        2*((countdown (zipStep^[k+1] bits)).length +
          (replacement (zipStep^[k+1] bits)).length +
          (accumulator (zipStep^[k+1] bits)).length +
          (remaining (zipStep^[k+1] bits)).length)+4 := by
      rw [Function.iterate_succ_apply',zipStep,state_length]
      simp only [countdown_state,replacement_state,accumulator_state,remaining_state]
    rw [he,hi.1]
    have hm := Nat.mul_le_mul_left (k+1) hf.1
    nlinarith [hi.2.1,hi.2.2.1,hi.2.2.2]

theorem zipIntermediateSize : PolynomialIntermediateSize zipStep
    (2*Polynomial.X^2+8*Polynomial.X+4) := by
  intro bits count stage _
  have h := zipIterate_length bits stage
  have hm := Nat.mul_le_mul (show stage ≤ bits.length+count by omega)
    (show bits.length ≤ bits.length+count by omega)
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_X,Polynomial.eval_ofNat]
  nlinarith

theorem bitPolyTime_zipLoop : BitPolyTime (unaryIteration zipStep) :=
  bitPolyTime_zipStep.unaryIteration _ zipIntermediateSize

def zipWords (table x z : Binary) : Binary :=
  accumulator (unaryIteration zipStep
    (pack (state table z [] x) (BinaryUnaryLengthMachine.lengthClock x)))

theorem zipStep_state (table z acc x : Binary) :
    zipStep (state table z acc x) =
      state table z.tail (acc ++ selectWord table (x.head?.getD false) (z.head?.getD false)) x.tail := by
  simp [zipStep,selectedWord]

theorem zipLoop_formula (table x z acc : Binary) (hz : z.length = x.length) :
    zipStep^[x.length] (state table z acc x) =
      state table [] (acc ++ (x.zipWith (selectWord table) z).flatten) [] := by
  induction x generalizing z acc with
  | nil => have : z = [] := List.length_eq_zero_iff.mp hz; subst z; simp
  | cons b xs ih =>
    cases z with
    | nil => simp at hz
    | cons c zs =>
      rw [List.length_cons,Function.iterate_succ_apply,zipStep_state]
      simp only [List.tail_cons,List.head?_cons,Option.getD_some]
      rw [ih zs _ (by simpa using hz)]
      simp [List.append_assoc]

theorem zipWords_formula (table x z : Binary) (hz : z.length = x.length) :
    zipWords table x z = (x.zipWith (selectWord table) z).flatten := by
  simp only [zipWords,unaryIteration,firstPayload_pack,secondPayload_pack,
    BinaryUnaryLengthMachine.lengthClock_length,zipLoop_formula _ _ _ _ hz,
    accumulator_state,List.nil_append]

end
end AdditiveDichotomyRebuild.BinaryFramedEndpointAmplitude
