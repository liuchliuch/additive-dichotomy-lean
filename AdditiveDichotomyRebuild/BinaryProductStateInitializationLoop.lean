import AdditiveDichotomyRebuild.BinaryFramedArray

/-! Physical-bit substitution by two supplied fixed words. The four-block
transport state stores the zero word, one word, accumulated framed output,
and unread raw bits. No decoded integer supplies an iteration count. -/
namespace AdditiveDichotomyRebuild.BinaryProductStateInitialization

open ComputationalBitModel BinaryBlockDecoderMachine BinarySecondBlockDecoder
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)
open BinaryNaturalDivision (bitPolyTime_const bitPolyTime_tail)

def selected (bits : Binary) : Binary :=
  if (BinaryFramedArray.remaining bits).head?.getD false then BinaryFramedArray.replacement bits else BinaryFramedArray.countdown bits

theorem bitPolyTime_selected : BitPolyTime selected := by
  have hp := (BinaryConditionalMachine.HeadTest.bitPolyTime_output (fun b => b.getD false)).comp
    BinaryFramedArray.bitPolyTime_remaining
  unfold selected
  simpa only [Function.comp_def] using hp.cond BinaryFramedArray.bitPolyTime_replacement BinaryFramedArray.bitPolyTime_countdown

def mapStep (bits : Binary) : Binary :=
  if BinaryFramedArray.remaining bits = [] then BinaryFramedArray.state (BinaryFramedArray.countdown bits) (BinaryFramedArray.replacement bits) (BinaryFramedArray.accumulator bits) []
  else BinaryFramedArray.state (BinaryFramedArray.countdown bits) (BinaryFramedArray.replacement bits)
    (BinaryFramedArray.accumulator bits ++ block (selected bits)) (BinaryFramedArray.remaining bits).tail

theorem bitPolyTime_mapStep : BitPolyTime mapStep := by
  have hp := BinaryConditionalMachine.bitPolyTime_eq_nil.comp BinaryFramedArray.bitPolyTime_remaining
  have hh := BinaryFramedArray.bitPolyTime_state BinaryFramedArray.bitPolyTime_countdown BinaryFramedArray.bitPolyTime_replacement
    BinaryFramedArray.bitPolyTime_accumulator (bitPolyTime_const [])
  have hr := BinaryFramedArray.bitPolyTime_state BinaryFramedArray.bitPolyTime_countdown BinaryFramedArray.bitPolyTime_replacement
    (BinaryFramedArray.bitPolyTime_accumulator.append (BinaryCodecMachine.bitPolyTime_block.comp bitPolyTime_selected))
    (bitPolyTime_tail.comp BinaryFramedArray.bitPolyTime_remaining)
  unfold mapStep
  simpa only [Function.comp_def] using hp.ite hh hr

theorem mapStep_fields (bits : Binary) :
    BinaryFramedArray.countdown (mapStep bits) = BinaryFramedArray.countdown bits ∧
    BinaryFramedArray.replacement (mapStep bits) = BinaryFramedArray.replacement bits ∧
    (BinaryFramedArray.remaining (mapStep bits)).length ≤ (BinaryFramedArray.remaining bits).length ∧
    (BinaryFramedArray.accumulator (mapStep bits)).length ≤ (BinaryFramedArray.accumulator bits).length +
      2 * (BinaryFramedArray.countdown bits).length + 2 * (BinaryFramedArray.replacement bits).length + 1 := by
  unfold mapStep
  split_ifs
  · simp only [BinaryFramedArray.countdown_state, BinaryFramedArray.replacement_state, BinaryFramedArray.remaining_state, BinaryFramedArray.accumulator_state,
      List.length_nil, true_and]
    constructor <;> omega
  · simp only [BinaryFramedArray.countdown_state, BinaryFramedArray.replacement_state, BinaryFramedArray.remaining_state, BinaryFramedArray.accumulator_state,
      List.length_tail, List.length_append, length_block, true_and]
    constructor
    · omega
    · unfold selected
      split_ifs <;> omega

theorem mapIterate_fields (bits : Binary) (count : ℕ) :
    BinaryFramedArray.countdown (mapStep^[count] bits) = BinaryFramedArray.countdown bits ∧
    BinaryFramedArray.replacement (mapStep^[count] bits) = BinaryFramedArray.replacement bits ∧
    (BinaryFramedArray.remaining (mapStep^[count] bits)).length ≤ (BinaryFramedArray.remaining bits).length ∧
    (BinaryFramedArray.accumulator (mapStep^[count] bits)).length ≤ (BinaryFramedArray.accumulator bits).length +
      count * (2 * (BinaryFramedArray.countdown bits).length + 2 * (BinaryFramedArray.replacement bits).length + 1) := by
  induction count with
  | zero => simp
  | succ count ih =>
      rw [Function.iterate_succ_apply']
      have hs := mapStep_fields (mapStep^[count] bits)
      rw [ih.1, ih.2.1] at hs
      refine ⟨hs.1, hs.2.1, hs.2.2.1.trans ih.2.2.1, ?_⟩
      nlinarith [hs.2.2.2, ih.2.2.2]

theorem mapStep_length (bits : Binary) :
    (mapStep bits).length = 2 * ((BinaryFramedArray.countdown (mapStep bits)).length +
      (BinaryFramedArray.replacement (mapStep bits)).length + (BinaryFramedArray.accumulator (mapStep bits)).length +
      (BinaryFramedArray.remaining (mapStep bits)).length) + 4 := by
  unfold mapStep
  split_ifs <;> simp only [BinaryFramedArray.state_length, BinaryFramedArray.countdown_state, BinaryFramedArray.replacement_state,
    BinaryFramedArray.accumulator_state, BinaryFramedArray.remaining_state]

theorem mapIterate_length (bits : Binary) (count : ℕ) :
    (mapStep^[count] bits).length ≤ 8 * bits.length + 8 * count * bits.length + 2 * count + 4 := by
  cases count with
  | zero => simp; omega
  | succ count =>
      have hi := mapIterate_fields bits (count + 1)
      have hf := BinaryFramedArray.fields_length_le bits
      have hm := Nat.mul_le_mul_left (count + 1)
        (show 2 * (BinaryFramedArray.countdown bits).length + 2 * (BinaryFramedArray.replacement bits).length + 1 ≤ 4 * bits.length + 1 by omega)
      rw [Function.iterate_succ_apply', mapStep_length]
      rw [Function.iterate_succ_apply'] at hi
      rw [hi.1, hi.2.1]
      nlinarith [hi.2.2.1, hi.2.2.2]

noncomputable def mapSize : Polynomial ℕ := 8 * Polynomial.X ^ 2 + 10 * Polynomial.X + 4

theorem mapIntermediateSize : PolynomialIntermediateSize mapStep mapSize := by
  intro bits count stage hstage
  have hl := mapIterate_length bits stage
  have hp : stage * bits.length ≤ (bits.length + count) * (bits.length + count) :=
    Nat.mul_le_mul (by omega) (by omega)
  simp only [mapSize, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_ofNat, Polynomial.eval_X]
  nlinarith

theorem bitPolyTime_mapLoop : BitPolyTime (unaryIteration mapStep) :=
  bitPolyTime_mapStep.unaryIteration mapSize mapIntermediateSize

def mapped (zeroWord oneWord : Binary) (bits : Binary) : Binary :=
  bits.flatMap (fun b => block (if b then oneWord else zeroWord))

@[simp] theorem mapStep_nil (z o acc : Binary) :
    mapStep (BinaryFramedArray.state z o acc []) = BinaryFramedArray.state z o acc [] := by simp [mapStep]

@[simp] theorem mapStep_cons (z o acc : Binary) (b : Bool) (bits : Binary) :
    mapStep (BinaryFramedArray.state z o acc (b :: bits)) =
      BinaryFramedArray.state z o (acc ++ block (if b then o else z)) bits := by
  simp [mapStep, selected]

theorem mapLoop_done (z o acc bits : Binary) (count : ℕ) (hc : bits.length ≤ count) :
    mapStep^[count] (BinaryFramedArray.state z o acc bits) = BinaryFramedArray.state z o (acc ++ mapped z o bits) [] := by
  induction bits generalizing count acc with
  | nil =>
      simpa only [mapped, List.flatMap_nil, List.append_nil] using
        Function.iterate_fixed (mapStep_nil z o acc) count
  | cons b bits ih =>
      cases count with
      | zero => simp at hc
      | succ count =>
          rw [Function.iterate_succ_apply, mapStep_cons, ih _ _ (by simpa using hc)]
          simp only [mapped, List.flatMap_cons, List.append_assoc]

end AdditiveDichotomyRebuild.BinaryProductStateInitialization
