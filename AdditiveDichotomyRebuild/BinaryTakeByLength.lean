import AdditiveDichotomyRebuild.BinaryFramedListFold

/-! A physical unary bound on arbitrary binary data. The finite machine
copies at most one bit per clock token and stutters on exhausted input.
This provides total size caps for long numerical computations. -/
namespace AdditiveDichotomyRebuild.BinaryTakeByLength

open ComputationalBitModel BinaryBlockDecoderMachine BinarySecondBlockDecoder
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)
open BinaryNaturalDivision (bitPolyTime_const bitPolyTime_tail)
set_option backward.isDefEq.respectTransparency false

def headBit (bits : Binary) : Binary := [bits.headD false]

theorem bitPolyTime_headBit : BitPolyTime headBit := by
  have h := BinaryConditionalMachine.HeadTest.bitPolyTime_output (fun h => h.getD false)
  have he : (fun bits : Binary => [bits.head?.getD false]) = headBit := by
    funext bits
    cases bits <;> rfl
  simpa only [he] using h

def takeStep (bits : Binary) : Binary :=
  if secondPayload bits = [] then pack (firstPayload bits) []
  else pack (firstPayload bits ++ headBit (secondPayload bits)) (secondPayload bits).tail

theorem bitPolyTime_takeStep : BitPolyTime takeStep := by
  unfold takeStep
  have hp := BinaryConditionalMachine.bitPolyTime_eq_nil.comp bitPolyTime_secondPayload
  have hnil := bitPolyTime_firstPayload.pair (bitPolyTime_const [])
  have hcons := (bitPolyTime_firstPayload.append
    (bitPolyTime_headBit.comp bitPolyTime_secondPayload)).pair
      (bitPolyTime_tail.comp bitPolyTime_secondPayload)
  simpa only [Function.comp_def, pack, binaryCodec] using hp.ite hnil hcons

theorem payload_sum_step (bits : Binary) :
    (firstPayload (takeStep bits)).length + (secondPayload (takeStep bits)).length =
      (firstPayload bits).length + (secondPayload bits).length := by
  unfold takeStep
  split_ifs with he
  · simp only [firstPayload_pack, secondPayload_pack, he, List.length_nil]
  · simp only [firstPayload_pack, secondPayload_pack, List.length_append, headBit,
      List.length_singleton, List.length_tail]
    have hn : 0 < (secondPayload bits).length := List.length_pos_iff.mpr he
    omega

theorem payload_sum_iterate (bits : Binary) (count : ℕ) :
    (firstPayload (takeStep^[count] bits)).length + (secondPayload (takeStep^[count] bits)).length =
      (firstPayload bits).length + (secondPayload bits).length := by
  induction count with
  | zero => rfl
  | succ count ih => rw [Function.iterate_succ_apply', payload_sum_step, ih]

theorem takeStep_length (bits : Binary) :
    (takeStep bits).length =
      2*((firstPayload bits).length + (secondPayload bits).length)+2 := by
  unfold takeStep
  split_ifs with he
  · simp only [pack, List.length_append, length_block, he, List.length_nil]
    omega
  · simp only [pack, List.length_append, length_block, headBit, List.length_singleton,
      List.length_tail]
    have hn : 0 < (secondPayload bits).length := List.length_pos_iff.mpr he
    omega

theorem takeStep_intermediateSize :
    PolynomialIntermediateSize takeStep (4*Polynomial.X+2) := by
  intro bits count stage _
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
  have ha := BinaryNaturalPower.firstPayload_length_le bits
  have hb := BinaryNaturalPower.secondPayload_length_le bits
  cases stage with
  | zero => simp; omega
  | succ stage =>
    rw [Function.iterate_succ_apply', takeStep_length, payload_sum_iterate]
    omega

theorem takeStep_iterate_pack (acc rest : Binary) (count : ℕ) :
    takeStep^[count] (pack acc rest) = pack (acc ++ rest.take count) (rest.drop count) := by
  induction count generalizing acc rest with
  | zero => simp
  | succ count ih =>
    rw [Function.iterate_succ_apply]
    cases rest with
    | nil =>
      simp only [takeStep, secondPayload_pack, ite_true, firstPayload_pack]
      simpa using ih acc []
    | cons b rest =>
      simp only [takeStep, secondPayload_pack, reduceCtorEq, ite_false,
        firstPayload_pack, headBit, List.headD_cons, List.tail_cons]
      rw [ih]
      simp only [List.take_succ_cons, List.drop_succ_cons, List.append_assoc, List.singleton_append]

def takeByLength (bits : Binary) : Binary :=
  firstPayload (unaryIteration takeStep
    (pack (pack [] (firstPayload bits)) (secondPayload bits)))

theorem bitPolyTime_takeByLength : BitPolyTime takeByLength := by
  unfold takeByLength
  have hi := ((bitPolyTime_const []).pair bitPolyTime_firstPayload).pair bitPolyTime_secondPayload
  have hl := bitPolyTime_takeStep.unaryIteration _ takeStep_intermediateSize
  simpa only [Function.comp_def, pack, binaryCodec] using bitPolyTime_firstPayload.comp (hl.comp hi)

theorem takeByLength_formula (bits : Binary) :
    takeByLength bits = (firstPayload bits).take (secondPayload bits).length := by
  simp only [takeByLength, unaryIteration, firstPayload_pack, secondPayload_pack,
    takeStep_iterate_pack, List.nil_append]

@[simp] theorem takeByLength_pack (bits clock : Binary) :
    takeByLength (pack bits clock) = bits.take clock.length := by
  simp only [takeByLength_formula, firstPayload_pack, secondPayload_pack]

theorem takeByLength_length_le (bits : Binary) :
    (takeByLength bits).length ≤ (secondPayload bits).length := by
  rw [takeByLength_formula, List.length_take]
  exact Nat.min_le_left _ _

theorem takeByLength_pack_eq (bits clock : Binary) (h : bits.length ≤ clock.length) :
    takeByLength (pack bits clock) = bits := by
  rw [takeByLength_pack, List.take_of_length_le h]

end AdditiveDichotomyRebuild.BinaryTakeByLength
