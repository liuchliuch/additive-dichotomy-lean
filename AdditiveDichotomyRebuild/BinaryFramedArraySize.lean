import AdditiveDichotomyRebuild.BinaryFramedArrayCore

/-! Internal size bounds for every raw array-scanner state. The countdown
and replacement are physically stored; their values never bound the clock. -/
namespace AdditiveDichotomyRebuild.BinaryFramedArray

open ComputationalBitModel Computability BinaryBlockDecoderMachine BinarySecondBlockDecoder
open BinaryNativeApplicationParser (skipBlocks skipBlocks_length_le_sub)

theorem fields_length_le (bits : Binary) :
    (countdown bits).length ≤ bits.length ∧ (replacement bits).length ≤ bits.length ∧
    (accumulator bits).length ≤ bits.length ∧ (remaining bits).length ≤ bits.length := by
  have hs : (skipBlocks 2 bits).length ≤ bits.length := (skipBlocks_length_le_sub 2 bits).trans (Nat.sub_le _ _)
  exact ⟨BinaryNaturalPower.firstPayload_length_le bits,
    BinaryNaturalPower.secondPayload_length_le bits,
    (BinaryNaturalPower.firstPayload_length_le _).trans hs,
    (BinaryNaturalPower.secondPayload_length_le _).trans hs⟩

theorem decrement_length (bits : Binary) : (decrement bits).length ≤ bits.length + 1 := by
  rw [decrement_formula]
  exact (BinaryNaturalDivision.encodeNat_length_mono (Nat.sub_le _ _)).trans
    (BinaryNaturalPower.encode_decode_length bits)

theorem countdown_step_length (write : Bool) (bits : Binary) :
    (countdown (step write bits)).length ≤ (countdown bits).length + 1 := by
  unfold step
  split_ifs <;> rw [countdown_state]
  · omega
  · exact decrement_length _

@[simp] theorem replacement_step (write : Bool) (bits : Binary) :
    replacement (step write bits) = replacement bits := by
  unfold step
  split_ifs <;> rw [replacement_state]

theorem remaining_step_length (write : Bool) (bits : Binary) :
    (remaining (step write bits)).length ≤ (remaining bits).length := by
  unfold step
  split_ifs <;> rw [remaining_state]
  · simp
  · exact BinaryNaturalPower.afterFirstBlock_length_le _

theorem nextAccumulator_length (write : Bool) (bits : Binary) :
    (nextAccumulator write bits).length ≤ (accumulator bits).length +
      2 * (replacement bits).length + 2 * (remaining bits).length + 1 := by
  have hi := BinaryNaturalPower.firstPayload_length_le (remaining bits)
  cases write
  · simp only [nextAccumulator, Bool.false_eq_true, ite_false]
    split_ifs <;> omega
  · simp only [nextAccumulator, ite_true]
    split_ifs <;> simp only [List.length_append, length_block] <;> omega

theorem accumulator_step_length (write : Bool) (bits : Binary) :
    (accumulator (step write bits)).length ≤ (accumulator bits).length +
      2 * (replacement bits).length + 2 * (remaining bits).length + 1 := by
  unfold step
  split_ifs <;> rw [accumulator_state]
  · omega
  · exact nextAccumulator_length write bits

theorem iterate_fields (write : Bool) (bits : Binary) (count : ℕ) :
    (countdown ((step write)^[count] bits)).length ≤ (countdown bits).length + count ∧
    replacement ((step write)^[count] bits) = replacement bits ∧
    (remaining ((step write)^[count] bits)).length ≤ (remaining bits).length ∧
    (accumulator ((step write)^[count] bits)).length ≤ (accumulator bits).length +
      count * (2 * (replacement bits).length + 2 * (remaining bits).length + 1) := by
  induction count with
  | zero => simp
  | succ count ih =>
      rw [Function.iterate_succ_apply']
      have hc := countdown_step_length write ((step write)^[count] bits)
      have hs := remaining_step_length write ((step write)^[count] bits)
      have ha := accumulator_step_length write ((step write)^[count] bits)
      rw [ih.2.1] at ha
      refine ⟨by omega, (replacement_step write _).trans ih.2.1, hs.trans ih.2.2.1, ?_⟩
      nlinarith [ih.2.2.1, ih.2.2.2]

theorem step_length (write : Bool) (bits : Binary) :
    (step write bits).length = 2 * ((countdown (step write bits)).length +
      (replacement (step write bits)).length + (accumulator (step write bits)).length +
      (remaining (step write bits)).length) + 4 := by
  unfold step
  split_ifs <;> simp only [state_length, countdown_state, replacement_state, accumulator_state, remaining_state]

theorem iterate_length (write : Bool) (bits : Binary) (count : ℕ) :
    ((step write)^[count] bits).length ≤
      8 * bits.length + 8 * count * bits.length + 4 * count + 4 := by
  cases count with
  | zero => simp; omega
  | succ count =>
      have hi := iterate_fields write bits (count + 1)
      have hf := fields_length_le bits
      have hm := Nat.mul_le_mul_left (count + 1)
        (show 2 * (replacement bits).length + 2 * (remaining bits).length + 1 ≤ 4 * bits.length + 1 by omega)
      rw [Function.iterate_succ_apply', step_length]
      rw [Function.iterate_succ_apply'] at hi
      rw [hi.2.1]
      nlinarith [hi.1, hi.2.2.1, hi.2.2.2]

noncomputable def sizePolynomial : Polynomial ℕ := 8 * Polynomial.X ^ 2 + 12 * Polynomial.X + 4

theorem intermediateSize (write : Bool) : PolynomialIntermediateSize (step write) sizePolynomial := by
  intro bits count stage hstage
  have hl := iterate_length write bits stage
  have hp : stage * bits.length ≤ (bits.length + count) * (bits.length + count) :=
    Nat.mul_le_mul (by omega) (by omega)
  simp only [sizePolynomial, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_ofNat, Polynomial.eval_X]
  nlinarith

theorem bitPolyTime_scan (write : Bool) : BitPolyTime (unaryIteration (step write)) :=
  (bitPolyTime_step write).unaryIteration sizePolynomial (intermediateSize write)

end AdditiveDichotomyRebuild.BinaryFramedArray
