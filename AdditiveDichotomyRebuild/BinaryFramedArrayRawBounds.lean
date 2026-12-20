import AdditiveDichotomyRebuild.BinaryFramedArray

/-! Exact total-stream semantics and linear write growth on arbitrary raw
arrays. An invalid trailing block contributes one empty payload, and its
entire remainder is consumed. Normalization never enlarges the raw stream. -/
namespace AdditiveDichotomyRebuild.BinaryFramedArray

open ComputationalBitModel Computability BinaryBlockDecoderMachine BinarySecondBlockDecoder
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)
open BinaryFramedListFold (stream stream_nil stream_cons)

theorem rawTail_length_lt {bits : Binary} (h : bits ≠ []) :
    (afterFirstBlock bits).length < bits.length := by
  have ht := BinaryNativeApplicationParser.afterFirstBlock_length_le_sub_one bits
  have hp := List.length_pos_iff.mpr h
  omega

def decodedItems (bits : Binary) : List Binary :=
  if _h : bits = [] then [] else firstPayload bits :: decodedItems (afterFirstBlock bits)
termination_by bits.length
decreasing_by exact rawTail_length_lt _h

@[simp] theorem decodedItems_nil : decodedItems [] = [] := by rw [decodedItems]; rfl

theorem decodedItems_length_le (bits : Binary) : (decodedItems bits).length ≤ bits.length := by
  rw [decodedItems]
  split_ifs with h
  · simp
  · have hi := decodedItems_length_le (afterFirstBlock bits)
    have ht := rawTail_length_lt h
    simp only [List.length_cons]
    omega
termination_by bits.length
decreasing_by exact rawTail_length_lt h

theorem framed_head_tail_length_le {bits : Binary} (h : bits ≠ []) :
    (block (firstPayload bits)).length + (afterFirstBlock bits).length ≤ bits.length := by
  cases hr : readBlock bits with
  | none =>
      have hp := List.length_pos_iff.mpr h
      simp only [firstPayload, afterFirstBlock, hr, Option.map_none, Option.getD_none,
        List.length_nil, length_block]
      omega
  | some pair =>
      obtain ⟨payload, tail⟩ := pair
      have he := readBlock_eq_some_input bits payload tail hr
      simp only [firstPayload, afterFirstBlock, hr, Option.map_some, Option.getD_some]
      rw [he, List.length_append]

theorem decodedItems_stream_length_le (bits : Binary) :
    (stream (decodedItems bits)).length ≤ bits.length := by
  rw [decodedItems]
  split_ifs with h
  · simp
  · have hi := decodedItems_stream_length_le (afterFirstBlock bits)
    have ht := framed_head_tail_length_le h
    rw [stream_cons, List.length_append]
    omega
termination_by bits.length
decreasing_by exact rawTail_length_lt h

theorem decodedItems_stream (items : List Binary) : decodedItems (stream items) = items := by
  induction items with
  | nil => simp
  | cons item items ih =>
      have hn : stream (item :: items) ≠ [] := by
        intro h
        have hh := congrArg List.length h
        simp only [stream_cons, List.length_append, length_block, List.length_nil] at hh
        omega
      rw [decodedItems, dite_eq_right hn, stream_cons, firstPayload_block_append,
        afterFirstBlock_block_append, ih]

theorem step_state_raw (write : Bool) (c : ℕ) (value acc bits : Binary) (hn : bits ≠ []) :
    step write (state (encodeNat c) value acc bits) =
      state (encodeNat (c - 1)) value (updateValue write c value acc (firstPayload bits))
        (afterFirstBlock bits) := by
  simp only [step, remaining_state, hn, ite_false, countdown_state, replacement_state,
    accumulator_state, decrement_formula, decode_encodeNat, nextAccumulator, updateValue]

/-- The total parser interpretation is exactly the interpretation used by
the actual array machine, including malformed trailing data. -/
theorem scan_done_raw (write : Bool) (c : ℕ) (value acc bits : Binary)
    (count : ℕ) (hc : bits.length ≤ count) :
    (step write)^[count] (state (encodeNat c) value acc bits) =
      state (encodeNat (c - (decodedItems bits).length)) value
        (result write c value acc (decodedItems bits)) [] := by
  by_cases hn : bits = []
  · subst bits
    simpa only [decodedItems_nil, List.length_nil, Nat.sub_zero, result_nil] using
      Function.iterate_fixed (step_state_nil write (encodeNat c) value acc) count
  · cases count with
    | zero =>
        have hp := List.length_pos_iff.mpr hn
        omega
    | succ count =>
        have ht := rawTail_length_lt hn
        have hc' : (afterFirstBlock bits).length ≤ count := by omega
        have hr := scan_done_raw write (c - 1) value
          (updateValue write c value acc (firstPayload bits)) (afterFirstBlock bits) count hc'
        rw [Function.iterate_succ_apply, step_state_raw write c value acc bits hn, hr]
        have hd : decodedItems bits = firstPayload bits :: decodedItems (afterFirstBlock bits) := by
          rw [decodedItems, dite_eq_right hn]
        rw [hd, List.length_cons, result_cons]
        have hs : c - 1 - (decodedItems (afterFirstBlock bits)).length =
            c - ((decodedItems (afterFirstBlock bits)).length + 1) := by omega
        rw [hs]
termination_by bits.length
decreasing_by exact rawTail_length_lt hn

theorem readStream_pack_raw (array index : Binary) :
    readStream (pack array index) = ((decodedItems array)[decodeNat index]?).getD [] := by
  simp only [readStream, run, unaryIteration, firstPayload_pack, secondPayload_pack,
    BinaryUnaryLengthMachine.lengthClock_length, initial, Bool.false_eq_true, ite_false,
    increment_formula]
  rw [scan_done_raw false (decodeNat index + 1) [] [] array array.length le_rfl]
  simp only [accumulator_state, result, Bool.false_eq_true, ite_false, readCountdown]

theorem writeStream_pack_raw (array index value : Binary) :
    writeStream (pack array (pack index value)) =
      stream ((decodedItems array).set (decodeNat index) value) := by
  simp only [writeStream, run, unaryIteration, firstPayload_pack, secondPayload_pack,
    BinaryUnaryLengthMachine.lengthClock_length, initial, ite_true, increment_formula]
  rw [scan_done_raw true (decodeNat index + 1) value [] array array.length le_rfl]
  simp only [accumulator_state, result, ite_true, writeCountdown, List.nil_append]

/-- Every raw array write has linear growth in the original array and the
single replacement word, independently of both numeric index and count. -/
theorem writeStream_pack_raw_length (array index value : Binary) :
    (writeStream (pack array (pack index value))).length ≤ array.length + (block value).length := by
  rw [writeStream_pack_raw]
  exact (stream_set_length_le (decodedItems array) (decodeNat index) value).trans
    (Nat.add_le_add_right (decodedItems_stream_length_le array) _)

theorem payload_length_le_stream {items : List Binary} {item : Binary} (h : item ∈ items) :
    item.length ≤ (stream items).length := by
  induction items with
  | nil => simp at h
  | cons head items ih =>
      simp only [List.mem_cons] at h
      rw [stream_cons, List.length_append, length_block]
      rcases h with rfl | h
      · omega
      · have ht := ih h
        omega

theorem readStream_pack_raw_length (array index : Binary) :
    (readStream (pack array index)).length ≤ array.length := by
  rw [readStream_pack_raw]
  cases h : (decodedItems array)[decodeNat index]? with
  | none => simp
  | some item =>
      simp only [Option.getD_some]
      exact (payload_length_le_stream (List.mem_of_getElem? h)).trans (decodedItems_stream_length_le array)

theorem writeStream_normalize_request (bits : Binary) :
    writeStream bits = writeStream (pack (firstPayload bits)
      (pack (firstPayload (secondPayload bits)) (secondPayload (secondPayload bits)))) := by
  simp only [writeStream, run, initial, firstPayload_pack, secondPayload_pack, ite_true]

theorem writeStream_all_raw_length (bits : Binary) :
    (writeStream bits).length ≤ (firstPayload bits).length +
      2 * (secondPayload (secondPayload bits)).length + 1 := by
  rw [writeStream_normalize_request]
  have h := writeStream_pack_raw_length (firstPayload bits)
    (firstPayload (secondPayload bits)) (secondPayload (secondPayload bits))
  simpa only [length_block, Nat.add_assoc] using h

end AdditiveDichotomyRebuild.BinaryFramedArray
