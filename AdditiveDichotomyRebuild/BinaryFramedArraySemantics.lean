import AdditiveDichotomyRebuild.BinaryFramedArrayCore

/-! Exact array semantics for the physically charged scan. Saturation at
zero prevents a second match after the designated item has been visited. -/
namespace AdditiveDichotomyRebuild.BinaryFramedArray

open ComputationalBitModel Computability BinaryBlockDecoderMachine BinarySecondBlockDecoder
open BinaryFramedListFold (stream stream_nil stream_cons)

def readCountdown : ℕ → Binary → List Binary → Binary
  | 0, acc, _ => acc
  | k + 1, acc, items => (items[k]?).getD acc

def writeCountdown : ℕ → Binary → List Binary → List Binary
  | 0, _, items => items
  | k + 1, value, items => items.set k value

theorem readCountdown_cons (c : ℕ) (acc item : Binary) (items : List Binary) :
    readCountdown c acc (item :: items) =
      readCountdown (c - 1) (if c = 1 then item else acc) items := by
  cases c with
  | zero => rfl
  | succ c => cases c <;> simp [readCountdown]

theorem writeCountdown_cons (c : ℕ) (value item : Binary) (items : List Binary) :
    writeCountdown c value (item :: items) =
      (if c = 1 then value else item) :: writeCountdown (c - 1) value items := by
  cases c with
  | zero => rfl
  | succ c => cases c <;> simp [writeCountdown]

def updateValue (write : Bool) (c : ℕ) (value acc item : Binary) : Binary :=
  if write then acc ++ block (if c = 1 then value else item)
  else if c = 1 then item else acc

def result (write : Bool) (c : ℕ) (value acc : Binary) (items : List Binary) : Binary :=
  if write then acc ++ stream (writeCountdown c value items)
  else readCountdown c acc items

@[simp] theorem result_nil (write : Bool) (c : ℕ) (value acc : Binary) :
    result write c value acc [] = acc := by
  cases write <;> cases c <;> simp [result, readCountdown, writeCountdown]

theorem result_cons (write : Bool) (c : ℕ) (value acc item : Binary) (items : List Binary) :
    result write c value acc (item :: items) =
      result write (c - 1) value (updateValue write c value acc item) items := by
  cases write <;> simp only [result, updateValue, Bool.false_eq_true, ite_false, ite_true]
  · exact readCountdown_cons c acc item items
  · rw [writeCountdown_cons, stream_cons, List.append_assoc]

@[simp] theorem step_state_nil (write : Bool) (c value acc : Binary) :
    step write (state c value acc []) = state c value acc [] := by simp [step]

theorem step_state_cons (write : Bool) (c : ℕ) (value acc item : Binary) (items : List Binary) :
    step write (state (encodeNat c) value acc (stream (item :: items))) =
      state (encodeNat (c - 1)) value (updateValue write c value acc item) (stream items) := by
  have hn : stream (item :: items) ≠ [] := by
    intro h
    have hh := congrArg List.length h
    simp only [stream_cons, List.length_append, length_block, List.length_nil] at hh
    omega
  change block item ++ stream items ≠ [] at hn
  simp only [step, remaining_state, hn, ite_false, countdown_state, replacement_state,
    accumulator_state, decrement_formula, decode_encodeNat, nextAccumulator, stream_cons,
    firstPayload_block_append, afterFirstBlock_block_append, updateValue]

/-- Once the physical list is exhausted, every additional clock tick
stutters. The result is exact for all larger physical clock budgets. -/
theorem scan_done (write : Bool) (c : ℕ) (value acc : Binary) (items : List Binary)
    (count : ℕ) (hc : items.length ≤ count) :
    (step write)^[count] (state (encodeNat c) value acc (stream items)) =
      state (encodeNat (c - items.length)) value (result write c value acc items) [] := by
  induction items generalizing count c acc with
  | nil =>
      simpa only [stream_nil, List.length_nil, Nat.sub_zero, result_nil] using
        Function.iterate_fixed (step_state_nil write (encodeNat c) value acc) count
  | cons item items ih =>
      cases count with
      | zero => simp at hc
      | succ count =>
          have hlen : items.length ≤ count := by simpa only [List.length_cons, Nat.succ_le_succ_iff] using hc
          have hr := ih (c := c - 1) (acc := updateValue write c value acc item) (count := count) hlen
          rw [Function.iterate_succ_apply, step_state_cons, hr]
          have hsub : c - 1 - items.length = c - (item :: items).length := by
            simp only [List.length_cons]
            omega
          rw [hsub, ← result_cons]

/-- Replacement changes at most one framed item. The extra length is
bounded by the replacement's own encoded size, independent of its index. -/
theorem stream_set_length_le (items : List Binary) (index : ℕ) (value : Binary) :
    (stream (items.set index value)).length ≤ (stream items).length + (block value).length := by
  induction items generalizing index with
  | nil => simp
  | cons item items ih =>
      cases index with
      | zero => simp only [List.set_cons_zero, stream_cons, List.length_append]; omega
      | succ index =>
          have h := ih index
          simp only [List.set_cons_succ, stream_cons, List.length_append]
          omega

end AdditiveDichotomyRebuild.BinaryFramedArray
