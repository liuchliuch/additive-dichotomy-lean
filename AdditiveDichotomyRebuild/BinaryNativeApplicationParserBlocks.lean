import AdditiveDichotomyRebuild.BinaryConditionalMachineLookup

/-! Fixed-count escaped-block operations. Counts are compiled into the
finite program; no binary number read from an input controls iteration. -/
namespace AdditiveDichotomyRebuild.BinaryNativeApplicationParser

open ComputationalBitModel BinaryBlockDecoderMachine BinarySecondBlockDecoder
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)
open BinaryNaturalDivision (bitPolyTime_const)

def skipBlocks : ℕ → Binary → Binary
  | 0, bits => bits
  | k + 1, bits => skipBlocks k (afterFirstBlock bits)

def prefixBlocks : ℕ → Binary → Binary
  | 0, _ => []
  | k + 1, bits => block (firstPayload bits) ++ prefixBlocks k (afterFirstBlock bits)

def splitBlocks (k : ℕ) (bits : Binary) : Binary :=
  pack (prefixBlocks k bits) (skipBlocks k bits)

theorem bitPolyTime_skipBlocks (k : ℕ) : BitPolyTime (skipBlocks k) := by
  induction k with
  | zero => exact bitPolyTime_id
  | succ k ih =>
      have h := ih.comp bitPolyTime_afterFirstBlock
      change BitPolyTime (fun bits => skipBlocks k (afterFirstBlock bits))
      simpa only [Function.comp_def] using h

theorem bitPolyTime_prefixBlocks (k : ℕ) : BitPolyTime (prefixBlocks k) := by
  induction k with
  | zero => exact bitPolyTime_const []
  | succ k ih =>
      have h := (BinaryCodecMachine.bitPolyTime_block.comp bitPolyTime_firstPayload).append
        (ih.comp bitPolyTime_afterFirstBlock)
      change BitPolyTime (fun bits => block (firstPayload bits) ++ prefixBlocks k (afterFirstBlock bits))
      simpa only [Function.comp_def] using h

theorem bitPolyTime_splitBlocks (k : ℕ) : BitPolyTime (splitBlocks k) := by
  have h := (bitPolyTime_prefixBlocks k).pair (bitPolyTime_skipBlocks k)
  unfold splitBlocks
  simpa only [pack, binaryCodec] using h

@[simp] theorem skipBlocks_stream_append (payloads : List Binary) (suffix : Binary) :
    skipBlocks payloads.length (payloads.flatMap block ++ suffix) = suffix := by
  induction payloads with
  | nil => simp [skipBlocks]
  | cons payload payloads ih =>
      simpa only [List.length_cons, List.flatMap_cons, List.append_assoc, skipBlocks,
        afterFirstBlock_block_append] using ih

@[simp] theorem prefixBlocks_stream_append (payloads : List Binary) (suffix : Binary) :
    prefixBlocks payloads.length (payloads.flatMap block ++ suffix) = payloads.flatMap block := by
  induction payloads with
  | nil => simp [prefixBlocks]
  | cons payload payloads ih =>
      simp only [List.length_cons, List.flatMap_cons, List.append_assoc, prefixBlocks,
        firstPayload_block_append, afterFirstBlock_block_append, ih]

/-- Valid framing preserves the entire original escaped block, including
noncanonical natural payloads. Invalid framing contributes at most one
synthetic empty block and consumes the remaining input. -/
theorem block_payload_suffix_length (bits : Binary) :
    (block (firstPayload bits)).length + (afterFirstBlock bits).length ≤ bits.length + 1 := by
  cases hr : readBlock bits with
  | none => simp [firstPayload, afterFirstBlock, hr]
  | some pair =>
      obtain ⟨payload, suffix⟩ := pair
      have he := readBlock_eq_some_input bits payload suffix hr
      simp only [firstPayload, afterFirstBlock, hr, Option.map_some, Option.getD_some]
      rw [he]
      simp

theorem prefix_skip_length_le (k : ℕ) (bits : Binary) :
    (prefixBlocks k bits).length + (skipBlocks k bits).length ≤ bits.length + k := by
  induction k generalizing bits with
  | zero => simp [prefixBlocks, skipBlocks]
  | succ k ih =>
      have hi := ih (afterFirstBlock bits)
      have hb := block_payload_suffix_length bits
      simp only [prefixBlocks, skipBlocks, List.length_append]
      omega

theorem afterFirstBlock_length_le_sub_one (bits : Binary) :
    (afterFirstBlock bits).length ≤ bits.length - 1 := by
  cases hr : readBlock bits with
  | none => simp [afterFirstBlock, hr]
  | some pair =>
      obtain ⟨payload, suffix⟩ := pair
      have he := readBlock_eq_some_input bits payload suffix hr
      simp only [afterFirstBlock, hr, Option.map_some, Option.getD_some]
      rw [he]
      simp only [List.length_append, length_block]
      omega

theorem skipBlocks_length_le_sub (k : ℕ) (bits : Binary) :
    (skipBlocks k bits).length ≤ bits.length - k := by
  induction k generalizing bits with
  | zero => simp [skipBlocks]
  | succ k ih =>
      have hi := ih (afterFirstBlock bits)
      have hb := afterFirstBlock_length_le_sub_one bits
      simp only [skipBlocks]
      omega

end AdditiveDichotomyRebuild.BinaryNativeApplicationParser
