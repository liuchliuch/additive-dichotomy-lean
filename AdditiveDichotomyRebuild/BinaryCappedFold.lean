import AdditiveDichotomyRebuild.BinaryCappedFoldCore

/-! Actual capped folds, with an unconditional polynomial runtime derived
from a real finite machine. Prefix-size correctness bounds are only needed
to prove that a particular computation agrees with its uncapped version. -/
namespace AdditiveDichotomyRebuild.BinaryCappedFold

open ComputationalBitModel BinaryBlockDecoderMachine BinarySecondBlockDecoder
open BinaryNaturalPower (pack)
open BinaryNaturalDivision (bitPolyTime_const)
set_option backward.isDefEq.respectTransparency false

theorem bitPolyTime_config : BitPolyTime config := bitPolyTime_firstPayload
theorem bitPolyTime_cap : BitPolyTime cap := bitPolyTime_firstPayload.comp bitPolyTime_secondPayload
theorem bitPolyTime_data : BitPolyTime data :=
  bitPolyTime_firstPayload.comp (bitPolyTime_secondPayload.comp bitPolyTime_secondPayload)
theorem bitPolyTime_rest : BitPolyTime rest :=
  bitPolyTime_secondPayload.comp (bitPolyTime_secondPayload.comp bitPolyTime_secondPayload)

theorem bitPolyTime_state {c b d r : Binary → Binary}
    (hc : BitPolyTime c) (hb : BitPolyTime b) (hd : BitPolyTime d) (hr : BitPolyTime r) :
    BitPolyTime (fun bits => state (c bits) (b bits) (d bits) (r bits)) := by
  simpa only [state,pack,binaryCodec] using hc.pair (hb.pair (hd.pair hr))

theorem bitPolyTime_clip {d b : Binary → Binary} (hd : BitPolyTime d) (hb : BitPolyTime b) :
    BitPolyTime (fun bits => clip (d bits) (b bits)) := by
  simpa only [Function.comp_def,clip,pack,binaryCodec] using
    BinaryTakeByLength.bitPolyTime_takeByLength.comp (hd.pair hb)

theorem bitPolyTime_step {f : Binary → Binary} (hf : BitPolyTime f) : BitPolyTime (step f) := by
  have hnil := bitPolyTime_state bitPolyTime_config bitPolyTime_cap
    (bitPolyTime_clip bitPolyTime_data bitPolyTime_cap) (bitPolyTime_const [])
  have hrequest := bitPolyTime_config.pair
    (bitPolyTime_data.pair (bitPolyTime_firstPayload.comp bitPolyTime_rest))
  have hsource : BitPolyTime (fun bits => f (pack (config bits)
      (pack (data bits) (firstPayload (rest bits))))) := by
    simpa only [Function.comp_def,pack,binaryCodec] using hf.comp hrequest
  have hnext := bitPolyTime_state bitPolyTime_config bitPolyTime_cap
    (bitPolyTime_clip hsource bitPolyTime_cap) (bitPolyTime_afterFirstBlock.comp bitPolyTime_rest)
  have hp := BinaryConditionalMachine.bitPolyTime_eq_nil.comp bitPolyTime_rest
  unfold step
  simpa only [Function.comp_def,update] using hp.ite hnil hnext

theorem bitPolyTime_normalState : BitPolyTime normalState := by
  unfold normalState
  exact bitPolyTime_state bitPolyTime_config bitPolyTime_cap
    (bitPolyTime_clip bitPolyTime_data bitPolyTime_cap) bitPolyTime_rest

/-- Every bitstring has a certified execution. The update's output growth
is unrestricted: the actual prefix copier enforces the physical cap. -/
theorem bitPolyTime_foldOutput {f : Binary → Binary} (hf : BitPolyTime f) :
    BitPolyTime (foldOutput f) := by
  have hloop := (bitPolyTime_step hf).unaryIteration _ (intermediateSize f)
  have hclock := BinaryUnaryLengthMachine.bitPolyTime_lengthClock.comp bitPolyTime_rest
  have h := bitPolyTime_data.comp (hloop.comp (bitPolyTime_normalState.pair hclock))
  unfold foldOutput
  simpa only [Function.comp_def,pack,binaryCodec] using h

def rawUpdate (f : Binary → Binary) (c d item : Binary) : Binary := f (pack c (pack d item))

theorem foldl_update_eq_of_prefix_lengths (f : Binary → Binary) (c b d : Binary)
    (items : List Binary)
    (hlen : ∀ k, k ≤ items.length →
      ((items.take k).foldl (rawUpdate f c) d).length ≤ b.length) :
    items.foldl (update f c b) d = items.foldl (rawUpdate f c) d := by
  induction items generalizing d with
  | nil => rfl
  | cons item items ih =>
    have hfirst : (rawUpdate f c d item).length ≤ b.length := by
      have h := hlen 1 (by simp)
      simpa only [List.take_succ_cons,List.take_zero,List.foldl_cons,List.foldl_nil] using h
    have he : update f c b d item = rawUpdate f c d item := clip_eq hfirst
    rw [List.foldl_cons,List.foldl_cons,he]
    apply ih
    intro k hk
    have h := hlen (k+1) (by simpa using Nat.add_le_add_right hk 1)
    simpa only [List.take_succ_cons,List.foldl_cons] using h

/-- A verified prefix-length bound establishes that the real cap never
changes a valid computation; no runtime bound is assumed in this theorem. -/
theorem foldOutput_uncapped (f : Binary → Binary) (c b d : Binary) (items : List Binary)
    (hlen : ∀ k, k ≤ items.length →
      ((items.take k).foldl (rawUpdate f c) d).length ≤ b.length) :
    foldOutput f (state c b d (BinaryFramedListFold.stream items)) =
      items.foldl (rawUpdate f c) d := by
  have hd : d.length ≤ b.length := by simpa using hlen 0 (Nat.zero_le _)
  rw [foldOutput_state f c b d items hd,foldl_update_eq_of_prefix_lengths f c b d items hlen]

end AdditiveDichotomyRebuild.BinaryCappedFold
