import AdditiveDichotomyRebuild.BinaryNativeApplicationParserBlocks
import AdditiveDichotomyRebuild.BinaryNaturalDivision
import AdditiveDichotomyRebuild.BinaryFramedListFold

/-! Array scanning state and actual finite update machines. A countdown
starts at `index + 1`, decreases once per physical item, and saturates at
zero. Thus the selected position is visited once even for enormous binary
indices, and the index never determines the iteration budget. -/
namespace AdditiveDichotomyRebuild.BinaryFramedArray

open ComputationalBitModel Computability BinaryBlockDecoderMachine BinarySecondBlockDecoder
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)
open BinaryNativeApplicationParser (skipBlocks bitPolyTime_skipBlocks skipBlocks_length_le_sub)
open BinaryNaturalDivision (bitPolyTime_const sumPayload_pack differencePayload_pack)
open BinaryNaturalAddition BinaryNaturalSubtraction

def state (count replacement acc rest : Binary) : Binary := pack count replacement ++ pack acc rest
def countdown (bits : Binary) : Binary := firstPayload bits
def replacement (bits : Binary) : Binary := secondPayload bits
def accumulator (bits : Binary) : Binary := firstPayload (skipBlocks 2 bits)
def remaining (bits : Binary) : Binary := secondPayload (skipBlocks 2 bits)

@[simp] theorem countdown_state (c r a s : Binary) : countdown (state c r a s) = c := by
  simp [countdown, state, pack, List.append_assoc]
@[simp] theorem replacement_state (c r a s : Binary) : replacement (state c r a s) = r := by
  simp [replacement, state, pack, secondPayload, List.append_assoc]
@[simp] theorem accumulator_state (c r a s : Binary) : accumulator (state c r a s) = a := by
  simp [accumulator, state, pack, skipBlocks, List.append_assoc]
@[simp] theorem remaining_state (c r a s : Binary) : remaining (state c r a s) = s := by
  simp [remaining, state, pack, skipBlocks, secondPayload, List.append_assoc]
  simpa only [List.append_nil] using firstPayload_block_append s []

theorem state_length (c r a s : Binary) :
    (state c r a s).length = 2 * (c.length + r.length + a.length + s.length) + 4 := by
  simp only [state, pack, List.length_append, length_block]
  omega

theorem bitPolyTime_countdown : BitPolyTime countdown := bitPolyTime_firstPayload
theorem bitPolyTime_replacement : BitPolyTime replacement := bitPolyTime_secondPayload
theorem bitPolyTime_accumulator : BitPolyTime accumulator :=
  bitPolyTime_firstPayload.comp (bitPolyTime_skipBlocks 2)
theorem bitPolyTime_remaining : BitPolyTime remaining :=
  bitPolyTime_secondPayload.comp (bitPolyTime_skipBlocks 2)

theorem bitPolyTime_state {c r a s : Binary → Binary}
    (hc : BitPolyTime c) (hr : BitPolyTime r) (ha : BitPolyTime a) (hs : BitPolyTime s) :
    BitPolyTime (fun bits => state (c bits) (r bits) (a bits) (s bits)) := by
  simpa only [state, pack, binaryCodec] using (hc.pair hr).append (ha.pair hs)

def decrement (bits : Binary) : Binary := differencePayload (pack bits (encodeNat 1))
def increment (bits : Binary) : Binary := sumPayload (pack bits (encodeNat 1))

theorem bitPolyTime_decrement : BitPolyTime decrement := by
  have h := bitPolyTime_differencePayload.comp (bitPolyTime_id.pair (bitPolyTime_const (encodeNat 1)))
  unfold decrement
  simpa only [Function.comp_def, id_eq, pack, binaryCodec] using h
theorem bitPolyTime_increment : BitPolyTime increment := by
  have h := bitPolyTime_sumPayload.comp (bitPolyTime_id.pair (bitPolyTime_const (encodeNat 1)))
  unfold increment
  simpa only [Function.comp_def, id_eq, pack, binaryCodec] using h

@[simp] theorem decrement_formula (bits : Binary) :
    decrement bits = encodeNat (decodeNat bits - 1) := by
  simp only [decrement, differencePayload_pack, decode_encodeNat]
@[simp] theorem increment_formula (bits : Binary) :
    increment bits = encodeNat (decodeNat bits + 1) := by
  simp only [increment, sumPayload_pack, decode_encodeNat]

def nextAccumulator (write : Bool) (bits : Binary) : Binary :=
  if write then accumulator bits ++ block
    (if decodeNat (countdown bits) = 1 then replacement bits else firstPayload (remaining bits))
  else if decodeNat (countdown bits) = 1 then firstPayload (remaining bits) else accumulator bits

theorem bitPolyTime_nextAccumulator (write : Bool) : BitPolyTime (nextAccumulator write) := by
  have hp := (BinaryConditionalMachine.bitPolyTime_natPayloadEq_fixed 1).comp bitPolyTime_countdown
  have hi := bitPolyTime_firstPayload.comp bitPolyTime_remaining
  cases write
  · have h := hp.ite hi bitPolyTime_accumulator
    unfold nextAccumulator
    simpa only [Bool.false_eq_true, ite_false, Function.comp_def] using h
  · have h := bitPolyTime_accumulator.append
      (BinaryCodecMachine.bitPolyTime_block.comp (hp.ite bitPolyTime_replacement hi))
    unfold nextAccumulator
    simpa only [ite_true, Function.comp_def] using h

def step (write : Bool) (bits : Binary) : Binary :=
  if remaining bits = [] then state (countdown bits) (replacement bits) (accumulator bits) []
  else state (decrement (countdown bits)) (replacement bits)
    (nextAccumulator write bits) (afterFirstBlock (remaining bits))

theorem bitPolyTime_step (write : Bool) : BitPolyTime (step write) := by
  have hp := BinaryConditionalMachine.bitPolyTime_eq_nil.comp bitPolyTime_remaining
  have hh := bitPolyTime_state bitPolyTime_countdown bitPolyTime_replacement
    bitPolyTime_accumulator (bitPolyTime_const [])
  have hr := bitPolyTime_state (bitPolyTime_decrement.comp bitPolyTime_countdown)
    bitPolyTime_replacement (bitPolyTime_nextAccumulator write)
    (bitPolyTime_afterFirstBlock.comp bitPolyTime_remaining)
  unfold step
  simpa only [Function.comp_def] using hp.ite hh hr

end AdditiveDichotomyRebuild.BinaryFramedArray
