import AdditiveDichotomyRebuild.BinaryFramedArraySize
import AdditiveDichotomyRebuild.BinaryFramedArraySemantics

/-!
# Actual indexed array reading and replacement

Read requests are `pack stream indexPayload`. Write requests are
`pack stream (pack indexPayload replacement)`. The index has the total
`decodeNat` meaning, so noncanonical natural payloads are supported.
The clock has exactly the physical stream length, never the decoded index.
List-codec wrappers additionally preserve the list's count block as data.
-/
namespace AdditiveDichotomyRebuild.BinaryFramedArray

open ComputationalBitModel Computability BinaryBlockDecoderMachine BinarySecondBlockDecoder
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)
open BinaryNaturalDivision (bitPolyTime_const)
open BinaryFramedListFold (stream length_le_stream_length)

def initial (write : Bool) (bits : Binary) : Binary :=
  state (increment (if write then firstPayload (secondPayload bits) else secondPayload bits))
    (if write then secondPayload (secondPayload bits) else []) [] (firstPayload bits)

theorem bitPolyTime_initial (write : Bool) : BitPolyTime (initial write) := by
  cases write
  · have h := bitPolyTime_state (bitPolyTime_increment.comp bitPolyTime_secondPayload)
      (bitPolyTime_const []) (bitPolyTime_const []) bitPolyTime_firstPayload
    unfold initial
    simpa only [Bool.false_eq_true, ite_false, Function.comp_def] using h
  · have h := bitPolyTime_state
      (bitPolyTime_increment.comp (bitPolyTime_firstPayload.comp bitPolyTime_secondPayload))
      (bitPolyTime_secondPayload.comp bitPolyTime_secondPayload)
      (bitPolyTime_const []) bitPolyTime_firstPayload
    unfold initial
    simpa only [ite_true, Function.comp_def] using h

def run (write : Bool) (bits : Binary) : Binary :=
  accumulator (unaryIteration (step write)
    (pack (initial write bits) (BinaryUnaryLengthMachine.lengthClock (firstPayload bits))))

theorem bitPolyTime_run (write : Bool) : BitPolyTime (run write) := by
  have hinput := (bitPolyTime_initial write).pair
    (BinaryUnaryLengthMachine.bitPolyTime_lengthClock.comp bitPolyTime_firstPayload)
  have h := bitPolyTime_accumulator.comp ((bitPolyTime_scan write).comp hinput)
  unfold run
  simpa only [Function.comp_def, pack, binaryCodec] using h

def readStream : Binary → Binary := run false
def writeStream : Binary → Binary := run true

theorem bitPolyTime_readStream : BitPolyTime readStream := bitPolyTime_run false
theorem bitPolyTime_writeStream : BitPolyTime writeStream := bitPolyTime_run true

/-- Exact indexed read. A missing index returns the empty payload. -/
theorem readStream_pack (items : List Binary) (index : Binary) :
    readStream (pack (stream items) index) = (items[decodeNat index]?).getD [] := by
  simp only [readStream, run, unaryIteration, firstPayload_pack, secondPayload_pack,
    BinaryUnaryLengthMachine.lengthClock_length, initial, Bool.false_eq_true, ite_false,
    increment_formula]
  rw [scan_done false (decodeNat index + 1) [] [] items (stream items).length (length_le_stream_length items)]
  simp only [accumulator_state, result, Bool.false_eq_true, ite_false, readCountdown]

/-- Exact indexed replacement. Missing indices leave the list unchanged. -/
theorem writeStream_pack (items : List Binary) (index value : Binary) :
    writeStream (pack (stream items) (pack index value)) = stream (items.set (decodeNat index) value) := by
  simp only [writeStream, run, unaryIteration, firstPayload_pack, secondPayload_pack,
    BinaryUnaryLengthMachine.lengthClock_length, initial, ite_true, increment_formula]
  rw [scan_done true (decodeNat index + 1) value [] items (stream items).length (length_le_stream_length items)]
  simp only [accumulator_state, result, ite_true, writeCountdown, List.nil_append]

theorem readStream_encoded (items : List Binary) (index : ℕ) :
    readStream (pack (stream items) (encodeNat index)) = (items[index]?).getD [] := by
  rw [readStream_pack, decode_encodeNat]

theorem writeStream_encoded (items : List Binary) (index : ℕ) (value : Binary) :
    writeStream (pack (stream items) (pack (encodeNat index) value)) = stream (items.set index value) := by
  rw [writeStream_pack, decode_encodeNat]

theorem writeStream_length_le (items : List Binary) (index value : Binary) :
    (writeStream (pack (stream items) (pack index value))).length ≤
      (stream items).length + (block value).length := by
  rw [writeStream_pack]
  exact stream_set_length_le items (decodeNat index) value

/-- Remove only the fixed count block from the framed array. No decoded
count is used to decide the number of loop iterations. -/
def listRequest (bits : Binary) : Binary :=
  pack (afterFirstBlock (firstPayload bits)) (secondPayload bits)

theorem bitPolyTime_listRequest : BitPolyTime listRequest := by
  have h := (bitPolyTime_afterFirstBlock.comp bitPolyTime_firstPayload).pair bitPolyTime_secondPayload
  unfold listRequest
  simpa only [Function.comp_def, pack, binaryCodec] using h

def readList (bits : Binary) : Binary := readStream (listRequest bits)

def writeList (bits : Binary) : Binary :=
  block (firstPayload (firstPayload bits)) ++ writeStream (listRequest bits)

theorem bitPolyTime_readList : BitPolyTime readList := by
  have h := bitPolyTime_readStream.comp bitPolyTime_listRequest
  unfold readList
  simpa only [Function.comp_def] using h

theorem bitPolyTime_writeList : BitPolyTime writeList := by
  have h := (BinaryCodecMachine.bitPolyTime_block.comp
      (bitPolyTime_firstPayload.comp bitPolyTime_firstPayload)).append
    (bitPolyTime_writeStream.comp bitPolyTime_listRequest)
  unfold writeList
  simpa only [Function.comp_def] using h

theorem listRequest_encoded (items : List Binary) (rest : Binary) :
    listRequest (pack (binaryCodec.list.put items) rest) = pack (stream items) rest := by
  simp only [listRequest, firstPayload_pack, secondPayload_pack, Codec.list, natCodec,
    binaryCodec, afterFirstBlock_block_append]
  rfl

theorem readList_pack (items : List Binary) (index : Binary) :
    readList (pack (binaryCodec.list.put items) index) = (items[decodeNat index]?).getD [] := by
  rw [readList, listRequest_encoded, readStream_pack]

theorem writeList_pack (items : List Binary) (index value : Binary) :
    writeList (pack (binaryCodec.list.put items) (pack index value)) =
      binaryCodec.list.put (items.set (decodeNat index) value) := by
  rw [writeList, listRequest_encoded, writeStream_pack, firstPayload_pack]
  simp only [Codec.list, natCodec, binaryCodec, firstPayload_block_append, List.length_set]
  rfl

theorem writeList_length_le (items : List Binary) (index value : Binary) :
    (writeList (pack (binaryCodec.list.put items) (pack index value))).length ≤
      (binaryCodec.list.put items).length + (block value).length := by
  rw [writeList_pack]
  have h := stream_set_length_le items (decodeNat index) value
  simp only [Codec.list, natCodec, binaryCodec, List.length_append, List.length_set]
  simpa only [stream, Nat.add_assoc] using
    Nat.add_le_add_left h (block (encodeNat items.length)).length

end AdditiveDichotomyRebuild.BinaryFramedArray
