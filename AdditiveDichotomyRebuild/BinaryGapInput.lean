import AdditiveDichotomyRebuild.CodecBlockShape
import AdditiveDichotomyRebuild.VariableGapSpecification
import AdditiveDichotomyRebuild.BinaryFiniteLocalPermutationCircuit
import AdditiveDichotomyRebuild.BinaryBranchingRecursionMachine

/-! Split the literal native prefix from the two thresholds and the unary
budget. The split depends on the five framed suffix fields, not on an
untrusted binary gate count. -/
namespace AdditiveDichotomyRebuild.BinaryGapInput

open ComputationalBitModel VariableGapSpecification
open BinaryBlockDecoderMachine BinarySecondBlockDecoder BinaryNativeApplicationParser
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)
open BinaryBranchingRecursion (bitPolyTime_pack)
open BinaryFramedListFold (stream)
open BinaryFiniteLocalPermutationCircuit (reverseStream reverseStream_stream bitPolyTime_reverseStream)

set_option backward.isDefEq.respectTransparency false

abbrev ThresholdSuffix := Threshold × Threshold × Binary

def suffixCodec : Codec ThresholdSuffix := thresholdCodec.pair (thresholdCodec.pair binaryCodec)

theorem suffixCodec_shape : suffixCodec.BlockShape (fun _ => 5) := by
  exact (Codec.blockShape_nat.pair Codec.blockShape_nat).pair
    ((Codec.blockShape_nat.pair Codec.blockShape_nat).pair Codec.blockShape_binary)

theorem decodeGapInstance_get {S : Signature} {bits : Binary} {i : GapInstance S}
    (h : decodeGapInstance S bits = some i) : gapCodec.get bits = some (i.val,[]) := by
  cases hr : gapCodec.decode bits with
  | none => simp [decodeGapInstance,hr] at h
  | some r =>
    by_cases hv : r.Valid S
    · have he : (⟨r,hv⟩ : GapInstance S) = i := by simpa [decodeGapInstance,hr,hv] using h
      exact gapCodec.get_eq_of_decode_eq (by rw [← he]; exact hr)
    · simp [decodeGapInstance,hr,hv] at h

theorem split_get {S : Signature} {bits : Binary} {i : GapInstance S}
    (h : decodeGapInstance S bits = some i) :
    ∃ pre post, rawCodec.get bits = some (i.val.1,post) ∧
      suffixCodec.get post = some (i.val.2,[]) ∧
      bits = pre++post ∧ decodeInstance S pre = some i.native := by
  have hget := decodeGapInstance_get h
  change (do
    let (a,rest) ← rawCodec.get bits
    let (b,rest') ← suffixCodec.get rest
    pure ((a,b),rest')) = some (i.val,[]) at hget
  cases hr : rawCodec.get bits with
  | none => simp [hr] at hget
  | some p =>
    rcases p with ⟨r,post⟩
    cases ht : suffixCodec.get post with
    | none => simp [hr,ht] at hget
    | some q =>
      rcases q with ⟨v,tail⟩
      have he : ((r,v),tail) = (i.val,[]) := by simpa [hr,ht] using hget
      have hrv : r = i.val.1 := congrArg (fun z : RawGapInstance × Binary => z.1.1) he
      have hv : v = i.val.2 := congrArg (fun z : RawGapInstance × Binary => z.1.2) he
      have htail : tail = [] := congrArg Prod.snd he
      subst r; subst v; subst tail
      obtain ⟨fs,_,hbits,hfs⟩ := rawCodec_blockShape bits i.val.1 post hr
      refine ⟨stream fs,post,rfl,ht,hbits,?_⟩
      have hget' : rawCodec.get (stream fs) = some (i.val.1,[]) := by
        simpa only [List.append_nil] using hfs []
      have hvalid : i.val.1.Valid S := i.property.1
      simp [decodeInstance,Codec.decode,hget',hvalid,GapInstance.native]

def inputPrefix : Binary → Binary := reverseStream ∘ skipBlocks 5 ∘ reverseStream

def inputSuffix : Binary → Binary := reverseStream ∘ prefixBlocks 5 ∘ reverseStream

theorem bitPolyTime_inputPrefix : BitPolyTime inputPrefix :=
  bitPolyTime_reverseStream.comp ((bitPolyTime_skipBlocks 5).comp bitPolyTime_reverseStream)

theorem bitPolyTime_inputSuffix : BitPolyTime inputSuffix :=
  bitPolyTime_reverseStream.comp ((bitPolyTime_prefixBlocks 5).comp bitPolyTime_reverseStream)

theorem inputFields_stream (xs ys : List Binary) (h : ys.length = 5) :
    inputPrefix (stream (xs++ys)) = stream xs ∧ inputSuffix (stream (xs++ys)) = stream ys := by
  simp only [inputPrefix,inputSuffix,Function.comp_apply,reverseStream_stream,List.reverse_append]
  have hl : ys.reverse.length = 5 := by simpa only [List.length_reverse] using h
  rw [stream_append_fields, ← hl]
  constructor
  · rw [show stream ys.reverse = ys.reverse.flatMap block from rfl,
      skipBlocks_stream_append, reverseStream_stream, List.reverse_reverse]
  · rw [show stream ys.reverse = ys.reverse.flatMap block from rfl,
      prefixBlocks_stream_append]
    change reverseStream (stream ys.reverse) = stream ys
    rw [reverseStream_stream, List.reverse_reverse]

theorem inputFields_decoded {S : Signature} {bits : Binary} {i : GapInstance S}
    (h : decodeGapInstance S bits = some i) :
    decodeInstance S (inputPrefix bits) = some i.native ∧
      suffixCodec.decode (inputSuffix bits) = some i.val.2 ∧
      bits = inputPrefix bits ++ inputSuffix bits := by
  obtain ⟨pre,post,hr,hs,he,hpre⟩ := split_get h
  obtain ⟨xs,_,hb,_⟩ := rawCodec_blockShape bits i.val.1 post hr
  obtain ⟨ys,hlen,hpost,_⟩ := suffixCodec_shape post i.val.2 [] hs
  have hy : post = stream ys := by simpa only [List.append_nil] using hpost
  have hx : pre = stream xs := by simpa only [List.append_left_inj] using he.symm.trans hb
  have hbits : bits = stream (xs++ys) := by rw [hb,hy,stream_append_fields]
  obtain ⟨hx',hy'⟩ := inputFields_stream xs ys hlen
  rw [← hbits] at hx' hy'
  rw [← hx] at hx'
  rw [← hy] at hy'
  rw [hx',hy']
  exact ⟨hpre,by simp [Codec.decode,hs],he⟩

end AdditiveDichotomyRebuild.BinaryGapInput
