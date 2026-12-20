import AdditiveDichotomyRebuild.BinaryNativeInstanceSanitizeDecode
import AdditiveDichotomyRebuild.RationalToDyadicPrimitives
import AdditiveDichotomyRebuild.CodecAppendSemantics

/-! Total, actual normalization of native circuit descriptions.
Widths are charged to the physical input endpoint, and gates are scanned
with physical fuel. The claimed width and gate count never drive a loop.
Accepted raw encodings, including noncanonical naturals, preserve their
exact decoded instance. -/
namespace AdditiveDichotomyRebuild.BinaryNativeInstanceSanitize

open ComputationalBitModel Computability BinaryNativeApplicationParser BinaryFramedListFold
open BinaryBlockDecoderMachine BinarySecondBlockDecoder BinaryConditionalMachine
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)
open BinaryNaturalDivision (bitPolyTime_const)
open RationalToDyadic (lengthPayload lengthPayload_formula bitPolyTime_lengthPayload)

set_option backward.isDefEq.respectTransparency false

private theorem bitPolyTime_pack {f g : Binary → Binary} (hf : BitPolyTime f) (hg : BitPolyTime g) :
    BitPolyTime (fun bits => pack (f bits) (g bits)) := hf.pair hg

private def accumulator (width count gates : Binary) : Binary :=
  block width ++ (block count ++ gates)

private def accWidth (acc : Binary) : Binary := firstPayload acc
private def accCount (acc : Binary) : Binary := firstPayload (skipBlocks 1 acc)
private def accGates (acc : Binary) : Binary := skipBlocks 2 acc

@[simp] private theorem accWidth_accumulator (w c a : Binary) : accWidth (accumulator w c a) = w := by
  simp [accWidth, accumulator]
@[simp] private theorem accCount_accumulator (w c a : Binary) : accCount (accumulator w c a) = c := by
  simp [accCount, accumulator, skipBlocks]
@[simp] private theorem accGates_accumulator (w c a : Binary) : accGates (accumulator w c a) = a := by
  simp [accGates, accumulator, skipBlocks]

private theorem bitPolyTime_accWidth : BitPolyTime accWidth := bitPolyTime_firstPayload
private theorem bitPolyTime_accCount : BitPolyTime accCount := by
  unfold accCount
  simpa only [Function.comp_def] using bitPolyTime_firstPayload.comp (bitPolyTime_skipBlocks 1)
private theorem bitPolyTime_accGates : BitPolyTime accGates := bitPolyTime_skipBlocks 2

private theorem bitPolyTime_accumulator {w c a : Binary → Binary} (hw : BitPolyTime w)
    (hc : BitPolyTime c) (ha : BitPolyTime a) :
    BitPolyTime (fun bits => accumulator (w bits) (c bits) (a bits)) := by
  exact (BinaryCodecMachine.bitPolyTime_block.comp hw).append
    ((BinaryCodecMachine.bitPolyTime_block.comp hc).append ha)

private def candidateOutput (S : Signature) (bits : Binary) : Binary :=
  gateOutput S (pack (accWidth (firstPayload bits)) (secondPayload bits))

private theorem bitPolyTime_candidateOutput (S : Signature) : BitPolyTime (candidateOutput S) := by
  unfold candidateOutput
  simpa only [Function.comp_def] using (bitPolyTime_gateOutput S).comp
    (bitPolyTime_pack (bitPolyTime_accWidth.comp bitPolyTime_firstPayload) bitPolyTime_secondPayload)

private def update (S : Signature) (bits : Binary) : Binary :=
  if candidateOutput S bits = [] then firstPayload bits
  else accumulator (accWidth (firstPayload bits)) (accCount (firstPayload bits) ++ [true])
    (accGates (firstPayload bits) ++ candidateOutput S bits)

private theorem bitPolyTime_update (S : Signature) : BitPolyTime (update S) := by
  have hp := bitPolyTime_eq_nil.comp (bitPolyTime_candidateOutput S)
  have hnext := bitPolyTime_accumulator
    (bitPolyTime_accWidth.comp bitPolyTime_firstPayload)
    ((bitPolyTime_accCount.comp bitPolyTime_firstPayload).append (bitPolyTime_const [true]))
    ((bitPolyTime_accGates.comp bitPolyTime_firstPayload).append (bitPolyTime_candidateOutput S))
  unfold update
  simpa only [Function.comp_def] using hp.ite bitPolyTime_firstPayload hnext

private theorem update_growth (S : Signature) :
    LinearAccumulatorGrowth (update S) (2*S.size + 5*blockBudget S + 6) := by
  intro acc item
  have hbase := prefix_skip_length_le 2 acc
  have hcand := gateOutput_pack_length_le S (accWidth acc) item
  simp only [update, candidateOutput, firstPayload_pack, secondPayload_pack]
  split_ifs
  · omega
  · simp only [accumulator, accWidth, accCount, accGates, List.length_append,
      List.length_singleton, length_block, skipBlocks] at hcand ⊢
    simp only [prefixBlocks, skipBlocks, List.append_nil, List.length_append, length_block] at hbase
    nlinarith

private def canonicalAccumulator (width : Binary) (apps : List RawApplication) : Binary :=
  accumulator width (List.replicate apps.length true) (rawApplications apps)

private theorem update_of_rejected (S : Signature) (width : Binary) (apps : List RawApplication)
    (item : Binary) (h : gateOutput S (pack width item) = []) :
    update S (pack (canonicalAccumulator width apps) item) = canonicalAccumulator width apps := by
  simp [update, candidateOutput, canonicalAccumulator, h]

private theorem update_of_accepted (S : Signature) (width : Binary) (apps : List RawApplication)
    (item : Binary) (a : RawApplication) (h : gateOutput S (pack width item) = rawApplicationCodec.put a) :
    update S (pack (canonicalAccumulator width apps) item) = canonicalAccumulator width (apps ++ [a]) := by
  have hne : rawApplicationCodec.put a ≠ [] := by
    intro hh
    have hlen := rawApplication_length_pos a
    simp [hh] at hlen
  simp only [update, candidateOutput, firstPayload_pack, secondPayload_pack, canonicalAccumulator,
    accWidth_accumulator, accCount_accumulator, accGates_accumulator, h, ite_eq_right hne]
  simp [rawApplications, List.flatMap_append, List.replicate_add]

private theorem iterate_preserves_validity (S : Signature) (width rest : Binary)
    (apps : List RawApplication) (hn : ∀ a ∈ apps, a.Valid S (decodeNat width)) (count : ℕ) :
    ∃ final : List RawApplication, (∀ a ∈ final, a.Valid S (decodeNat width)) ∧
      firstPayload ((step (update S))^[count] (pack (canonicalAccumulator width apps) rest)) =
        canonicalAccumulator width final := by
  induction count generalizing apps rest with
  | zero => exact ⟨apps, hn, by simp⟩
  | succ count ih =>
    rw [Function.iterate_succ_apply]
    by_cases he : rest = []
    · subst rest
      rw [step_pack_nil]
      exact ih [] apps hn
    · simp only [step, firstPayload_pack, secondPayload_pack, ite_eq_right he]
      rcases gateOutput_valid S (pack width (firstPayload rest)) with hr | ⟨a, ha, hg⟩
      · rw [update_of_rejected _ _ _ _ hr]
        exact ih (afterFirstBlock rest) apps hn
      · rw [update_of_accepted _ _ _ _ _ hg]
        apply ih
        intro b hb
        rcases List.mem_append.mp hb with hb | hb
        · exact hn b hb
        · obtain rfl := List.mem_singleton.mp hb
          simpa only [firstPayload_pack] using ha

private theorem fold_accepts_all (S : Signature) (width : Binary) (apps done : List RawApplication)
    (items : List Binary)
    (h : items.map (fun item => gateOutput S (pack width item)) = apps.map rawApplicationCodec.put) :
    items.foldl (fun acc item => update S (pack acc item)) (canonicalAccumulator width done) =
      canonicalAccumulator width (done ++ apps) := by
  induction items generalizing apps done with
  | nil =>
    cases apps with
    | nil => simp
    | cons a apps => simp at h
  | cons item items ih =>
    cases apps with
    | nil => simp at h
    | cons a apps =>
      simp only [List.map_cons, List.cons.injEq] at h
      rw [List.foldl_cons, update_of_accepted _ _ _ _ _ h.1, ih apps (done ++ [a]) h.2]
      simp

private def circuitAccumulator (S : Signature) (bits : Binary) (width : Binary) : Binary :=
  foldStream (update S) (pack (canonicalAccumulator width []) (instanceApplicationStream S bits))

private theorem bitPolyTime_circuitAccumulator (S : Signature) {w : Binary → Binary} (hw : BitPolyTime w) :
    BitPolyTime (fun bits => circuitAccumulator S bits (w bits)) := by
  have hi := bitPolyTime_accumulator hw (bitPolyTime_const []) (bitPolyTime_const [])
  have hr := bitPolyTime_instanceApplicationStream S
  have hf := bitPolyTime_foldStream_linear (bitPolyTime_update S) (update_growth S) (by omega)
  unfold circuitAccumulator canonicalAccumulator rawApplications
  simpa only [Function.comp_def, List.flatMap_nil, List.length_nil, List.replicate_zero] using
    hf.comp (bitPolyTime_pack hi hr)

def inputWord (bits : Binary) : Binary := firstPayload (skipBlocks 1 bits)
def rawOutputWord (bits : Binary) : Binary := firstPayload (skipBlocks 2 bits)
def widthPayload (bits : Binary) : Binary := lengthPayload (inputWord bits)

theorem bitPolyTime_inputWord : BitPolyTime inputWord := by
  unfold inputWord
  simpa only [Function.comp_def] using bitPolyTime_firstPayload.comp (bitPolyTime_skipBlocks 1)

theorem bitPolyTime_rawOutputWord : BitPolyTime rawOutputWord := by
  unfold rawOutputWord
  simpa only [Function.comp_def] using bitPolyTime_firstPayload.comp (bitPolyTime_skipBlocks 2)

theorem bitPolyTime_widthPayload : BitPolyTime widthPayload := by
  unfold widthPayload
  simpa only [Function.comp_def] using bitPolyTime_lengthPayload.comp bitPolyTime_inputWord

/-- A malformed output endpoint is replaced with a complete input endpoint. -/
def outputWord (bits : Binary) : Binary :=
  if (rawOutputWord bits).length ≠ (inputWord bits).length then inputWord bits else rawOutputWord bits

theorem bitPolyTime_outputWord : BitPolyTime outputWord := by
  have h := bitPolyTime_compare_ne (bitPolyTime_lengthPayload.comp bitPolyTime_rawOutputWord)
    (bitPolyTime_lengthPayload.comp bitPolyTime_inputWord)
  have hp : BitPolyTime (fun bits => [decide ((rawOutputWord bits).length ≠ (inputWord bits).length)]) := by
    simpa only [Function.comp_def, lengthPayload_formula, decode_encodeNat] using h
  exact hp.ite bitPolyTime_inputWord bitPolyTime_rawOutputWord

@[simp] theorem outputWord_length (bits : Binary) : (outputWord bits).length = (inputWord bits).length := by
  unfold outputWord
  split_ifs <;> simp_all

private def circuitOutput (S : Signature) (bits : Binary) : Binary :=
  let acc := circuitAccumulator S bits (widthPayload bits)
  block (lengthPayload (accCount acc)) ++ accGates acc

private theorem bitPolyTime_circuitOutput (S : Signature) : BitPolyTime (circuitOutput S) := by
  have h := bitPolyTime_circuitAccumulator S bitPolyTime_widthPayload
  unfold circuitOutput
  simpa only [Function.comp_def] using
    (BinaryCodecMachine.bitPolyTime_block.comp (bitPolyTime_lengthPayload.comp
      (bitPolyTime_accCount.comp h))).append (bitPolyTime_accGates.comp h)

def sanitize (S : Signature) (bits : Binary) : Binary :=
  block (widthPayload bits) ++
    (block (inputWord bits) ++ (block (outputWord bits) ++ circuitOutput S bits))

theorem bitPolyTime_sanitize (S : Signature) : BitPolyTime (sanitize S) := by
  exact (BinaryCodecMachine.bitPolyTime_block.comp bitPolyTime_widthPayload).append
    ((BinaryCodecMachine.bitPolyTime_block.comp bitPolyTime_inputWord).append
      ((BinaryCodecMachine.bitPolyTime_block.comp bitPolyTime_outputWord).append
        (bitPolyTime_circuitOutput S)))

private theorem sanitize_accumulator {S : Signature} (bits : Binary) (apps : List RawApplication)
    (ha : ∀ a ∈ apps, a.Valid S (inputWord bits).length)
    (hacc : circuitAccumulator S bits (widthPayload bits) = canonicalAccumulator (widthPayload bits) apps) :
    sanitize S bits = encodeInstance
      (⟨((inputWord bits).length, inputWord bits, outputWord bits, apps),
        rfl, outputWord_length bits, ha⟩ : Instance S) := by
  unfold sanitize circuitOutput
  rw [hacc]
  simp only [canonicalAccumulator, accCount_accumulator,
    accGates_accumulator, widthPayload, lengthPayload_formula, List.length_replicate, encodeInstance,
    rawCodec, Codec.pair, Codec.list, natCodec, binaryCodec, rawApplications, rawApplicationCodec]

theorem sanitize_valid (S : Signature) (bits : Binary) :
    ∃ i : Instance S, sanitize S bits = encodeInstance i := by
  let width := widthPayload bits
  let rest := instanceApplicationStream S bits
  obtain ⟨apps, ha, he⟩ := iterate_preserves_validity S width rest [] (by simp) rest.length
  have hac : circuitAccumulator S bits width = canonicalAccumulator width apps := by
    simp only [circuitAccumulator, foldStream, unaryIteration, firstPayload_pack, secondPayload_pack,
      BinaryUnaryLengthMachine.lengthClock_length]
    exact he
  have hlen : decodeNat width = (inputWord bits).length := by
    simp only [width, widthPayload, lengthPayload_formula, decode_encodeNat]
  rw [hlen] at ha
  exact ⟨_, sanitize_accumulator bits apps ha hac⟩

theorem sanitize_of_decode {S : Signature} {bits : Binary} {i : Instance S}
    (h : decodeInstance S bits = some i) : sanitize S bits = encodeInstance i := by
  obtain ⟨w, count, gateBits, hbits, hw, hread⟩ := rawInstance_get_header (decodeInstance_get_eq h)
  have hx : inputWord bits = i.val.2.1 := by
    rw [hbits]
    simp [inputWord, stream_cons, skipBlocks, List.append_assoc]
  have hy : rawOutputWord bits = i.val.2.2.1 := by
    rw [hbits]
    simp [rawOutputWord, stream_cons, skipBlocks, List.append_assoc]
  have hy' : outputWord bits = i.val.2.2.1 := by
    simp [outputWord, hx, hy, i.property.1, i.property.2.1]
  have hwidth : decodeNat (widthPayload bits) = i.val.1 := by
    simpa only [widthPayload, lengthPayload_formula, decode_encodeNat, hx] using i.property.1
  have hstream : instanceApplicationStream S bits = frameApplications S gateBits := by
    unfold instanceApplicationStream
    rw [hbits]
    change frameApplications S (skipBlocks ([w, i.val.2.1, i.val.2.2.1, count] : List Binary).length
      (([w, i.val.2.1, i.val.2.2.1, count] : List Binary).flatMap block ++ gateBits)) = _
    rw [skipBlocks_stream_append]
  obtain ⟨items, he, hi⟩ := frameApplications_readMany S (widthPayload bits) _ gateBits
    i.val.2.2.2 (by rw [hwidth]; exact i.property.2.2) hread
  have hac : circuitAccumulator S bits (widthPayload bits) =
      canonicalAccumulator (widthPayload bits) i.val.2.2.2 := by
    rw [circuitAccumulator, hstream, he, foldStream_pack, fold_accepts_all _ _ _ _ _ hi, List.nil_append]
  have hvalid : ∀ a ∈ i.val.2.2.2, a.Valid S (inputWord bits).length := by
    rw [hx, i.property.1]
    exact i.property.2.2
  rw [sanitize_accumulator bits _ hvalid hac]
  congr 1
  apply Subtype.ext
  simp only [hx, hy', i.property.1]

@[simp] theorem sanitize_on_encoded {S : Signature} (i : Instance S) :
    sanitize S (encodeInstance i) = encodeInstance i :=
  sanitize_of_decode (decode_encode_instance i)

end AdditiveDichotomyRebuild.BinaryNativeInstanceSanitize
