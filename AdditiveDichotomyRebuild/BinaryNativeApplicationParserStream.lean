import AdditiveDichotomyRebuild.BinaryNativeApplicationParser
import AdditiveDichotomyRebuild.BinaryFramedListFold

/-! Convert the unframed native-application sequence into an escaped-item
stream. A physical unary clock has one token per original input bit. The
binary list-count header is never used as an iteration budget. -/
namespace AdditiveDichotomyRebuild.BinaryNativeApplicationParser

open ComputationalBitModel Computability BinaryBlockDecoderMachine BinarySecondBlockDecoder
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)
open BinaryNaturalDivision (bitPolyTime_const)
open BinaryFramedListFold (stream)

def rawApplications (apps : List RawApplication) : Binary := apps.flatMap rawApplicationCodec.put

def framingStep (S : Signature) (bits : Binary) : Binary :=
  let acc := firstPayload bits
  let rest := secondPayload bits
  if rest = [] then pack acc []
  else pack (acc ++ block (applicationHead S rest)) (applicationTail S rest)

theorem bitPolyTime_framingStep (S : Signature) : BitPolyTime (framingStep S) := by
  have hp := BinaryConditionalMachine.bitPolyTime_eq_nil.comp bitPolyTime_secondPayload
  have hhalt := bitPolyTime_firstPayload.pair (bitPolyTime_const [])
  have hhead := (BinaryCodecMachine.bitPolyTime_block.comp (bitPolyTime_applicationHead S)).comp
    bitPolyTime_secondPayload
  have htail := (bitPolyTime_applicationTail S).comp bitPolyTime_secondPayload
  have hrun := (bitPolyTime_firstPayload.append hhead).pair htail
  unfold framingStep
  simpa only [Function.comp_def, pack, binaryCodec] using hp.ite hhalt hrun

theorem framingStep_payload_lengths (S : Signature) (bits : Binary) :
    (secondPayload (framingStep S bits)).length ≤ (secondPayload bits).length ∧
    (firstPayload (framingStep S bits)).length ≤ (firstPayload bits).length +
      (2 * (secondPayload bits).length + 2 * blockBudget S + 1) := by
  have ht := applicationTail_length_le_sub_two S (secondPayload bits)
  have hh := applicationHead_tail_length_le S (secondPayload bits)
  dsimp only [framingStep]
  split_ifs
  · simp only [firstPayload_pack, secondPayload_pack, List.length_nil]
    constructor <;> omega
  · simp only [firstPayload_pack, secondPayload_pack, List.length_append, length_block]
    constructor <;> omega

theorem framingIterate_payload_lengths (S : Signature) (bits : Binary) (count : ℕ) :
    (secondPayload ((framingStep S)^[count] bits)).length ≤ (secondPayload bits).length ∧
    (firstPayload ((framingStep S)^[count] bits)).length ≤ (firstPayload bits).length +
      count * (2 * (secondPayload bits).length + 2 * blockBudget S + 1) := by
  induction count with
  | zero => simp
  | succ count ih =>
      rw [Function.iterate_succ_apply']
      have hs := framingStep_payload_lengths S ((framingStep S)^[count] bits)
      constructor
      · exact hs.1.trans ih.1
      · nlinarith [ih.2, hs.2]

theorem framingStep_length (S : Signature) (bits : Binary) :
    (framingStep S bits).length = 2 * (firstPayload (framingStep S bits)).length +
      2 * (secondPayload (framingStep S bits)).length + 2 := by
  dsimp only [framingStep]
  split_ifs <;>
    simp only [firstPayload_pack, secondPayload_pack] <;>
    simp only [pack, List.length_append, length_block] <;> omega

theorem framingIterate_length_le (S : Signature) (bits : Binary) (count : ℕ) :
    ((framingStep S)^[count] bits).length ≤
      4 * bits.length + 2 * count * (2 * bits.length + 2 * blockBudget S + 1) + 2 := by
  cases count with
  | zero => simp; omega
  | succ count =>
      have hp := framingIterate_payload_lengths S bits (count + 1)
      have ha := BinaryNaturalPower.firstPayload_length_le bits
      have hr := BinaryNaturalPower.secondPayload_length_le bits
      rw [Function.iterate_succ_apply', framingStep_length]
      rw [Function.iterate_succ_apply'] at hp
      nlinarith [hp.1, hp.2, Nat.mul_le_mul_left (2 * (count + 1)) hr]

noncomputable def framingSizePolynomial (S : Signature) : Polynomial ℕ :=
  4 * Polynomial.X ^ 2 + Polynomial.C (4 * blockBudget S + 6) * Polynomial.X + 2

theorem framingStep_intermediateSize (S : Signature) :
    PolynomialIntermediateSize (framingStep S) (framingSizePolynomial S) := by
  intro bits count stage hstage
  have hl := framingIterate_length_le S bits stage
  have hp : stage * bits.length ≤ (bits.length + count) * (bits.length + count) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hb := Nat.mul_le_mul_left (4 * blockBudget S + 2) (show stage ≤ bits.length + count by omega)
  simp only [framingSizePolynomial, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_ofNat]
  nlinarith

def frameApplications (S : Signature) (bits : Binary) : Binary :=
  firstPayload (unaryIteration (framingStep S)
    (pack (pack [] bits) (BinaryUnaryLengthMachine.lengthClock bits)))

theorem bitPolyTime_frameApplications (S : Signature) : BitPolyTime (frameApplications S) := by
  have hloop := (bitPolyTime_framingStep S).unaryIteration (framingSizePolynomial S)
    (framingStep_intermediateSize S)
  have hinput := ((bitPolyTime_const []).pair bitPolyTime_id).pair
    BinaryUnaryLengthMachine.bitPolyTime_lengthClock
  have h := bitPolyTime_firstPayload.comp (hloop.comp hinput)
  unfold frameApplications
  simpa only [Function.comp_def, id_eq, pack, binaryCodec] using h

theorem rawApplication_length_pos (a : RawApplication) : 2 ≤ (rawApplicationCodec.put a).length := by
  simp only [rawApplicationCodec, Codec.pair, Codec.list, natCodec, List.length_append, length_block]
  omega

theorem applications_length_le_raw_length (apps : List RawApplication) :
    apps.length ≤ (rawApplications apps).length := by
  induction apps with
  | nil => simp [rawApplications]
  | cons a apps ih =>
      have ha := rawApplication_length_pos a
      simp only [rawApplications, List.flatMap_cons, List.length_cons, List.length_append] at *
      omega

@[simp] theorem framingStep_pack_nil (S : Signature) (acc : Binary) :
    framingStep S (pack acc []) = pack acc [] := by simp [framingStep]

theorem framingStep_pack_cons (S : Signature) (n : ℕ) (a : RawApplication)
    (ha : a.Valid S n) (apps : List RawApplication) (acc : Binary) :
    framingStep S (pack acc (rawApplications (a :: apps))) =
      pack (acc ++ block (rawApplicationCodec.put a)) (rawApplications apps) := by
  have hn : rawApplications (a :: apps) ≠ [] := by
    have ha' := rawApplication_length_pos a
    intro h
    have hl := congrArg List.length h
    simp only [rawApplications, List.flatMap_cons, List.length_append, List.length_nil] at hl
    omega
  change rawApplicationCodec.put a ++ apps.flatMap rawApplicationCodec.put ≠ [] at hn
  simp only [framingStep, firstPayload_pack, secondPayload_pack, rawApplications, List.flatMap_cons,
    hn, ite_false, applicationHead_valid_encoded S n a ha,
    applicationTail_valid_encoded S n a ha]

theorem framingIterate_valid (S : Signature) (n : ℕ) (apps : List RawApplication)
    (ha : ∀ a ∈ apps, a.Valid S n) (acc : Binary) (count : ℕ) :
    (framingStep S)^[count] (pack acc (rawApplications apps)) =
      pack (acc ++ stream ((apps.take count).map rawApplicationCodec.put))
        (rawApplications (apps.drop count)) := by
  induction count generalizing apps acc with
  | zero => simp
  | succ count ih =>
      rw [Function.iterate_succ_apply]
      cases apps with
      | nil =>
          change (framingStep S)^[count] (framingStep S (pack acc [])) = _
          rw [framingStep_pack_nil]
          simpa only [List.take_nil, List.drop_nil, List.map_nil, BinaryFramedListFold.stream_nil,
            List.append_nil, rawApplications, List.flatMap_nil] using ih [] (by simp) acc
      | cons a apps =>
          rw [framingStep_pack_cons S n a (ha a (by simp)) apps acc,
            ih apps (fun b hb => ha b (by simp [hb]))]
          simp only [List.take_succ_cons, List.drop_succ_cons, List.map_cons,
            BinaryFramedListFold.stream_cons, List.append_assoc]

/-- Each complete native application becomes one escaped payload in the
same order, using only the physical input length as a clock. -/
theorem frameApplications_valid (S : Signature) (n : ℕ) (apps : List RawApplication)
    (ha : ∀ a ∈ apps, a.Valid S n) :
    frameApplications S (rawApplications apps) = stream (apps.map rawApplicationCodec.put) := by
  unfold frameApplications
  simp only [unaryIteration, firstPayload_pack, secondPayload_pack,
    BinaryUnaryLengthMachine.lengthClock_length, framingIterate_valid S n apps ha]
  rw [List.take_of_length_le (applications_length_le_raw_length apps)]
  simp only [List.nil_append]

/-- Preserve the list count as data while framing the physical remainder.
The count is neither decoded nor used to budget this computation. -/
def frameApplicationList (S : Signature) (bits : Binary) : Binary :=
  block (firstPayload bits) ++ frameApplications S (afterFirstBlock bits)

theorem bitPolyTime_frameApplicationList (S : Signature) : BitPolyTime (frameApplicationList S) := by
  have h := (BinaryCodecMachine.bitPolyTime_block.comp bitPolyTime_firstPayload).append
    ((bitPolyTime_frameApplications S).comp bitPolyTime_afterFirstBlock)
  unfold frameApplicationList
  simpa only [Function.comp_def] using h

theorem frameApplicationList_valid (S : Signature) (n : ℕ) (apps : List RawApplication)
    (ha : ∀ a ∈ apps, a.Valid S n) :
    frameApplicationList S (rawApplicationCodec.list.put apps) =
      binaryCodec.list.put (apps.map rawApplicationCodec.put) := by
  have hs := frameApplications_valid S n apps ha
  simp only [frameApplicationList, Codec.list, natCodec, firstPayload_block_append,
    afterFirstBlock_block_append, List.length_map, binaryCodec]
  exact congrArg (fun tail => block (encodeNat apps.length) ++ tail) hs

/-- The circuit's first four blocks are width, input, output, and the gate
count. Skip these fixed fields and frame the remaining native applications. -/
def instanceApplicationStream (S : Signature) (bits : Binary) : Binary :=
  frameApplications S (skipBlocks 4 bits)

theorem bitPolyTime_instanceApplicationStream (S : Signature) :
    BitPolyTime (instanceApplicationStream S) := by
  have h := (bitPolyTime_frameApplications S).comp (bitPolyTime_skipBlocks 4)
  unfold instanceApplicationStream
  simpa only [Function.comp_def] using h

theorem skipBlocks_encodeInstance {S : Signature} (i : Instance S) :
    skipBlocks 4 (encodeInstance i) = rawApplications i.val.2.2.2 := by
  simp only [encodeInstance, rawCodec, Codec.pair, Codec.list, natCodec, binaryCodec,
    skipBlocks, afterFirstBlock_block_append]
  rfl

/-- The actual total parser produces precisely the application stream
consumed by the actual framed-list fold, for every canonical valid circuit. -/
theorem instanceApplicationStream_encoded {S : Signature} (i : Instance S) :
    instanceApplicationStream S (encodeInstance i) =
      stream (i.val.2.2.2.map rawApplicationCodec.put) := by
  rw [instanceApplicationStream, skipBlocks_encodeInstance]
  exact frameApplications_valid S i.val.1 i.val.2.2.2 i.property.2.2

end AdditiveDichotomyRebuild.BinaryNativeApplicationParser
