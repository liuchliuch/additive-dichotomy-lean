import AdditiveDichotomyRebuild.BinaryCappedFold
import AdditiveDichotomyRebuild.BinaryProductBernoulliSamplerSeeds

/-! A real physically bounded stream sampler. One kernel call consumes one
escaped index and exactly `clock.length + 1` consecutive random bits. The
finite machine runs on every raw word; the cap is proved inactive on framed
inputs, including arbitrary index payloads and short random words. -/
namespace AdditiveDichotomyRebuild.BinaryProductBernoulliSampler

open ComputationalBitModel BinaryBlockDecoderMachine BinarySecondBlockDecoder
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)
open BinaryNaturalDivision (bitPolyTime_const)
open BinaryFramedListFold (stream)
set_option backward.isDefEq.respectTransparency false
noncomputable section

/-- The complementary output of the already verified prefix copier. -/
def dropByLength (bits : Binary) : Binary :=
  secondPayload (unaryIteration BinaryTakeByLength.takeStep
    (pack (pack [] (firstPayload bits)) (secondPayload bits)))

theorem bitPolyTime_dropByLength : BitPolyTime dropByLength := by
  unfold dropByLength
  have hi := ((bitPolyTime_const []).pair bitPolyTime_firstPayload).pair bitPolyTime_secondPayload
  have hl := BinaryTakeByLength.bitPolyTime_takeStep.unaryIteration _
    BinaryTakeByLength.takeStep_intermediateSize
  simpa only [Function.comp_def,pack,binaryCodec] using bitPolyTime_secondPayload.comp (hl.comp hi)

@[simp] theorem dropByLength_pack (bits clock : Binary) :
    dropByLength (pack bits clock) = bits.drop clock.length := by
  simp only [dropByLength,unaryIteration,firstPayload_pack,secondPayload_pack,
    BinaryTakeByLength.takeStep_iterate_pack]

/-- Local machine requests have shape `pack clock (pack seedBlock index)`. -/
def streamUpdate (kernel : Binary → Binary) (bits : Binary) : Binary :=
  let clock := firstPayload bits
  let acc := firstPayload (secondPayload bits)
  let item := secondPayload (secondPayload bits)
  let seed := firstPayload acc
  let out := secondPayload acc
  let width := clock ++ [true]
  pack (dropByLength (pack seed width))
    (out ++ kernel (pack clock (pack
      (BinaryTakeByLength.takeByLength (pack seed width)) item)))

theorem bitPolyTime_streamUpdate {kernel : Binary → Binary} (hl : BitPolyTime kernel) :
    BitPolyTime (streamUpdate kernel) := by
  have hc := bitPolyTime_firstPayload
  have hd := bitPolyTime_firstPayload.comp bitPolyTime_secondPayload
  have hi := bitPolyTime_secondPayload.comp bitPolyTime_secondPayload
  have hs := bitPolyTime_firstPayload.comp hd
  have ho := bitPolyTime_secondPayload.comp hd
  have hw := hc.append (bitPolyTime_const [true])
  have hsw := hs.pair hw
  have ht := BinaryTakeByLength.bitPolyTime_takeByLength.comp hsw
  have hr := bitPolyTime_dropByLength.comp hsw
  have hcall := hl.comp (hc.pair (ht.pair hi))
  unfold streamUpdate
  simpa only [Function.comp_def,pack,binaryCodec] using hr.pair (ho.append hcall)

theorem streamUpdate_framed (kernel : Binary → Binary) (clock seed out item : Binary) :
    streamUpdate kernel (pack clock (pack (pack seed out) item)) =
      pack (seed.drop (clock.length+1))
        (out ++ kernel (pack clock (pack (seed.take (clock.length+1)) item))) := by
  simp only [streamUpdate,firstPayload_pack,secondPayload_pack,dropByLength_pack,
    BinaryTakeByLength.takeByLength_pack,List.length_append,List.length_singleton]

/-- Mathematical recursion specifying the physical kernel calls. -/
def sampleItems (sample : Binary → Binary → Binary → Bool) (clock seed : Binary) :
    List Binary → Binary
  | [] => []
  | item :: items => sample clock (seed.take (clock.length+1)) item ::
      sampleItems sample clock (seed.drop (clock.length+1)) items

@[simp] theorem sampleItems_length (sample : Binary → Binary → Binary → Bool)
    (clock seed : Binary) (items : List Binary) :
    (sampleItems sample clock seed items).length = items.length := by
  induction items generalizing seed with
  | nil => rfl
  | cons item items ih => simp only [sampleItems,List.length_cons,ih]

theorem sampleItems_blocks (sample : Binary → Binary → Binary → Bool) (clock tail : Binary)
    (blocks items : List Binary)
    (hblocks : ∀ b ∈ blocks, b.length = clock.length+1)
    (hlen : blocks.length = items.length) :
    sampleItems sample clock (blocks.flatten ++ tail) items =
      blocks.zipWith (fun seed item => sample clock seed item) items := by
  induction blocks generalizing items with
  | nil =>
    have hi : items = [] := List.length_eq_zero_iff.mp hlen.symm
    subst items
    rfl
  | cons b blocks ih =>
    cases items with
    | nil => simp at hlen
    | cons item items =>
      have hb := hblocks b (by simp)
      simp only [List.flatten_cons,List.append_assoc,sampleItems]
      rw [← hb,List.take_left,List.drop_left]
      rw [ih items (fun c hc => hblocks c (by simp [hc])) (by simpa using hlen)]
      rfl

theorem sampleItems_seedBank (sample : Binary → Binary → Binary → Bool) (clock tail : Binary)
    (n : ℕ) (seed : Seed (n*(clock.length+1))) (indices : Fin n → Binary) :
    sampleItems sample clock (seedBits seed ++ tail) (List.ofFn indices) =
      List.ofFn (fun i => sample clock (seedBits (blockEquiv n (clock.length+1) seed i)) (indices i)) := by
  rw [seedBits_blocks]
  rw [sampleItems_blocks sample clock tail _ _
    (by intro b hb; obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hb; simp [seedBits])
    (by simp)]
  apply List.ext_getElem
  · simp
  · intro i hi hi'
    simp

theorem foldl_streamUpdate (kernel : Binary → Binary)
    (sample : Binary → Binary → Binary → Bool)
    (hkernel : ∀ clock seed item, kernel (pack clock (pack seed item)) = [sample clock seed item])
    (clock seed out : Binary) (items : List Binary) :
    items.foldl (BinaryCappedFold.rawUpdate (streamUpdate kernel) clock) (pack seed out) =
      pack (seed.drop (items.length*(clock.length+1)))
        (out ++ sampleItems sample clock seed items) := by
  induction items generalizing seed out with
  | nil => simp [sampleItems]
  | cons item items ih =>
    simp only [List.foldl_cons,BinaryCappedFold.rawUpdate,streamUpdate_framed,hkernel]
    rw [ih]
    simp only [List.drop_drop,List.length_cons,sampleItems,List.append_assoc,List.singleton_append]
    congr 1
    exact congrArg (fun n => seed.drop n) (by ring)

/-- Four copies of the entire raw input give a physical state-size cap. -/
def samplerCap (bits : Binary) : Binary := bits ++ bits ++ bits ++ bits ++ [true,true]

theorem bitPolyTime_samplerCap : BitPolyTime samplerCap :=
  (((bitPolyTime_id.append bitPolyTime_id).append bitPolyTime_id).append bitPolyTime_id).append
    (bitPolyTime_const [true,true])

@[simp] theorem samplerCap_length (bits : Binary) : (samplerCap bits).length = 4*bits.length+2 := by
  simp only [samplerCap,List.length_append,List.length_cons,List.length_nil]
  omega

/-- Input: `pack clock (pack indexStream randomWord)`. Output: one raw bit
per physically present escaped index. Malformed data also have real runs. -/
def samplerOutput (kernel : Binary → Binary) (bits : Binary) : Binary :=
  secondPayload (BinaryCappedFold.foldOutput (streamUpdate kernel)
    (BinaryCappedFold.state (firstPayload bits) (samplerCap bits)
      (pack (secondPayload (secondPayload bits)) []) (firstPayload (secondPayload bits))))

theorem bitPolyTime_samplerOutput {kernel : Binary → Binary} (hl : BitPolyTime kernel) :
    BitPolyTime (samplerOutput kernel) := by
  have hs := BinaryCappedFold.bitPolyTime_state bitPolyTime_firstPayload bitPolyTime_samplerCap
    ((bitPolyTime_secondPayload.comp bitPolyTime_secondPayload).pair (bitPolyTime_const []))
    (bitPolyTime_firstPayload.comp bitPolyTime_secondPayload)
  unfold samplerOutput
  simpa only [Function.comp_def,pack,binaryCodec] using bitPolyTime_secondPayload.comp
    ((BinaryCappedFold.bitPolyTime_foldOutput (bitPolyTime_streamUpdate hl)).comp hs)

theorem samplerOutput_framed (kernel : Binary → Binary)
    (sample : Binary → Binary → Binary → Bool)
    (hkernel : ∀ clock seed item, kernel (pack clock (pack seed item)) = [sample clock seed item])
    (clock seed : Binary) (items : List Binary) :
    samplerOutput kernel (pack clock (pack (stream items) seed)) = sampleItems sample clock seed items := by
  let raw := pack clock (pack (stream items) seed)
  have hb : ∀ k, k ≤ items.length →
      ((items.take k).foldl (BinaryCappedFold.rawUpdate (streamUpdate kernel) clock)
        (pack seed [])).length ≤ (samplerCap raw).length := by
    intro k hk
    rw [foldl_streamUpdate kernel sample hkernel]
    simp only [pack,List.length_append,length_block,List.nil_append,
      sampleItems_length,samplerCap_length]
    have hd : (seed.drop ((items.take k).length*(clock.length+1))).length ≤ seed.length := by
      simp only [List.length_drop]
      omega
    have hi := BinaryFramedListFold.length_le_stream_length items
    have ht := List.length_take_le k items
    have hseed : seed.length ≤ raw.length := by
      simp only [raw,pack,List.length_append,length_block]
      omega
    have hitems : (stream items).length ≤ raw.length := by
      simp only [raw,pack,List.length_append,length_block]
      omega
    omega
  unfold samplerOutput
  simp only [firstPayload_pack,secondPayload_pack]
  rw [BinaryCappedFold.foldOutput_uncapped _ _ _ _ _ hb,
    foldl_streamUpdate kernel sample hkernel,secondPayload_pack,List.nil_append]

end
end AdditiveDichotomyRebuild.BinaryProductBernoulliSampler
