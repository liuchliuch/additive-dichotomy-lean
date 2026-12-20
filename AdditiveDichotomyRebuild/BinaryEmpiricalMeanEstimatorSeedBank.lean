import AdditiveDichotomyRebuild.BinaryEmpiricalMeanEstimatorConcentration
import AdditiveDichotomyRebuild.BinaryProductBernoulliSamplerSeeds

/-! A variable-width physical seed bank and actual repeated sampling.
Input is `pack config (pack widthClock (pack countClock randomWord))`.
The bank copier consumes one consecutive random block per count token and
frames the request `pack config seedBlock` for the supplied actual sampler.
Both the sampler runtime and all copying costs are charged. -/
namespace AdditiveDichotomyRebuild.BinaryEmpiricalMeanEstimator

open ComputationalBitModel BinaryBlockDecoderMachine BinarySecondBlockDecoder
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)
open BinaryNaturalDivision (bitPolyTime_const)
open BinaryFramedListFold (stream)

set_option backward.isDefEq.respectTransparency false

def bankState (c w s o : Binary) : Binary := pack c (pack w (pack s o))
def bankConfig (bits : Binary) : Binary := firstPayload bits
def bankWidth (bits : Binary) : Binary := firstPayload (secondPayload bits)
def bankSeed (bits : Binary) : Binary := firstPayload (secondPayload (secondPayload bits))
def bankOut (bits : Binary) : Binary := secondPayload (secondPayload (secondPayload bits))

@[simp] theorem bankConfig_state (c w s o : Binary) : bankConfig (bankState c w s o) = c := by
  simp [bankConfig, bankState]
@[simp] theorem bankWidth_state (c w s o : Binary) : bankWidth (bankState c w s o) = w := by
  simp [bankWidth, bankState]
@[simp] theorem bankSeed_state (c w s o : Binary) : bankSeed (bankState c w s o) = s := by
  simp [bankSeed, bankState]
@[simp] theorem bankOut_state (c w s o : Binary) : bankOut (bankState c w s o) = o := by
  simp [bankOut, bankState]

theorem bankState_length (c w s o : Binary) :
    (bankState c w s o).length = 2*c.length + 4*w.length + 8*s.length + 8*o.length + 14 := by
  simp only [bankState, pack, List.length_append, length_block]
  omega

theorem bitPolyTime_bankConfig : BitPolyTime bankConfig := bitPolyTime_firstPayload
theorem bitPolyTime_bankWidth : BitPolyTime bankWidth :=
  bitPolyTime_firstPayload.comp bitPolyTime_secondPayload
theorem bitPolyTime_bankSeed : BitPolyTime bankSeed :=
  bitPolyTime_firstPayload.comp (bitPolyTime_secondPayload.comp bitPolyTime_secondPayload)
theorem bitPolyTime_bankOut : BitPolyTime bankOut :=
  bitPolyTime_secondPayload.comp (bitPolyTime_secondPayload.comp bitPolyTime_secondPayload)

theorem bitPolyTime_bankState {c w s o : Binary → Binary}
    (hc : BitPolyTime c) (hw : BitPolyTime w) (hs : BitPolyTime s) (ho : BitPolyTime o) :
    BitPolyTime (fun bits => bankState (c bits) (w bits) (s bits) (o bits)) := by
  simpa only [bankState, pack, binaryCodec] using hc.pair (hw.pair (hs.pair ho))

def bankStep (bits : Binary) : Binary :=
  bankState (bankConfig bits) (bankWidth bits)
    (BinaryUnaryLengthMachine.dropByLength (pack (bankSeed bits) (bankWidth bits)))
    (bankOut bits ++ block (pack (bankConfig bits)
      (BinaryTakeByLength.takeByLength (pack (bankSeed bits) (bankWidth bits)))))

theorem bitPolyTime_bankStep : BitPolyTime bankStep := by
  have hsw := bitPolyTime_bankSeed.pair bitPolyTime_bankWidth
  have ht := BinaryTakeByLength.bitPolyTime_takeByLength.comp hsw
  have hd := BinaryUnaryLengthMachine.bitPolyTime_dropByLength.comp hsw
  have hreq := BinaryCodecMachine.bitPolyTime_block.comp (bitPolyTime_bankConfig.pair ht)
  unfold bankStep
  simpa only [Function.comp_def, pack, binaryCodec] using
    bitPolyTime_bankState bitPolyTime_bankConfig bitPolyTime_bankWidth hd
      (bitPolyTime_bankOut.append hreq)

@[simp] theorem bankStep_state (c w s o : Binary) :
    bankStep (bankState c w s o) = bankState c w (s.drop w.length)
      (o ++ block (pack c (s.take w.length))) := by
  simp only [bankStep, bankConfig_state, bankWidth_state, bankSeed_state, bankOut_state,
    BinaryUnaryLengthMachine.dropByLength_pack, BinaryTakeByLength.takeByLength_pack]

def bankPotential (bits : Binary) : ℕ :=
  (bankConfig bits).length + (bankWidth bits).length +
    (bankSeed bits).length + (bankOut bits).length

@[simp] theorem bankPotential_state (c w s o : Binary) :
    bankPotential (bankState c w s o) = c.length+w.length+s.length+o.length := by
  simp only [bankPotential, bankConfig_state, bankWidth_state, bankSeed_state, bankOut_state]

theorem bankConfig_step (bits : Binary) : bankConfig (bankStep bits) = bankConfig bits := by
  simp only [bankStep, bankConfig_state]
theorem bankWidth_step (bits : Binary) : bankWidth (bankStep bits) = bankWidth bits := by
  simp only [bankStep, bankWidth_state]

theorem bankPotential_step (bits : Binary) :
    bankPotential (bankStep bits) ≤ bankPotential bits +
      4 * (bankConfig bits).length + 4 * (bankWidth bits).length + 5 := by
  have ht : ((bankSeed bits).take (bankWidth bits).length).length ≤ (bankWidth bits).length :=
    List.length_take_le _ _
  rw [bankStep, bankPotential_state]
  rw [BinaryUnaryLengthMachine.dropByLength_pack, BinaryTakeByLength.takeByLength_pack]
  simp only [pack, List.length_append, length_block,
    List.length_drop, bankPotential]
  omega

theorem bank_iterate_fields (bits : Binary) (k : ℕ) :
    bankConfig (bankStep^[k] bits) = bankConfig bits ∧
    bankWidth (bankStep^[k] bits) = bankWidth bits ∧
    bankPotential (bankStep^[k] bits) ≤ bankPotential bits +
      k * (4 * (bankConfig bits).length + 4 * (bankWidth bits).length + 5) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      rw [bankConfig_step, bankWidth_step]
      refine ⟨ih.1, ih.2.1, ?_⟩
      have h := bankPotential_step (bankStep^[k] bits)
      rw [ih.1, ih.2.1] at h
      nlinarith [ih.2.2]

theorem bankPotential_le (bits : Binary) : bankPotential bits ≤ 4 * bits.length := by
  have hf := BinaryNaturalPower.firstPayload_length_le
  have hs := BinaryNaturalPower.secondPayload_length_le
  have hc := hf bits
  have hw := (hf _).trans (hs bits)
  have hseed := (hf _).trans ((hs _).trans (hs bits))
  have ho := (hs _).trans ((hs _).trans (hs bits))
  unfold bankPotential bankConfig bankWidth bankSeed bankOut
  omega

theorem bankStep_length (bits : Binary) :
    (bankStep bits).length ≤ 8 * bankPotential (bankStep bits) + 14 := by
  rw [bankStep, bankState_length, bankPotential_state]
  omega

theorem bankStep_intermediateSize :
    PolynomialIntermediateSize bankStep (64 * Polynomial.X ^ 2 + 72 * Polynomial.X + 14) := by
  intro bits count stage hstage
  have hc : (bankConfig bits).length ≤ bits.length := BinaryNaturalPower.firstPayload_length_le bits
  have hw : (bankWidth bits).length ≤ bits.length :=
    (BinaryNaturalPower.firstPayload_length_le _).trans (BinaryNaturalPower.secondPayload_length_le bits)
  have hp := bankPotential_le bits
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_ofNat]
  cases stage with
  | zero => simp; nlinarith
  | succ k =>
      have hl := bankStep_length (bankStep^[k] bits)
      have hi := (bank_iterate_fields bits (k+1)).2.2
      rw [Function.iterate_succ_apply'] at hi ⊢
      nlinarith

def frameSeedBank (bits : Binary) : Binary :=
  bankOut (unaryIteration bankStep
    (pack (bankState (bankConfig bits) (bankWidth bits) (bankOut bits) []) (bankSeed bits)))

theorem bitPolyTime_frameSeedBank : BitPolyTime frameSeedBank := by
  have hinit := bitPolyTime_bankState bitPolyTime_bankConfig bitPolyTime_bankWidth
    bitPolyTime_bankOut (bitPolyTime_const [])
  have hl := bitPolyTime_bankStep.unaryIteration _ bankStep_intermediateSize
  unfold frameSeedBank
  simpa only [Function.comp_def, pack, binaryCodec] using
    bitPolyTime_bankOut.comp (hl.comp (hinit.pair bitPolyTime_bankSeed))

theorem bankStep_iterate_blocks (c w tail out : Binary) (blocks : List Binary)
    (hw : ∀ b ∈ blocks, b.length = w.length) :
    bankStep^[blocks.length] (bankState c w (blocks.flatten ++ tail) out) =
      bankState c w tail (out ++ stream (blocks.map (pack c))) := by
  induction blocks generalizing out with
  | nil => simp
  | cons b blocks ih =>
      have hb := hw b (by simp)
      simp only [List.length_cons, Function.iterate_succ_apply, List.flatten_cons,
        List.append_assoc, bankStep_state]
      rw [← hb, List.drop_left, List.take_left]
      rw [ih _ (fun d hd => hw d (by simp [hd]))]
      simp only [List.map_cons, BinaryFramedListFold.stream_cons, List.append_assoc]

def repeatSamples (sampler : Binary → Binary) (bits : Binary) : Binary :=
  BinaryFramedListFold.mapStream sampler (frameSeedBank bits)

theorem bitPolyTime_repeatSamples {sampler : Binary → Binary} (hs : BitPolyTime sampler) :
    BitPolyTime (repeatSamples sampler) := by
  unfold repeatSamples
  simpa only [Function.comp_def] using
    (BinaryFramedListFold.bitPolyTime_mapStream hs).comp bitPolyTime_frameSeedBank

theorem frameSeedBank_blocks (c w count tail : Binary) (blocks : List Binary)
    (hw : ∀ b ∈ blocks, b.length = w.length) (hcount : count.length = blocks.length) :
    frameSeedBank (pack c (pack w (pack count (blocks.flatten ++ tail)))) =
      stream (blocks.map (pack c)) := by
  simp only [frameSeedBank, bankConfig, bankWidth, bankSeed, bankOut,
    firstPayload_pack, secondPayload_pack, unaryIteration, hcount]
  rw [bankStep_iterate_blocks c w tail [] blocks hw]
  change bankOut (bankState c w tail ([] ++ stream (blocks.map (pack c)))) = _
  simp only [bankOut_state, List.nil_append]

theorem repeatSamples_blocks (sampler : Binary → Binary) (c w count tail : Binary)
    (blocks : List Binary) (hw : ∀ b ∈ blocks, b.length = w.length)
    (hcount : count.length = blocks.length) :
    repeatSamples sampler (pack c (pack w (pack count (blocks.flatten ++ tail)))) =
      stream (blocks.map (fun seed => sampler (pack c seed))) := by
  rw [repeatSamples, frameSeedBank_blocks c w count tail blocks hw hcount,
    BinaryFramedListFold.mapStream_stream]
  simp only [List.map_map, Function.comp_def]

theorem repeatSamples_fairSeed (sampler : Binary → Binary) (c w count tail : Binary)
    (seed : Seed (count.length * w.length)) :
    repeatSamples sampler (pack c (pack w (pack count (seedBits seed ++ tail)))) =
      stream (List.ofFn (fun j => sampler (pack c
        (seedBits (BinaryProductBernoulliSampler.blockEquiv count.length w.length seed j))))) := by
  rw [BinaryProductBernoulliSampler.seedBits_blocks]
  rw [repeatSamples_blocks sampler c w count tail _
    (by intro b hb; obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hb; simp [seedBits]) (by simp)]
  simp only [List.map_ofFn, Function.comp_def]

end AdditiveDichotomyRebuild.BinaryEmpiricalMeanEstimator
