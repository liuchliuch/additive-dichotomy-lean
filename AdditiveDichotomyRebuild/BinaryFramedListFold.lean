import AdditiveDichotomyRebuild.BinaryFramedListFoldCore
import AdditiveDichotomyRebuild.BinaryConditionalMachine

/-! Actual polynomial-time list folding. Parsing, the exhausted-stream
test, item updates, framing, and all unary-loop transfers are actual finite
machines. Intermediate-size requirements are stated as numerical growth
bounds on the accumulator, and proved internally for the map construction. -/
namespace AdditiveDichotomyRebuild.BinaryFramedListFold

set_option backward.isDefEq.respectTransparency false

open ComputationalBitModel BinaryBlockDecoderMachine BinarySecondBlockDecoder
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)
open BinaryNaturalDivision (bitPolyTime_const)

theorem bitPolyTime_step {f : Binary → Binary} (hf : BitPolyTime f) : BitPolyTime (step f) := by
  unfold step
  have hpred := BinaryConditionalMachine.bitPolyTime_eq_nil.comp bitPolyTime_secondPayload
  have hhalt := bitPolyTime_firstPayload.pair (bitPolyTime_const [])
  have hupdate := hf.comp
    (bitPolyTime_firstPayload.pair (bitPolyTime_firstPayload.comp bitPolyTime_secondPayload))
  have hnext := hupdate.pair (bitPolyTime_afterFirstBlock.comp bitPolyTime_secondPayload)
  simpa only [Function.comp_def, pack, binaryCodec] using hpred.ite hhalt hnext

theorem bitPolyTime_foldStream {f : Binary → Binary} (hf : BitPolyTime f)
    {p : Polynomial ℕ} (hgrowth : PolynomialAccumulatorGrowth f p) :
    BitPolyTime (foldStream f) := by
  unfold foldStream
  have hloop := (bitPolyTime_step hf).unaryIteration (polynomialGrowthSize p)
    (intermediateSize_polynomialGrowth hgrowth)
  have hclock := BinaryUnaryLengthMachine.bitPolyTime_lengthClock.comp bitPolyTime_secondPayload
  have h := bitPolyTime_firstPayload.comp (hloop.comp (bitPolyTime_id.pair hclock))
  simpa only [Function.comp_def, id_eq, pack, binaryCodec] using h

theorem bitPolyTime_foldStream_linear {f : Binary → Binary} (hf : BitPolyTime f)
    {C : ℕ} (hgrowth : LinearAccumulatorGrowth f C) (hC : 1 ≤ C) :
    BitPolyTime (foldStream f) := by
  unfold foldStream
  have hloop := (bitPolyTime_step hf).unaryIteration (sizePolynomial C)
    (intermediateSize hgrowth hC)
  have hclock := BinaryUnaryLengthMachine.bitPolyTime_lengthClock.comp bitPolyTime_secondPayload
  have h := bitPolyTime_firstPayload.comp (hloop.comp (bitPolyTime_id.pair hclock))
  simpa only [Function.comp_def, id_eq, pack, binaryCodec] using h

def mapUpdate (g : Binary → Binary) (bits : Binary) : Binary :=
  firstPayload bits ++ block (g (secondPayload bits))

theorem bitPolyTime_mapUpdate {g : Binary → Binary} (hg : BitPolyTime g) :
    BitPolyTime (mapUpdate g) :=
  bitPolyTime_firstPayload.append
    (BinaryCodecMachine.bitPolyTime_block.comp (hg.comp bitPolyTime_secondPayload))

theorem mapUpdate_polynomialGrowth {g : Binary → Binary} (hg : BitPolyTime g) :
    ∃ p : Polynomial ℕ, PolynomialAccumulatorGrowth (mapUpdate g) p := by
  obtain ⟨p, hp⟩ := hg.output_length_bound
  refine ⟨2*p+1, ?_⟩
  intro acc item
  simp only [mapUpdate, firstPayload_pack, secondPayload_pack, List.length_append,
    length_block, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
    Polynomial.eval_one]
  have h := hp item
  omega

theorem foldl_mapUpdate (g : Binary → Binary) (items : List Binary) (acc : Binary) :
    items.foldl (fun a item => mapUpdate g (pack a item)) acc =
      acc ++ stream (items.map g) := by
  induction items generalizing acc with
  | nil => simp
  | cons item items ih =>
    rw [List.foldl_cons, ih]
    simp only [mapUpdate, firstPayload_pack, secondPayload_pack,
      List.map_cons, stream_cons, List.append_assoc]

/-- Map every physically present escaped block. A malformed trailing block
is handled by the total parsers; no binary item counter drives the loop. -/
def mapStream (g : Binary → Binary) (bits : Binary) : Binary :=
  foldStream (mapUpdate g) (pack [] bits)

theorem bitPolyTime_mapStream {g : Binary → Binary} (hg : BitPolyTime g) :
    BitPolyTime (mapStream g) := by
  unfold mapStream
  obtain ⟨p,hp⟩ := mapUpdate_polynomialGrowth hg
  have h := (bitPolyTime_foldStream (bitPolyTime_mapUpdate hg) hp).comp
    ((bitPolyTime_const []).pair bitPolyTime_id)
  simpa only [Function.comp_def, id_eq, pack, binaryCodec] using h

@[simp] theorem mapStream_stream (g : Binary → Binary) (items : List Binary) :
    mapStream g (stream items) = stream (items.map g) := by
  simp only [mapStream, foldStream_pack, foldl_mapUpdate, List.nil_append]

/-- Preserve the list-length prefix and transform the following item stream.
Every raw input has a certified execution, even if its claimed count is
exponentially larger than its physical length. -/
def mapListOutput (g : Binary → Binary) (bits : Binary) : Binary :=
  block (firstPayload bits) ++ mapStream g (afterFirstBlock bits)

theorem bitPolyTime_mapListOutput {g : Binary → Binary} (hg : BitPolyTime g) :
    BitPolyTime (mapListOutput g) :=
  (BinaryCodecMachine.bitPolyTime_block.comp bitPolyTime_firstPayload).append
    ((bitPolyTime_mapStream hg).comp bitPolyTime_afterFirstBlock)

theorem mapListOutput_on_encoded (g : Binary → Binary) (items : List Binary) :
    mapListOutput g (binaryCodec.list.put items) = binaryCodec.list.put (items.map g) := by
  change mapListOutput g (block (Computability.encodeNat items.length) ++ stream items) = _
  simp only [mapListOutput, firstPayload_block_append, afterFirstBlock_block_append,
    mapStream_stream, Codec.list, natCodec, List.length_map]
  rfl

theorem mapListOutput_decodes (g : Binary → Binary) (items : List Binary) :
    binaryCodec.list.decode (mapListOutput g (binaryCodec.list.put items)) =
      some (items.map g) := by
  rw [mapListOutput_on_encoded]
  exact Codec.decode_put _ _

end AdditiveDichotomyRebuild.BinaryFramedListFold
