import AdditiveDichotomyRebuild.BinaryAlgebraicPauliSamplingEncoding
import AdditiveDichotomyRebuild.BinaryAlgebraicPauliSamplingCollapse

/-! Actual finite-bit sampling of the four-valued framed Pauli endpoint
coordinates of the original encoded instance. Three independent fixed
Bernoulli draws per wire are physically generated and deterministically
collapsed to the circuit machine's two-bit Pauli-label convention. -/
namespace AdditiveDichotomyRebuild.BinaryAlgebraicPauliSampling
open GateSemantics CommonUnaryFrame NativeFrameTowerTransport ComputationalBitModel
open BinaryProductBernoulliSampler DyadicSamplingApproximation PauliSamplingCoordinates
open BinaryBlockDecoderMachine BinarySecondBlockDecoder
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)
open BinaryFiniteLocalPauliCircuit (tupleCode)
noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

theorem collapseOutput_ofFn (n : ℕ) (bits : Fin (n*3) → Bool) :
    collapseOutput (List.ofFn bits) = tupleCode (labelProjection n bits) := by
  change collapseOutput (seedBits bits) = _
  rw [seedBits_blocks n 3 bits]
  have hh := collapseOutput_items (List.ofFn (fun i => blockEquiv n 3 bits i))
  simpa only [tupleCode,labelProjection,List.map_ofFn,Function.comp_def,seedBits] using hh

/-- Input format: `pack precisionClock (pack originalInstance randomWord)`.
No decoded integer controls the number of sampled coordinates. -/
def clockSampleOutput (V : UnaryFrame) (hV : AlgebraicFrame V) (side : Bool)
    (bits : Binary) : Binary :=
  collapseOutput (samplerOutput (tableKernel (probabilityTable V hV))
    (pack (firstPayload bits) (pack (instanceIndexStream side (firstPayload (secondPayload bits)))
      (secondPayload (secondPayload bits)))))

theorem bitPolyTime_clockSampleOutput (V : UnaryFrame) (hV : AlgebraicFrame V) (side : Bool) :
    BitPolyTime (clockSampleOutput V hV side) := by
  have hi := (bitPolyTime_instanceIndexStream side).comp
    (bitPolyTime_firstPayload.comp bitPolyTime_secondPayload)
  have hr := bitPolyTime_firstPayload.pair
    (hi.pair (bitPolyTime_secondPayload.comp bitPolyTime_secondPayload))
  unfold clockSampleOutput
  simpa only [Function.comp_def,pack,binaryCodec] using bitPolyTime_collapseOutput.comp
    ((bitPolyTime_samplerOutput (bitPolyTime_tableKernel (probabilityTable V hV))).comp hr)

/-- The unused suffix of the physical random word does not affect any
coordinate, including endpoints of width zero. -/
theorem clockSampleOutput_encoded_tail (V : UnaryFrame) (hV : AlgebraicFrame V)
    {S : Signature} (side : Bool) (i : Instance S) (clock tail : Binary)
    (seed : Seed ((i.width*3)*(clock.length+1))) :
    clockSampleOutput V hV side (pack clock (pack (encodeInstance i) (seedBits seed ++ tail))) =
      tupleCode (canonicalLabels V hV (if side then i.output else i.input) clock seed) := by
  simp only [clockSampleOutput,firstPayload_pack,secondPayload_pack,instanceIndexStream_encoded V hV]
  rw [samplerOutput_table_seedBank]
  change collapseOutput (List.ofFn (canonicalTableOutput (probabilityTable V hV) clock (i.width*3)
    (parameterIndices V hV (if side then i.output else i.input)) seed)) = _
  rw [collapseOutput_ofFn]
  rfl

theorem clockSampleOutput_encoded (V : UnaryFrame) (hV : AlgebraicFrame V)
    {S : Signature} (side : Bool) (i : Instance S) (clock : Binary)
    (seed : Seed ((i.width*3)*(clock.length+1))) :
    clockSampleOutput V hV side (pack clock (pack (encodeInstance i) (seedBits seed))) =
      tupleCode (canonicalLabels V hV (if side then i.output else i.input) clock seed) := by
  simpa only [List.append_nil] using clockSampleOutput_encoded_tail V hV side i clock [] seed

/-- The semantic output law of the same physical program has the exact
Pauli squared-coordinate target, with error at most three Bernoulli
rounding errors per original wire. -/
theorem clockSampleOutput_law_tv_le (V : UnaryFrame) (hV : AlgebraicFrame V)
    {S : Signature} (side : Bool) (i : Instance S) (clock : Binary) :
    (outputLaw ((i.width*3)*(clock.length+1))
      (canonicalLabels V hV (if side then i.output else i.input) clock)).tv
      (endpointLaw V (if side then i.output else i.input)) ≤
        3*(i.width:ℝ)*(2:ℝ)^(-(clock.length:ℤ)) :=
  canonicalLabels_tv_le V hV _ clock

/-- The consumed fair-bank size is bounded by a fixed polynomial in the
actual framed request length. Width is bounded by the original physical
endpoint encoding, rather than a decoded binary-number budget. -/
theorem usedCoins_le_request {S : Signature} (i : Instance S) (clock : Binary) :
    (i.width*3)*(clock.length+1) ≤
      3*(pack clock (encodeInstance i)).length*((pack clock (encodeInstance i)).length+1) := by
  have hw := ComputationalBitModel.width_le_encoding_length i
  have hn : i.width ≤ (pack clock (encodeInstance i)).length := by
    simp only [pack,List.length_append,length_block]
    omega
  have hm : clock.length ≤ (pack clock (encodeInstance i)).length := by
    simp only [pack,List.length_append,length_block]
    omega
  have hh := Nat.mul_le_mul_left 3 (Nat.mul_le_mul hn (Nat.add_le_add_right hm 1))
  nlinarith

end
end AdditiveDichotomyRebuild.BinaryAlgebraicPauliSampling
