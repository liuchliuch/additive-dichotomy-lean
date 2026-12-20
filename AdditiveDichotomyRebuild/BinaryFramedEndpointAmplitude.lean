import AdditiveDichotomyRebuild.BinaryFramedEndpointAmplitudeMachine

/-! Correctness of the actual framed endpoint amplitude machine, including
selection of either endpoint from the original encoded circuit instance. -/
namespace AdditiveDichotomyRebuild.BinaryFramedEndpointAmplitude
open GateSemantics ComputationalBitModel CommonUnaryFrame NativeFrameTowerTransport
open MonomialCircuitEstimator
open BinaryBlockDecoderMachine BinarySecondBlockDecoder
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)
open BinaryComplexFixedPrecision (Numerator value pairCodec)
open BinaryFiniteLocalPermutationCircuit (tupleCode)
open BinaryAlgebraicBasisSampling (endpointBits bitPolyTime_endpointBits endpointBits_encoded)
noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

theorem output_correct (V : UnaryFrame) (hV : AlgebraicFrame V) (clock : Binary)
    {n : ℕ} (x z : Bits n) :
    ∃ a : Numerator,
      output V hV (request clock (tupleCode x) (tupleCode z)) = pairCodec.put a ∧
      ‖value a (clock.length+4)‖ ≤ 1 ∧
      ‖value a (clock.length+4) - framedEndpoint V x z‖ ≤
        2*(n:ℝ)*(2:ℝ)^(-(clock.length:ℤ)) :=
  ⟨endpointNumerator V hV clock x z,output_request V hV clock x z,
    endpointNumerator_safe V hV clock x z⟩

/-- Request format: precision word, original circuit description, and the
sampled complete configuration word. The endpoint selector is fixed. -/
def instanceOutput (outputSide : Bool) (V : UnaryFrame) (hV : AlgebraicFrame V)
    (bits : Binary) : Binary :=
  output V hV (request (clockField bits) (endpointBits outputSide (xField bits)) (zField bits))

theorem bitPolyTime_instanceOutput (outputSide : Bool) (V : UnaryFrame) (hV : AlgebraicFrame V) :
    BitPolyTime (instanceOutput outputSide V hV) := by
  have hi := bitPolyTime_clockField.pair
    (((bitPolyTime_endpointBits outputSide).comp bitPolyTime_xField).pair bitPolyTime_zField)
  unfold instanceOutput request
  simpa only [Function.comp_def,pack,binaryCodec] using (bitPolyTime_output V hV).comp hi

theorem instanceOutput_on_instance (outputSide : Bool) (V : UnaryFrame) (hV : AlgebraicFrame V)
    (clock : Binary) {S : Signature} (i : Instance S) (z : Bits i.width) :
    instanceOutput outputSide V hV (request clock (encodeInstance i) (tupleCode z)) =
      pairCodec.put (endpointNumerator V hV clock (if outputSide then i.output else i.input) z) := by
  simp only [instanceOutput,request,clockField,xField,zField,firstPayload_pack,secondPayload_pack,
    endpointBits_encoded]
  exact output_request V hV clock _ z

theorem instanceOutput_correct (outputSide : Bool) (V : UnaryFrame) (hV : AlgebraicFrame V)
    (clock : Binary) {S : Signature} (i : Instance S) (z : Bits i.width) :
    ∃ a : Numerator,
      instanceOutput outputSide V hV (request clock (encodeInstance i) (tupleCode z)) = pairCodec.put a ∧
      ‖value a (clock.length+4)‖ ≤ 1 ∧
      ‖value a (clock.length+4) - framedEndpoint V (if outputSide then i.output else i.input) z‖ ≤
        2*(i.width:ℝ)*(2:ℝ)^(-(clock.length:ℤ)) :=
  ⟨endpointNumerator V hV clock _ z,instanceOutput_on_instance outputSide V hV clock i z,
    endpointNumerator_safe V hV clock _ z⟩

/-- The actual raw request itself supplies the precision budget. -/
def nativeOutput (outputSide : Bool) (V : UnaryFrame) (hV : AlgebraicFrame V)
    (bits : Binary) : Binary :=
  instanceOutput outputSide V hV
    (request (BinaryUnaryLengthMachine.lengthClock bits) (firstPayload bits) (secondPayload bits))

theorem bitPolyTime_nativeOutput (outputSide : Bool) (V : UnaryFrame) (hV : AlgebraicFrame V) :
    BitPolyTime (nativeOutput outputSide V hV) := by
  have hi := BinaryUnaryLengthMachine.bitPolyTime_lengthClock.pair
    (bitPolyTime_firstPayload.pair bitPolyTime_secondPayload)
  unfold nativeOutput request
  simpa only [Function.comp_def,pack,binaryCodec] using
    (bitPolyTime_instanceOutput outputSide V hV).comp hi

theorem nativeOutput_correct (outputSide : Bool) (V : UnaryFrame) (hV : AlgebraicFrame V)
    {S : Signature} (i : Instance S) (z : Bits i.width) :
    let raw := pack (encodeInstance i) (tupleCode z)
    ∃ a : Numerator,
      nativeOutput outputSide V hV raw = pairCodec.put a ∧
      ‖value a (raw.length+4)‖ ≤ 1 ∧
      ‖value a (raw.length+4) - framedEndpoint V (if outputSide then i.output else i.input) z‖ ≤
        2*(i.width:ℝ)*(2:ℝ)^(-(raw.length:ℤ)) := by
  dsimp only
  have h := instanceOutput_correct outputSide V hV
    (BinaryUnaryLengthMachine.lengthClock (pack (encodeInstance i) (tupleCode z))) i z
  simpa only [nativeOutput,firstPayload_pack,secondPayload_pack,
    BinaryUnaryLengthMachine.lengthClock_length] using h

end
end AdditiveDichotomyRebuild.BinaryFramedEndpointAmplitude
