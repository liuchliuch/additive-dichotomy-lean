import AdditiveDichotomyRebuild.BinaryPauliEndpointAmplitudeMachine

/-! Original-instance endpoint adapters and quantitative correctness for
the actual normalized Hermitian Pauli coordinate evaluator. The label
encoding is precisely the signed Pauli circuit machine's two-bit codec. -/
namespace AdditiveDichotomyRebuild.BinaryPauliEndpointAmplitude
open GateSemantics ComputationalBitModel CommonUnaryFrame NativeFrameTowerTransport
open PauliSamplingCoordinates MonomialCircuitEstimator
open BinaryBlockDecoderMachine BinarySecondBlockDecoder
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)
open BinaryComplexFixedPrecision (Numerator value pairCodec)
open BinaryAlgebraicBasisSampling (endpointBits bitPolyTime_endpointBits endpointBits_encoded)
noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

theorem output_correct (V : UnaryFrame) (hV : AlgebraicFrame V) (clock : Binary)
    {n : ℕ} (x : Bits n) (p : Label n) :
    ∃ a : Numerator,
      output V hV (request clock (BinaryFiniteLocalPermutationCircuit.tupleCode x)
        (BinaryFiniteLocalPauliCircuit.tupleCode p)) = pairCodec.put a ∧
      ‖value a (clock.length+4)‖ ≤ 1 ∧
      ‖value a (clock.length+4)-endpointCoordinates V x p‖ ≤
        2*(n:ℝ)*(2:ℝ)^(-(clock.length:ℤ)) :=
  ⟨endpointNumerator V hV clock x p,output_request V hV clock x p,
    endpointNumerator_safe V hV clock x p⟩

def instanceOutput (outputSide : Bool) (V : UnaryFrame) (hV : AlgebraicFrame V)
    (bits : Binary) : Binary :=
  output V hV (request (clockField bits) (endpointBits outputSide (xField bits)) (pField bits))

theorem bitPolyTime_instanceOutput (outputSide : Bool) (V : UnaryFrame) (hV : AlgebraicFrame V) :
    BitPolyTime (instanceOutput outputSide V hV) := by
  have hi := bitPolyTime_clockField.pair
    (((bitPolyTime_endpointBits outputSide).comp bitPolyTime_xField).pair bitPolyTime_pField)
  unfold instanceOutput request
  simpa only [Function.comp_def,pack,binaryCodec] using (bitPolyTime_output V hV).comp hi

theorem instanceOutput_on_instance (outputSide : Bool) (V : UnaryFrame) (hV : AlgebraicFrame V)
    (clock : Binary) {S : Signature} (i : Instance S) (p : Label i.width) :
    instanceOutput outputSide V hV
      (request clock (encodeInstance i) (BinaryFiniteLocalPauliCircuit.tupleCode p)) =
      pairCodec.put (endpointNumerator V hV clock (if outputSide then i.output else i.input) p) := by
  simp only [instanceOutput,request,clockField,xField,pField,firstPayload_pack,secondPayload_pack,
    endpointBits_encoded]
  exact output_request V hV clock _ p

theorem instanceOutput_correct (outputSide : Bool) (V : UnaryFrame) (hV : AlgebraicFrame V)
    (clock : Binary) {S : Signature} (i : Instance S) (p : Label i.width) :
    ∃ a : Numerator,
      instanceOutput outputSide V hV
        (request clock (encodeInstance i) (BinaryFiniteLocalPauliCircuit.tupleCode p)) = pairCodec.put a ∧
      ‖value a (clock.length+4)‖ ≤ 1 ∧
      ‖value a (clock.length+4)-endpointCoordinates V (if outputSide then i.output else i.input) p‖ ≤
        2*(i.width:ℝ)*(2:ℝ)^(-(clock.length:ℤ)) :=
  ⟨endpointNumerator V hV clock _ p,instanceOutput_on_instance outputSide V hV clock i p,
    endpointNumerator_safe V hV clock _ p⟩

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
    {S : Signature} (i : Instance S) (p : Label i.width) :
    let raw := pack (encodeInstance i) (BinaryFiniteLocalPauliCircuit.tupleCode p)
    ∃ a : Numerator,
      nativeOutput outputSide V hV raw = pairCodec.put a ∧
      ‖value a (raw.length+4)‖ ≤ 1 ∧
      ‖value a (raw.length+4)-endpointCoordinates V (if outputSide then i.output else i.input) p‖ ≤
        2*(i.width:ℝ)*(2:ℝ)^(-(raw.length:ℤ)) := by
  dsimp only
  have h := instanceOutput_correct outputSide V hV
    (BinaryUnaryLengthMachine.lengthClock
      (pack (encodeInstance i) (BinaryFiniteLocalPauliCircuit.tupleCode p))) i p
  simpa only [nativeOutput,firstPayload_pack,secondPayload_pack,
    BinaryUnaryLengthMachine.lengthClock_length] using h

end
end AdditiveDichotomyRebuild.BinaryPauliEndpointAmplitude
