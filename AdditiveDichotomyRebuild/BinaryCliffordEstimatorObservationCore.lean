import AdditiveDichotomyRebuild.BinaryCliffordEstimatorSign
import AdditiveDichotomyRebuild.CliffordEstimatorNumerator
import AdditiveDichotomyRebuild.BinaryPauliEndpointAmplitude
import AdditiveDichotomyRebuild.BinaryMonomialObservation

/-! Composition of an actual signed Pauli action program with the two
actual endpoint-coordinate evaluators and the bounded quotient machine.
This core is instantiated by the native signed circuit machine below. -/
namespace AdditiveDichotomyRebuild.BinaryCliffordEstimator
open GateSemantics ComputationalBitModel NativeFrameTowerTransport CliffordCircuitEstimator
open PauliSamplingCoordinates CliffordEstimatorNumerator
open BinaryBlockDecoderMachine BinarySecondBlockDecoder
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)
open BinaryComplexFixedPrecision (Numerator pairCodec)
open BinaryAlgebraicComplexFixedPrecision (targetClock bitPolyTime_targetClock targetClock_length)
noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

def request (clock description configuration : Binary) : Binary := pack clock (pack description configuration)
def clockField (bits : Binary) : Binary := firstPayload bits
def descriptionField (bits : Binary) : Binary := firstPayload (secondPayload bits)
def configurationField (bits : Binary) : Binary := secondPayload (secondPayload bits)

theorem bitPolyTime_clockField : BitPolyTime clockField := bitPolyTime_firstPayload
theorem bitPolyTime_descriptionField : BitPolyTime descriptionField := bitPolyTime_firstPayload.comp bitPolyTime_secondPayload
theorem bitPolyTime_configurationField : BitPolyTime configurationField := bitPolyTime_secondPayload.comp bitPolyTime_secondPayload

def actionResult (action : Binary → Binary) (bits : Binary) : Binary :=
  action (pack (descriptionField bits) (configurationField bits))

theorem bitPolyTime_actionResult {action : Binary → Binary} (ha : BitPolyTime action) :
    BitPolyTime (actionResult action) := by
  unfold actionResult
  simpa only [Function.comp_def,pack,binaryCodec] using
    ha.comp (bitPolyTime_descriptionField.pair bitPolyTime_configurationField)

def endpointA (V : UnaryFrame) (hV : AlgebraicFrame V) : Binary → Binary :=
  BinaryPauliEndpointAmplitude.instanceOutput false V hV

theorem bitPolyTime_endpointA (V : UnaryFrame) (hV : AlgebraicFrame V) :
    BitPolyTime (endpointA V hV) := BinaryPauliEndpointAmplitude.bitPolyTime_instanceOutput false V hV

def endpointB (action : Binary → Binary) (V : UnaryFrame) (hV : AlgebraicFrame V)
    (bits : Binary) : Binary :=
  BinaryPauliEndpointAmplitude.instanceOutput true V hV
    (request (clockField bits) (descriptionField bits) (firstPayload (actionResult action bits)))

theorem bitPolyTime_endpointB {action : Binary → Binary} (ha : BitPolyTime action)
    (V : UnaryFrame) (hV : AlgebraicFrame V) : BitPolyTime (endpointB action V hV) := by
  have hi := bitPolyTime_clockField.pair (bitPolyTime_descriptionField.pair
    (bitPolyTime_firstPayload.comp (bitPolyTime_actionResult ha)))
  unfold endpointB request
  simpa only [Function.comp_def,pack,binaryCodec] using
    (BinaryPauliEndpointAmplitude.bitPolyTime_instanceOutput true V hV).comp hi

def phaseOutput (action : Binary → Binary) (bits : Binary) : Binary :=
  signOutput (pack (clockField bits) (secondPayload (actionResult action bits)))

theorem bitPolyTime_phaseOutput {action : Binary → Binary} (ha : BitPolyTime action) :
    BitPolyTime (phaseOutput action) := by
  unfold phaseOutput
  simpa only [Function.comp_def,pack,binaryCodec] using bitPolyTime_signOutput.comp
    (bitPolyTime_clockField.pair (bitPolyTime_secondPayload.comp (bitPolyTime_actionResult ha)))

def ratioInput (action : Binary → Binary) (V : UnaryFrame) (hV : AlgebraicFrame V)
    (bits : Binary) : Binary :=
  pack (targetClock (clockField bits))
    (pack (endpointA V hV bits) (pack (endpointB action V hV bits) (phaseOutput action bits)))

theorem bitPolyTime_ratioInput {action : Binary → Binary} (ha : BitPolyTime action)
    (V : UnaryFrame) (hV : AlgebraicFrame V) : BitPolyTime (ratioInput action V hV) := by
  unfold ratioInput
  simpa only [Function.comp_def,pack,binaryCodec] using
    (bitPolyTime_targetClock.comp bitPolyTime_clockField).pair
      ((bitPolyTime_endpointA V hV).pair ((bitPolyTime_endpointB ha V hV).pair (bitPolyTime_phaseOutput ha)))

def observationWithAction (action : Binary → Binary) (V : UnaryFrame) (hV : AlgebraicFrame V) : Binary → Binary :=
  BinaryMonomialObservation.sampleItemOutput ∘ BinaryMixtureRatio.output ∘ ratioInput action V hV

theorem bitPolyTime_observationWithAction {action : Binary → Binary} (ha : BitPolyTime action)
    (V : UnaryFrame) (hV : AlgebraicFrame V) : BitPolyTime (observationWithAction action V hV) :=
  BinaryMonomialObservation.bitPolyTime_sampleItemOutput.comp
    (BinaryMixtureRatio.bitPolyTime_output.comp (bitPolyTime_ratioInput ha V hV))

attribute [local irreducible] BinaryPauliEndpointAmplitude.instanceOutput
attribute [local irreducible] BinaryPauliEndpointAmplitude.endpointNumerator
attribute [local irreducible] phaseNumerator signOutput

/-- Numerical semantics of this concrete composition. The action equality
is subsequently discharged by actual native signed propagation. -/
theorem observationWithAction_on_instance (action : Binary → Binary)
    (G : GateLibrary) (V : UnaryFrame) (h : LibraryCliffordIn G V) (hV : AlgebraicFrame V)
    (clock : Binary) (i : Instance (nativeSignature G)) (p : Label i.width) (negative : Bool)
    (hact : action (pack (encodeInstance i) (BinaryFiniteLocalPauliCircuit.tupleCode p)) =
      pack (BinaryFiniteLocalPauliCircuit.tupleCode (circuitPermutation V h i.circuit p)) [negative])
    (hsign : signValue negative = circuitPhase V h i.circuit p) :
    observationWithAction action V hV (request clock (encodeInstance i) (BinaryFiniteLocalPauliCircuit.tupleCode p)) =
      BinaryEmpiricalMeanEstimator.sampleItem
        (CliffordEstimatorNumerator.sampleNumerator G V h hV clock i.circuit i.input i.output p) := by
  have hr : actionResult action (request clock (encodeInstance i) (BinaryFiniteLocalPauliCircuit.tupleCode p)) =
      pack (BinaryFiniteLocalPauliCircuit.tupleCode (circuitPermutation V h i.circuit p)) [negative] := by
    simpa only [actionResult,request,descriptionField,configurationField,firstPayload_pack,secondPayload_pack] using hact
  have ha : endpointA V hV (request clock (encodeInstance i) (BinaryFiniteLocalPauliCircuit.tupleCode p)) =
      pairCodec.put (BinaryPauliEndpointAmplitude.endpointNumerator V hV clock i.input p) := by
    simpa only [endpointA,request,BinaryPauliEndpointAmplitude.request,Bool.false_eq_true,ite_false] using
      BinaryPauliEndpointAmplitude.instanceOutput_on_instance false V hV clock i p
  have hb : endpointB action V hV (request clock (encodeInstance i) (BinaryFiniteLocalPauliCircuit.tupleCode p)) =
      pairCodec.put (BinaryPauliEndpointAmplitude.endpointNumerator V hV clock i.output
        (circuitPermutation V h i.circuit p)) := by
    unfold endpointB
    rw [hr,firstPayload_pack]
    simpa only [clockField,descriptionField,request,firstPayload_pack,secondPayload_pack,
      BinaryPauliEndpointAmplitude.request,ite_true] using
      BinaryPauliEndpointAmplitude.instanceOutput_on_instance true V hV clock i (circuitPermutation V h i.circuit p)
  have hw : phaseOutput action (request clock (encodeInstance i) (BinaryFiniteLocalPauliCircuit.tupleCode p)) =
      pairCodec.put (phaseNumerator G V h clock i.circuit p) := by
    unfold phaseOutput
    rw [hr,secondPayload_pack]
    simp only [clockField,request,firstPayload_pack]
    rw [signOutput_encoded,signNumerator_eq_phaseNumerator G V h clock i.circuit p negative hsign]
  have hratio : ratioInput action V hV (request clock (encodeInstance i) (BinaryFiniteLocalPauliCircuit.tupleCode p)) =
      BinaryMixtureRatio.request (targetClock clock)
        (BinaryPauliEndpointAmplitude.endpointNumerator V hV clock i.input p)
        (BinaryPauliEndpointAmplitude.endpointNumerator V hV clock i.output (circuitPermutation V h i.circuit p))
        (phaseNumerator G V h clock i.circuit p) := by
    unfold ratioInput
    rw [ha,hb,hw]
    simp only [clockField,request,firstPayload_pack]
    rfl
  rw [observationWithAction,Function.comp_apply,Function.comp_apply,hratio,BinaryMixtureRatio.output_request,
    BinaryMonomialObservation.sampleItemOutput_pairCodec,targetClock_length]
  rfl

end
end AdditiveDichotomyRebuild.BinaryCliffordEstimator
