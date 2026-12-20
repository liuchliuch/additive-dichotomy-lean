import AdditiveDichotomyRebuild.MonomialEstimatorNumerator
import AdditiveDichotomyRebuild.BinaryFramedEndpointAmplitude
import AdditiveDichotomyRebuild.BinaryMixtureRatioMachine
import AdditiveDichotomyRebuild.BinaryEmpiricalMeanEstimatorComplex

/-! One actual bounded observation of a monomial-circuit overlap. All
three factor machines receive one physical precision clock. The two
endpoint products, chronological phase and bounded rational quotient are
composed as actual bit programs before the empirical-mean framing. -/
namespace AdditiveDichotomyRebuild.BinaryMonomialObservation
open GateSemantics ComputationalBitModel CommonUnaryFrame NativeFrameTowerTransport
open MonomialCircuitEstimator MonomialEstimatorNumerator
open BinaryBlockDecoderMachine BinarySecondBlockDecoder
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)
open BinaryIntegerArithmetic (integerCodec afterInteger bitPolyTime_afterInteger)
open BinaryComplexFixedPrecision (Numerator value pairCodec rawNumerator)
open BinaryFramedEndpointAmplitude (endpointNumerator)
open BinaryAlgebraicComplexFixedPrecision (targetClock)
open BinaryFiniteLocalPermutationCircuit (tupleCode)
noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

def request (clock description configuration : Binary) : Binary := pack clock (pack description configuration)
def clockField (bits : Binary) : Binary := firstPayload bits
def descriptionField (bits : Binary) : Binary := firstPayload (secondPayload bits)
def configurationField (bits : Binary) : Binary := secondPayload (secondPayload bits)

theorem bitPolyTime_clockField : BitPolyTime clockField := bitPolyTime_firstPayload
theorem bitPolyTime_descriptionField : BitPolyTime descriptionField :=
  bitPolyTime_firstPayload.comp bitPolyTime_secondPayload
theorem bitPolyTime_configurationField : BitPolyTime configurationField :=
  bitPolyTime_secondPayload.comp bitPolyTime_secondPayload

def phaseResult (G : GateLibrary) (V : UnaryFrame) (h : LibraryMonomialIn G V)
    (hV : AlgebraicFrame V) : Binary → Binary := BinaryMonomialPhaseCircuit.bitOutput G V h hV

theorem bitPolyTime_phaseResult (G : GateLibrary) (V : UnaryFrame) (h : LibraryMonomialIn G V)
    (hV : AlgebraicFrame V) : BitPolyTime (phaseResult G V h hV) :=
  BinaryMonomialPhaseCircuit.bitPolyTime_bitOutput G V h hV

def aOutput (V : UnaryFrame) (hV : AlgebraicFrame V) : Binary → Binary :=
  BinaryFramedEndpointAmplitude.instanceOutput false V hV

theorem bitPolyTime_aOutput (V : UnaryFrame) (hV : AlgebraicFrame V) :
    BitPolyTime (aOutput V hV) := BinaryFramedEndpointAmplitude.bitPolyTime_instanceOutput false V hV

def bOutput (G : GateLibrary) (V : UnaryFrame) (h : LibraryMonomialIn G V)
    (hV : AlgebraicFrame V) (bits : Binary) : Binary :=
  BinaryFramedEndpointAmplitude.instanceOutput true V hV
    (request (clockField bits) (descriptionField bits) (firstPayload (phaseResult G V h hV bits)))

theorem bitPolyTime_bOutput (G : GateLibrary) (V : UnaryFrame) (h : LibraryMonomialIn G V)
    (hV : AlgebraicFrame V) : BitPolyTime (bOutput G V h hV) := by
  have hi := bitPolyTime_clockField.pair (bitPolyTime_descriptionField.pair
    (bitPolyTime_firstPayload.comp (bitPolyTime_phaseResult G V h hV)))
  unfold bOutput request
  simpa only [Function.comp_def,pack,binaryCodec] using
    (BinaryFramedEndpointAmplitude.bitPolyTime_instanceOutput true V hV).comp hi

def ratioInput (G : GateLibrary) (V : UnaryFrame) (h : LibraryMonomialIn G V)
    (hV : AlgebraicFrame V) (bits : Binary) : Binary :=
  pack (targetClock (clockField bits))
    (pack (aOutput V hV bits) (pack (bOutput G V h hV bits) (secondPayload (phaseResult G V h hV bits))))

theorem bitPolyTime_ratioInput (G : GateLibrary) (V : UnaryFrame) (h : LibraryMonomialIn G V)
    (hV : AlgebraicFrame V) : BitPolyTime (ratioInput G V h hV) := by
  unfold ratioInput
  simpa only [pack,binaryCodec,Function.comp_def] using
    (BinaryAlgebraicComplexFixedPrecision.bitPolyTime_targetClock.comp bitPolyTime_clockField).pair
      ((bitPolyTime_aOutput V hV).pair ((bitPolyTime_bOutput G V h hV).pair
        (bitPolyTime_secondPayload.comp (bitPolyTime_phaseResult G V h hV))))

def pairOutput (G : GateLibrary) (V : UnaryFrame) (h : LibraryMonomialIn G V)
    (hV : AlgebraicFrame V) : Binary → Binary := BinaryMixtureRatio.output ∘ ratioInput G V h hV

theorem bitPolyTime_pairOutput (G : GateLibrary) (V : UnaryFrame) (h : LibraryMonomialIn G V)
    (hV : AlgebraicFrame V) : BitPolyTime (pairOutput G V h hV) :=
  BinaryMixtureRatio.bitPolyTime_output.comp (bitPolyTime_ratioInput G V h hV)

/-- Reframe the actual two signed integer prefixes into an empirical sample. -/
def sampleItemOutput (bits : Binary) : Binary :=
  pack (RationalToDyadic.normalizedNumerator bits)
    (RationalToDyadic.normalizedNumerator (afterInteger bits))

theorem bitPolyTime_sampleItemOutput : BitPolyTime sampleItemOutput := by
  unfold sampleItemOutput
  simpa only [pack,binaryCodec,Function.comp_def] using
    RationalToDyadic.bitPolyTime_normalizedNumerator.pair
      (RationalToDyadic.bitPolyTime_normalizedNumerator.comp bitPolyTime_afterInteger)

theorem sampleItemOutput_pairCodec (a : Numerator) :
    sampleItemOutput (pairCodec.put a) = BinaryEmpiricalMeanEstimator.sampleItem a := by
  have h := BinaryComplexFixedPrecision.pairCodec_get_components (pairCodec.put a) [] a
    (by simpa only [List.append_nil] using pairCodec.get_put a [])
  have hr : BinaryIntegerArithmetic.partsValue (pairCodec.put a) = a.1 := congrArg Prod.fst h.1
  have hi : BinaryIntegerArithmetic.partsValue (afterInteger (pairCodec.put a)) = a.2 :=
    congrArg Prod.snd h.1
  simp only [sampleItemOutput,RationalToDyadic.normalizedNumerator_formula,hr,hi,
    BinaryEmpiricalMeanEstimator.sampleItem]

def observationOutput (G : GateLibrary) (V : UnaryFrame) (h : LibraryMonomialIn G V)
    (hV : AlgebraicFrame V) : Binary → Binary := sampleItemOutput ∘ pairOutput G V h hV

/-- The finite bit program runs in polynomial time on all raw inputs. -/
theorem bitPolyTime_observationOutput (G : GateLibrary) (V : UnaryFrame) (h : LibraryMonomialIn G V)
    (hV : AlgebraicFrame V) : BitPolyTime (observationOutput G V h hV) :=
  bitPolyTime_sampleItemOutput.comp (bitPolyTime_pairOutput G V h hV)

theorem phaseResult_on_instance (G : GateLibrary) (V : UnaryFrame) (h : LibraryMonomialIn G V)
    (hV : AlgebraicFrame V) (clock : Binary) (i : Instance (nativeSignature G)) (z : Bits i.width) :
    phaseResult G V h hV (request clock (encodeInstance i) (tupleCode z)) =
      pack (tupleCode ((circuitTable V h i.circuit).perm z))
        (pairCodec.put (phaseApproximation G V h hV clock i.circuit z)) :=
  BinaryMonomialPhaseCircuit.bitOutput_on_instance G V h hV clock i z

theorem aOutput_on_instance (V : UnaryFrame) (hV : AlgebraicFrame V)
    (clock : Binary) {S : Signature} (i : Instance S) (z : Bits i.width) :
    aOutput V hV (request clock (encodeInstance i) (tupleCode z)) =
      pairCodec.put (endpointNumerator V hV clock i.input z) :=
  BinaryFramedEndpointAmplitude.instanceOutput_on_instance false V hV clock i z

theorem bOutput_on_instance (G : GateLibrary) (V : UnaryFrame) (h : LibraryMonomialIn G V)
    (hV : AlgebraicFrame V) (clock : Binary) (i : Instance (nativeSignature G)) (z : Bits i.width) :
    bOutput G V h hV (request clock (encodeInstance i) (tupleCode z)) =
      pairCodec.put (endpointNumerator V hV clock i.output ((circuitTable V h i.circuit).perm z)) := by
  rw [bOutput,phaseResult_on_instance]
  simp only [request,clockField,descriptionField,firstPayload_pack,secondPayload_pack]
  exact BinaryFramedEndpointAmplitude.instanceOutput_on_instance true V hV clock i _

theorem ratioInput_on_instance (G : GateLibrary) (V : UnaryFrame) (h : LibraryMonomialIn G V)
    (hV : AlgebraicFrame V) (clock : Binary) (i : Instance (nativeSignature G)) (z : Bits i.width) :
    ratioInput G V h hV (request clock (encodeInstance i) (tupleCode z)) =
      BinaryMixtureRatio.request (targetClock clock)
        (endpointNumerator V hV clock i.input z)
        (endpointNumerator V hV clock i.output ((circuitTable V h i.circuit).perm z))
        (phaseApproximation G V h hV clock i.circuit z) := by
  rw [ratioInput,aOutput_on_instance,bOutput_on_instance,phaseResult_on_instance]
  simp only [request,clockField,firstPayload_pack,secondPayload_pack,BinaryMixtureRatio.request]

theorem pairOutput_on_instance (G : GateLibrary) (V : UnaryFrame) (h : LibraryMonomialIn G V)
    (hV : AlgebraicFrame V) (clock : Binary) (i : Instance (nativeSignature G)) (z : Bits i.width) :
    pairOutput G V h hV (request clock (encodeInstance i) (tupleCode z)) =
      pairCodec.put (sampleNumerator G V h hV clock i.circuit i.input i.output z) := by
  simp only [pairOutput,Function.comp_apply,ratioInput_on_instance,BinaryMixtureRatio.output_request,
    BinaryAlgebraicComplexFixedPrecision.targetClock_length,sampleNumerator]

/-- The actual sample is exactly the same semantic numerator for which
the unit-disk and expectation-error theorems have been proved. -/
theorem observationOutput_on_instance (G : GateLibrary) (V : UnaryFrame) (h : LibraryMonomialIn G V)
    (hV : AlgebraicFrame V) (clock : Binary) (i : Instance (nativeSignature G)) (z : Bits i.width) :
    observationOutput G V h hV (request clock (encodeInstance i) (tupleCode z)) =
      BinaryEmpiricalMeanEstimator.sampleItem
        (sampleNumerator G V h hV clock i.circuit i.input i.output z) := by
  simp only [observationOutput,Function.comp_apply,pairOutput_on_instance,sampleItemOutput_pairCodec]

end
end AdditiveDichotomyRebuild.BinaryMonomialObservation
