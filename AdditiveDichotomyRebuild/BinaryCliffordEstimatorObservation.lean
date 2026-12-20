import AdditiveDichotomyRebuild.BinaryCliffordEstimatorObservationCore
import AdditiveDichotomyRebuild.BinaryFiniteLocalPauliCircuitSignedNative

/-! The concrete native Clifford observable. The actual finite signed
Pauli circuit program discharges the action semantics of the arithmetic
composition internally. Only the original fixed library frame is input. -/
namespace AdditiveDichotomyRebuild.BinaryCliffordEstimator
open GateSemantics ComputationalBitModel NativeFrameTowerTransport CliffordCircuitEstimator
open PauliSamplingCoordinates
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
attribute [local instance] Classical.propDecidable

def observationOutput (G : GateLibrary) (V : UnaryFrame) (h : LibraryCliffordIn G V)
    (hV : AlgebraicFrame V) : Binary → Binary :=
  observationWithAction (BinaryFiniteLocalPauliCircuit.signedOutput G V h) V hV

theorem bitPolyTime_observationOutput (G : GateLibrary) (V : UnaryFrame)
    (h : LibraryCliffordIn G V) (hV : AlgebraicFrame V) : BitPolyTime (observationOutput G V h hV) :=
  bitPolyTime_observationWithAction (BinaryFiniteLocalPauliCircuit.bitPolyTime_signedOutput G V h) V hV

theorem observationOutput_on_instance (G : GateLibrary) (V : UnaryFrame)
    (h : LibraryCliffordIn G V) (hV : AlgebraicFrame V) (clock : Binary)
    (i : Instance (nativeSignature G)) (p : Label i.width) :
    observationOutput G V h hV (request clock (encodeInstance i) (BinaryFiniteLocalPauliCircuit.tupleCode p)) =
      BinaryEmpiricalMeanEstimator.sampleItem
        (CliffordEstimatorNumerator.sampleNumerator G V h hV clock i.circuit i.input i.output p) := by
  apply observationWithAction_on_instance (BinaryFiniteLocalPauliCircuit.signedOutput G V h)
    G V h hV clock i p (CliffordEstimatorNumerator.phaseNegative G V h i.circuit p)
  · simpa only [BinaryFiniteLocalPauliCircuit.circuitRequest,CliffordEstimatorNumerator.phaseNegative] using
      BinaryFiniteLocalPauliCircuit.signedOutput_on_instance G V h i p
  · exact CliffordEstimatorNumerator.signValue_phaseNegative G V h i.circuit p

end
end AdditiveDichotomyRebuild.BinaryCliffordEstimator
