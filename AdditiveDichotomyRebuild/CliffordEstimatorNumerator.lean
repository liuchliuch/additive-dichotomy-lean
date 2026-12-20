import AdditiveDichotomyRebuild.CliffordEstimatorNumeratorPhase
import AdditiveDichotomyRebuild.BinaryPauliEndpointAmplitudeData
import AdditiveDichotomyRebuild.BinaryMixtureRatioData
import AdditiveDichotomyRebuild.MonomialEstimatorExpectationError

/-! The concrete bounded observable for original Clifford probabilities.
The Pauli-coordinate space has four labels per wire. Endpoint coefficients
are actual rounded products, while the circuit phase is encoded exactly. -/
namespace AdditiveDichotomyRebuild.CliffordEstimatorNumerator
open GateSemantics ComputationalBitModel CommonUnaryFrame NativeFrameTowerTransport
open CliffordCircuitEstimator PauliSamplingCoordinates MixtureEstimator DyadicSamplingApproximation
open BinaryComplexFixedPrecision (Numerator value)
open BinaryPauliEndpointAmplitude (endpointNumerator endpointNumerator_safe)
open MonomialEstimatorExpectationError
noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

def sampleNumerator (G : GateLibrary) (V : UnaryFrame) (h : LibraryCliffordIn G V)
    (hV : AlgebraicFrame V) (clock : Binary) {n : ℕ}
    (c : Circuit G n) (x y : Bits n) (p : Label n) : Numerator :=
  BinaryMixtureRatio.approximation (endpointNumerator V hV clock x p)
    (endpointNumerator V hV clock y (circuitPermutation V h c p))
    (phaseNumerator G V h clock c p) (clock.length+4)

def sampleValue (G : GateLibrary) (V : UnaryFrame) (h : LibraryCliffordIn G V)
    (hV : AlgebraicFrame V) (clock : Binary) {n : ℕ}
    (c : Circuit G n) (x y : Bits n) (p : Label n) : ℂ :=
  value (sampleNumerator G V h hV clock c x y p) (clock.length+4)

theorem sampleValue_safe (G : GateLibrary) (V : UnaryFrame) (h : LibraryCliffordIn G V)
    (hV : AlgebraicFrame V) (clock : Binary) {n : ℕ}
    (c : Circuit G n) (x y : Bits n) (p : Label n) :
    ‖sampleValue G V h hV clock c x y p‖ ≤ 1 ∧
      ‖sampleValue G V h hV clock c x y p-BinaryMixtureRatio.ratio
        (value (endpointNumerator V hV clock x p) (clock.length+4))
        (value (endpointNumerator V hV clock y (circuitPermutation V h c p)) (clock.length+4))
        (value (phaseNumerator G V h clock c p) (clock.length+4))‖ ≤ 2/(2:ℝ)^(clock.length+4) :=
  BinaryMixtureRatio.approximation_safe _ _ _ _ (phaseNumerator_norm G V h clock c p)

/-- The bias is relative to the original probability, without a further
squared-modulus conversion. No small-mass cutoff is an input. -/
theorem sampleValue_expectation_error (G : GateLibrary) (V : UnaryFrame)
    (h : LibraryCliffordIn G V) (hV : AlgebraicFrame V) (clock : Binary)
    {n : ℕ} (c : Circuit G n) (x y : Bits n) (q : FiniteLaw (Label n)) (ζ : ℝ)
    (hclose : q.tv (mixtureLaw (endpointCoordinates V x) (endpointCoordinates V y)
      (circuitPermutation V h c) (endpointCoordinates_unit V x) (endpointCoordinates_unit V y)) ≤ ζ) :
    ‖finiteExpectation q.mass (sampleValue G V h hV clock c x y)-(probability c x y:ℂ)‖ ≤
      2*ζ+(4:ℝ)^n*(8*(n:ℝ))*(2:ℝ)^(-(clock.length:ℤ))+2/(2:ℝ)^(clock.length+4) := by
  have he := sampled_mixture_computation_error
    (endpointCoordinates V x) (endpointCoordinates V y) (circuitPhase V h c)
    (fun p => value (endpointNumerator V hV clock x p) (clock.length+4))
    (fun p => value (endpointNumerator V hV clock y p) (clock.length+4))
    (fun p => value (phaseNumerator G V h clock c p) (clock.length+4))
    (sampleValue G V h hV clock c x y) (circuitPermutation V h c)
    (endpointCoordinates_unit V x) (endpointCoordinates_unit V y)
    (fun p => le_of_eq (circuitPhase_norm V h c p))
    (fun p => (endpointNumerator_safe V hV clock x p).1)
    (fun p => (endpointNumerator_safe V hV clock y p).1)
    (fun p => phaseNumerator_norm G V h clock c p)
    (2*(n:ℝ)*(2:ℝ)^(-(clock.length:ℤ))) (2*(n:ℝ)*(2:ℝ)^(-(clock.length:ℤ)))
    0 (2/(2:ℝ)^(clock.length+4)) ζ
    (fun p => (endpointNumerator_safe V hV clock x p).2)
    (fun p => (endpointNumerator_safe V hV clock y p).2)
    (fun p => by rw [phaseNumerator_value,sub_self,norm_zero])
    (fun p => (sampleValue_safe G V h hV clock c x y p).2)
    (fun p => (sampleValue_safe G V h hV clock c x y p).1) q hclose
  rw [← native_probability_eq_pauli_overlap V h c x y] at he
  have hc : (Fintype.card (Label n):ℝ) = (4:ℝ)^n := by simp [Label]
  rw [hc] at he
  convert he using 1; ring

end
end AdditiveDichotomyRebuild.CliffordEstimatorNumerator
