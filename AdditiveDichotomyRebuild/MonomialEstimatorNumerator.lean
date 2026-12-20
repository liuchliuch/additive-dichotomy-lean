import AdditiveDichotomyRebuild.MonomialEstimatorExpectationError
import AdditiveDichotomyRebuild.BinaryFramedEndpointAmplitudeData
import AdditiveDichotomyRebuild.BinaryMonomialPhaseCircuitCorrectness
import AdditiveDichotomyRebuild.BinaryMixtureRatioData

/-! The concrete common-precision observable used by the monomial
estimator. Both endpoint products and the chronological circuit phase are
the actual numerators computed by the corresponding bit programs. -/
namespace AdditiveDichotomyRebuild.MonomialEstimatorNumerator
open GateSemantics ComputationalBitModel MonomialCircuitEstimator
open NativeFrameTowerTransport DyadicSamplingApproximation MixtureEstimator
open BinaryComplexFixedPrecision (Numerator value)
open BinaryFramedEndpointAmplitude (endpointNumerator endpointNumerator_safe)
open BinaryMonomialPhaseCircuit (roundPhase roundPhase_norm_le phase_error_coarse)
open ProductSimulationError (oneNumerator oneNumerator_value)
open MonomialEstimatorExpectationError
noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

def phaseApproximation (G : GateLibrary) (V : UnaryFrame) (h : LibraryMonomialIn G V)
    (hV : AlgebraicFrame V) (clock : Binary) {n : ℕ} (c : Circuit G n) (z : Bits n) : Numerator :=
  roundPhase G V h hV clock c z (oneNumerator (clock.length+4))

theorem phaseApproximation_safe (G : GateLibrary) (V : UnaryFrame) (h : LibraryMonomialIn G V)
    (hV : AlgebraicFrame V) (clock : Binary) {n : ℕ} (c : Circuit G n) (z : Bits n) :
    ‖value (phaseApproximation G V h hV clock c z) (clock.length+4)‖ ≤ 1 ∧
      ‖value (phaseApproximation G V h hV clock c z) (clock.length+4)-
        (circuitTable V h c).phase z‖ ≤ 2*(c.length:ℝ)*(2:ℝ)^(-(clock.length:ℤ)) := by
  refine ⟨?_,phase_error_coarse G V h hV clock c z⟩
  simpa only [phaseApproximation,oneNumerator_value,norm_one] using
    roundPhase_norm_le G V h hV clock c z (oneNumerator (clock.length+4))

def sampleNumerator (G : GateLibrary) (V : UnaryFrame) (h : LibraryMonomialIn G V)
    (hV : AlgebraicFrame V) (clock : Binary) {n : ℕ}
    (c : Circuit G n) (x y z : Bits n) : Numerator :=
  BinaryMixtureRatio.approximation (endpointNumerator V hV clock x z)
    (endpointNumerator V hV clock y ((circuitTable V h c).perm z))
    (phaseApproximation G V h hV clock c z) (clock.length+4)

def sampleValue (G : GateLibrary) (V : UnaryFrame) (h : LibraryMonomialIn G V)
    (hV : AlgebraicFrame V) (clock : Binary) {n : ℕ}
    (c : Circuit G n) (x y z : Bits n) : ℂ :=
  value (sampleNumerator G V h hV clock c x y z) (clock.length+4)

theorem sampleValue_safe (G : GateLibrary) (V : UnaryFrame) (h : LibraryMonomialIn G V)
    (hV : AlgebraicFrame V) (clock : Binary) {n : ℕ}
    (c : Circuit G n) (x y z : Bits n) :
    ‖sampleValue G V h hV clock c x y z‖ ≤ 1 ∧
      ‖sampleValue G V h hV clock c x y z-
        BinaryMixtureRatio.ratio
          (value (endpointNumerator V hV clock x z) (clock.length+4))
          (value (endpointNumerator V hV clock y ((circuitTable V h c).perm z)) (clock.length+4))
          (value (phaseApproximation G V h hV clock c z) (clock.length+4))‖ ≤
        2/(2:ℝ)^(clock.length+4) :=
  BinaryMixtureRatio.approximation_safe _ _ _ _ (phaseApproximation_safe G V h hV clock c z).1

/-- Bias of the actual finite-precision observation under any finite
sampler law with the already proved TV bound. The exponential number of
coordinates is paid only in precision, never by enumerating them. -/
theorem sampleValue_expectation_error (G : GateLibrary) (V : UnaryFrame)
    (h : LibraryMonomialIn G V) (hV : AlgebraicFrame V) (clock : Binary)
    {n : ℕ} (c : Circuit G n) (x y : Bits n) (q : FiniteLaw (Bits n)) (ζ : ℝ)
    (hclose : q.tv (mixtureLaw (framedEndpoint V x) (framedEndpoint V y)
      (circuitTable V h c).perm (framedEndpoint_isUnitVector V x) (framedEndpoint_isUnitVector V y)) ≤ ζ) :
    ‖finiteExpectation q.mass (sampleValue G V h hV clock c x y)-amplitude c x y‖ ≤
      2*ζ+(2:ℝ)^n*(8*(n:ℝ)+2*(c.length:ℝ))*(2:ℝ)^(-(clock.length:ℤ))+
        2/(2:ℝ)^(clock.length+4) := by
  have he := sampled_mixture_computation_error
    (framedEndpoint V x) (framedEndpoint V y) (circuitTable V h c).phase
    (fun z => value (endpointNumerator V hV clock x z) (clock.length+4))
    (fun z => value (endpointNumerator V hV clock y z) (clock.length+4))
    (fun z => value (phaseApproximation G V h hV clock c z) (clock.length+4))
    (sampleValue G V h hV clock c x y) (circuitTable V h c).perm
    (framedEndpoint_isUnitVector V x) (framedEndpoint_isUnitVector V y)
    (fun z => le_of_eq ((circuitTable V h c).phase_norm z))
    (fun z => (endpointNumerator_safe V hV clock x z).1)
    (fun z => (endpointNumerator_safe V hV clock y z).1)
    (fun z => (phaseApproximation_safe G V h hV clock c z).1)
    (2*(n:ℝ)*(2:ℝ)^(-(clock.length:ℤ))) (2*(n:ℝ)*(2:ℝ)^(-(clock.length:ℤ)))
    (2*(c.length:ℝ)*(2:ℝ)^(-(clock.length:ℤ))) (2/(2:ℝ)^(clock.length+4)) ζ
    (fun z => (endpointNumerator_safe V hV clock x z).2)
    (fun z => (endpointNumerator_safe V hV clock y z).2)
    (fun z => (phaseApproximation_safe G V h hV clock c z).2)
    (fun z => (sampleValue_safe G V h hV clock c x y z).2)
    (fun z => (sampleValue_safe G V h hV clock c x y z).1) q hclose
  rw [← amplitude_eq_overlap V h c x y] at he
  have hc : (Fintype.card (Bits n):ℝ) = (2:ℝ)^n := by simp [Bits]
  rw [hc] at he
  convert he using 1 <;> ring

end
end AdditiveDichotomyRebuild.MonomialEstimatorNumerator
