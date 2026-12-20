import AdditiveDichotomyRebuild.CliffordEstimatorNumerator
import AdditiveDichotomyRebuild.MonomialEstimatorConcentration

/-! The finite-seed empirical-mean concentration theorem applied to the
actual Pauli-coordinate observable. The target is the original native
probability itself, and every phase is exact. -/
namespace AdditiveDichotomyRebuild.CliffordEstimatorNumerator
open MeasureTheory ProbabilityTheory ComputationalBitModel GateSemantics
open NativeFrameTowerTransport CliffordCircuitEstimator PauliSamplingCoordinates
open BinaryEmpiricalMeanEstimator DyadicSamplingApproximation MixtureEstimator
open BinaryProductBernoulliSampler (outputLaw)
open BinaryNaturalPower (pack)
noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

/-- Independence is derived from the actual fair seed-bank machine. The
sampler's total-variation error enters only the separately proved bias. -/
theorem clifford_sampledMeanOutput_tail
    (G : GateLibrary) (V : UnaryFrame) (h : LibraryCliffordIn G V) (hV : AlgebraicFrame V)
    (clock precision config width count tail : Binary)
    (hprecision : precision.length = clock.length+4)
    [MeasurableSpace (Seed width.length)] [MeasurableSingletonClass (Seed width.length)]
    (i : Instance (nativeSignature G)) (g : Seed width.length → Label i.width)
    (sampler : Binary → Binary)
    (hsampler : ∀ s, sampler (pack config (seedBits s)) = sampleItem
      (sampleNumerator G V h hV clock i.circuit i.input i.output (g s)))
    (ζ : ℝ)
    (hclose : (outputLaw width.length g).tv
      (mixtureLaw (endpointCoordinates V i.input) (endpointCoordinates V i.output)
        (circuitPermutation V h i.circuit)
        (endpointCoordinates_unit V i.input) (endpointCoordinates_unit V i.output)) ≤ ζ)
    (hN : 0 < count.length) (η : ℝ) (hη : 0 ≤ η) :
    fairProbability (count.length * width.length)
      (fun seed => η + 2*(2:ℝ)^(-(precision.length:ℤ)) +
          (2*ζ+(4:ℝ)^i.width*(8*(i.width:ℝ))*(2:ℝ)^(-(clock.length:ℤ))+
            2/(2:ℝ)^(clock.length+4)) <
        ‖decodedComplexValue (sampledMeanOutput sampler
          (meanBankRequest precision config width count (seedBits seed ++ tail)))-
          (probability i.circuit i.input i.output:ℂ)‖) ≤
      4 * Real.exp (-(count.length:ℝ)*η^2/8) := by
  apply MonomialEstimatorConcentration.sampledMeanOutput_tail_of_outputLaw sampler
    precision config width count tail g
    (sampleNumerator G V h hV clock i.circuit i.input i.output) hsampler
    (fun p => by rw [hprecision]; exact (sampleValue_safe G V h hV clock i.circuit i.input i.output p).1)
    (probability i.circuit i.input i.output:ℂ) _ ?_ hN η hη
  rw [hprecision]
  exact sampleValue_expectation_error G V h hV clock i.circuit i.input i.output
    (outputLaw width.length g) ζ hclose

end
end AdditiveDichotomyRebuild.CliffordEstimatorNumerator
