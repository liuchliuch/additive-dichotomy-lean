import AdditiveDichotomyRebuild.MonomialEstimatorNumerator
import AdditiveDichotomyRebuild.BinaryEmpiricalMeanEstimatorAlgorithm

/-! Concentration of the actual printed monomial mean around the original
circuit amplitude. The expectation under a one-block fair seed is exactly
the finite expectation under its actual output law. Bias and printed-mean
rounding are then added to the existing finite-bank Hoeffding theorem. -/
namespace AdditiveDichotomyRebuild.MonomialEstimatorConcentration
open scoped BigOperators
open MeasureTheory ProbabilityTheory ComputationalBitModel
open GateSemantics CommonUnaryFrame NativeFrameTowerTransport MonomialCircuitEstimator
open DyadicSamplingApproximation MixtureEstimator
open MonomialEstimatorNumerator BinaryEmpiricalMeanEstimator
open BinaryProductBernoulliSampler (seedLaw outputLaw)
open BinaryNaturalPower (pack)
open BinaryComplexFixedPrecision (Numerator value)
noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

theorem finiteExpectation_map {Ω Λ : Type*} [Fintype Ω] [Fintype Λ]
    (p : FiniteLaw Ω) (g : Ω → Λ) (f : Λ → ℂ) :
    finiteExpectation (p.map g).mass f = finiteExpectation p.mass (fun s => f (g s)) := by
  classical
  simp only [finiteExpectation,FiniteLaw.map_mass,Complex.ofReal_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  simp only [apply_ite,Complex.ofReal_zero,ite_mul,zero_mul]
  simp

/-- Exact expectation transfer for the real single-block fair seed law. -/
theorem integral_seedLaw_eq_outputExpectation {Ω : Type*} [Fintype Ω]
    (m : ℕ) [MeasurableSpace (Seed m)] [MeasurableSingletonClass (Seed m)]
    (g : Seed m → Ω) (f : Ω → ℂ) :
    (∫ s, f (g s) ∂(seedLaw m).toPMF.toMeasure) =
      finiteExpectation (outputLaw m g).mass f := by
  rw [PMF.integral_eq_sum]
  simp only [FiniteLaw.toPMF_toReal,Complex.real_smul]
  exact (finiteExpectation_map (seedLaw m) g f).symm

theorem commonPrecisionValue_eq_value (M : ℕ) (z : Numerator) :
    commonPrecisionValue M z = value z M := by
  apply Complex.ext <;>
    simp only [commonPrecisionValue,BinaryComplexFixedPrecision.value_re,
      BinaryComplexFixedPrecision.value_im,BinaryDyadicFixedPrecision.fixedValue]

/-- A generic actual sampler-to-target bridge. The finite-bank independence
and the Hoeffding estimate are inherited from the actual repetition machine. -/
theorem sampledMeanOutput_tail_of_bias (sampler : Binary → Binary)
    (precision config width count tail : Binary)
    [MeasurableSpace (Seed width.length)] [MeasurableSingletonClass (Seed width.length)]
    (obs : Seed width.length → Numerator)
    (hsampler : ∀ s, sampler (pack config (seedBits s)) = sampleItem (obs s))
    (hf : ∀ s, ‖value (obs s) precision.length‖ ≤ 1)
    (target : ℂ) (β : ℝ)
    (hbias : ‖(∫ s, value (obs s) precision.length ∂(seedLaw width.length).toPMF.toMeasure)-target‖ ≤ β)
    (hN : 0 < count.length) (η : ℝ) (hη : 0 ≤ η) :
    fairProbability (count.length * width.length)
      (fun seed => η + 2*(2:ℝ)^(-(precision.length:ℤ)) + β <
        ‖decodedComplexValue (sampledMeanOutput sampler
          (meanBankRequest precision config width count (seedBits seed ++ tail)))-target‖) ≤
      4 * Real.exp (-(count.length:ℝ)*η^2/8) := by
  let μ : ℂ := ∫ s, value (obs s) precision.length ∂(seedLaw width.length).toPMF.toMeasure
  have hs := sampledMeanOutput_tail sampler precision config width count tail
    (fun s => (obs s).1) (fun s => (obs s).2) hsampler
    (fun s => by simpa only [commonPrecisionValue_eq_value] using hf s) hN η hη
  simp only [commonPrecisionValue_eq_value] at hs
  apply (fairProbability_mono _ ?_).trans hs
  intro seed hbad
  have ht := norm_sub_le_norm_sub_add_norm_sub
    (decodedComplexValue (sampledMeanOutput sampler
      (meanBankRequest precision config width count (seedBits seed ++ tail)))) μ target
  change η + 2*(2:ℝ)^(-(precision.length:ℤ)) < _
  change η + 2*(2:ℝ)^(-(precision.length:ℤ)) + β < _ at hbad
  change ‖μ-target‖ ≤ β at hbias
  linarith

/-- The generic bridge with expectation supplied by the actual pushed-forward
configuration law, rather than an abstract expectation assumption. -/
theorem sampledMeanOutput_tail_of_outputLaw {Ω : Type*} [Fintype Ω]
    (sampler : Binary → Binary) (precision config width count tail : Binary)
    [MeasurableSpace (Seed width.length)] [MeasurableSingletonClass (Seed width.length)]
    (g : Seed width.length → Ω) (obs : Ω → Numerator)
    (hsampler : ∀ s, sampler (pack config (seedBits s)) = sampleItem (obs (g s)))
    (hf : ∀ z, ‖value (obs z) precision.length‖ ≤ 1)
    (target : ℂ) (β : ℝ)
    (hbias : ‖finiteExpectation (outputLaw width.length g).mass
      (fun z => value (obs z) precision.length)-target‖ ≤ β)
    (hN : 0 < count.length) (η : ℝ) (hη : 0 ≤ η) :
    fairProbability (count.length * width.length)
      (fun seed => η + 2*(2:ℝ)^(-(precision.length:ℤ)) + β <
        ‖decodedComplexValue (sampledMeanOutput sampler
          (meanBankRequest precision config width count (seedBits seed ++ tail)))-target‖) ≤
      4 * Real.exp (-(count.length:ℝ)*η^2/8) := by
  apply sampledMeanOutput_tail_of_bias sampler precision config width count tail
    (fun s => obs (g s)) hsampler (fun s => hf (g s)) target β ?_ hN η hη
  rw [integral_seedLaw_eq_outputExpectation width.length g
    (fun z => value (obs z) precision.length)]
  exact hbias

/-- Original monomial-circuit amplitude and the concrete numerator observation.
The only sampling premise is the finite-seed machine's proved output-law TV
bound. No independence, small-mass cutoff or denominator lower bound is used. -/
theorem monomial_sampledMeanOutput_tail
    (G : GateLibrary) (V : UnaryFrame) (h : LibraryMonomialIn G V) (hV : AlgebraicFrame V)
    (clock precision config width count tail : Binary)
    (hprecision : precision.length = clock.length+4)
    [MeasurableSpace (Seed width.length)] [MeasurableSingletonClass (Seed width.length)]
    (i : Instance (nativeSignature G)) (g : Seed width.length → Bits i.width)
    (sampler : Binary → Binary)
    (hsampler : ∀ s, sampler (pack config (seedBits s)) = sampleItem
      (sampleNumerator G V h hV clock i.circuit i.input i.output (g s)))
    (ζ : ℝ)
    (hclose : (outputLaw width.length g).tv
      (mixtureLaw (framedEndpoint V i.input) (framedEndpoint V i.output)
        (circuitTable V h i.circuit).perm
        (framedEndpoint_isUnitVector V i.input) (framedEndpoint_isUnitVector V i.output)) ≤ ζ)
    (hN : 0 < count.length) (η : ℝ) (hη : 0 ≤ η) :
    fairProbability (count.length * width.length)
      (fun seed => η + 2*(2:ℝ)^(-(precision.length:ℤ)) +
          (2*ζ+(2:ℝ)^i.width*(8*(i.width:ℝ)+2*(i.circuit.length:ℝ))*(2:ℝ)^(-(clock.length:ℤ))+
            2/(2:ℝ)^(clock.length+4)) <
        ‖decodedComplexValue (sampledMeanOutput sampler
          (meanBankRequest precision config width count (seedBits seed ++ tail)))-
          amplitude i.circuit i.input i.output‖) ≤
      4 * Real.exp (-(count.length:ℝ)*η^2/8) := by
  apply sampledMeanOutput_tail_of_outputLaw sampler precision config width count tail g
    (sampleNumerator G V h hV clock i.circuit i.input i.output) hsampler
    (fun z => by rw [hprecision]; exact (sampleValue_safe G V h hV clock i.circuit i.input i.output z).1)
    (amplitude i.circuit i.input i.output) _ ?_ hN η hη
  rw [hprecision]
  exact sampleValue_expectation_error G V h hV clock i.circuit i.input i.output
    (outputLaw width.length g) ζ hclose

end
end AdditiveDichotomyRebuild.MonomialEstimatorConcentration
