import AdditiveDichotomyRebuild.BinaryCliffordMixtureSamplerMachine

/-! The actual first-bit mixture machine samples the original squared
Pauli-coordinate law. Both endpoint errors are proved for the physical
three-Bernoulli-per-wire sampler, and reverse propagation is exact. -/
namespace AdditiveDichotomyRebuild.BinaryCliffordMixtureSampler
open GateSemantics ComputationalBitModel CommonUnaryFrame NativeFrameTowerTransport
open PauliSamplingCoordinates CliffordCircuitEstimator DyadicSamplingApproximation
open BinaryProductBernoulliSampler BinaryFiniteLocalPauliCircuit
open BinaryNaturalPower (pack)
open BinaryMonomialMixtureSampler (averageLaw averageLaw_tv_le flagSeedEquiv
  outputLaw_flag outputLaw_postprocess)
open scoped BigOperators
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
attribute [local instance] Classical.propDecidable

def canonicalPauliLaw (V : UnaryFrame) (hV : AlgebraicFrame V)
    {S : Signature} (side : Bool) (i : Instance S) (clock : Binary) :
    FiniteLaw (Label i.width) :=
  outputLaw ((i.width*3)*(clock.length+1)) (canonicalPauliConfiguration V hV side i clock)

theorem canonicalPauliLaw_tv_le (V : UnaryFrame) (hV : AlgebraicFrame V)
    {S : Signature} (side : Bool) (i : Instance S) (clock : Binary) :
    (canonicalPauliLaw V hV side i clock).tv
      (endpointLaw V (if side then i.output else i.input)) ≤
        3*(i.width:ℝ)*(2:ℝ)^(-(clock.length:ℤ)) := by
  have he : BinaryAlgebraicPauliSampling.endpointLaw V
      (if side then i.output else i.input) =
      endpointLaw V (if side then i.output else i.input) := by
    apply FiniteLaw.ext
    intro p
    rw [BinaryAlgebraicPauliSampling.endpointLaw_mass,endpointLaw_mass]
  unfold canonicalPauliLaw canonicalPauliConfiguration
  rw [← he]
  exact BinaryAlgebraicPauliSampling.canonicalLabels_tv_le V hV
    (if side then i.output else i.input) clock

def samplerLaw (G : GateLibrary) (V : UnaryFrame) (h : LibraryCliffordIn G V)
    (hV : AlgebraicFrame V) (i : Instance (nativeSignature G)) (clock : Binary) :
    FiniteLaw (Label i.width) :=
  outputLaw ((i.width*3)*(clock.length+1)+1) (fun seed => outputConfiguration
    (mixtureOutput G V h hV (pack clock (pack (encodeInstance i) (seedBits seed)))))

theorem samplerLaw_eq_average (G : GateLibrary) (V : UnaryFrame)
    (h : LibraryCliffordIn G V) (hV : AlgebraicFrame V)
    (i : Instance (nativeSignature G)) (clock : Binary) :
    samplerLaw G V h hV i clock =
      averageLaw (canonicalPauliLaw V hV false i clock)
        ((canonicalPauliLaw V hV true i clock).map (circuitPermutation V h i.circuit).symm) := by
  have ho (seed : Seed ((i.width*3)*(clock.length+1)+1)) :
      outputConfiguration
        (mixtureOutput G V h hV (pack clock (pack (encodeInstance i) (seedBits seed)))) =
      if (flagSeedEquiv _ seed).1 then (circuitPermutation V h i.circuit).symm
        (canonicalPauliConfiguration V hV true i clock (flagSeedEquiv _ seed).2)
      else canonicalPauliConfiguration V hV false i clock (flagSeedEquiv _ seed).2 := by
    rw [mixtureOutput_encoded,outputConfiguration_tupleCode]
  simp_rw [samplerLaw,ho]
  calc
    _ = averageLaw
        (outputLaw ((i.width*3)*(clock.length+1)) (canonicalPauliConfiguration V hV false i clock))
        (outputLaw ((i.width*3)*(clock.length+1)) (fun seed =>
          (circuitPermutation V h i.circuit).symm
            (canonicalPauliConfiguration V hV true i clock seed))) := outputLaw_flag _ _ _
    _ = _ := by
      rw [outputLaw_postprocess ((i.width*3)*(clock.length+1))
        (canonicalPauliConfiguration V hV true i clock) (circuitPermutation V h i.circuit).symm]
      rfl

theorem samplerLaw_tv_le (G : GateLibrary) (V : UnaryFrame)
    (h : LibraryCliffordIn G V) (hV : AlgebraicFrame V)
    (i : Instance (nativeSignature G)) (clock : Binary) :
    (samplerLaw G V h hV i clock).tv (targetLaw G V h i) ≤
      3*(i.width:ℝ)*(2:ℝ)^(-(clock.length:ℤ)) := by
  rw [samplerLaw_eq_average]
  have h₀ := canonicalPauliLaw_tv_le V hV false i clock
  have h₁ := canonicalPauliLaw_tv_le V hV true i clock
  have hm := FiniteLaw.tv_map_le (canonicalPauliLaw V hV true i clock)
    (endpointLaw V i.output) (circuitPermutation V h i.circuit).symm
  have ht := averageLaw_tv_le (canonicalPauliLaw V hV false i clock)
    ((canonicalPauliLaw V hV true i clock).map (circuitPermutation V h i.circuit).symm)
    (endpointLaw V i.input) ((endpointLaw V i.output).map (circuitPermutation V h i.circuit).symm)
  simp only [Bool.false_eq_true,ite_false,ite_true] at h₀ h₁
  exact ht.trans (by linarith)

end
end AdditiveDichotomyRebuild.BinaryCliffordMixtureSampler
