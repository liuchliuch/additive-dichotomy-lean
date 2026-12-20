import AdditiveDichotomyRebuild.BinaryMonomialMixtureSamplerMachine

/-! The actual fair-coin mixture program has the manuscript's squared
coordinate law up to the internally proved endpoint sampling error. -/
namespace AdditiveDichotomyRebuild.BinaryMonomialMixtureSampler
open GateSemantics ComputationalBitModel CommonUnaryFrame NativeFrameTowerTransport
open BinaryAlgebraicBasisSampling BinaryProductBernoulliSampler DyadicSamplingApproximation
open BinaryFiniteLocalPermutationCircuit MonomialCircuitEstimator MixtureEstimator
open BinaryNaturalPower (pack)
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

def configurationEquiv (n : ℕ) : (Fin n → Bool) ≃ Bits n where
  toFun := ofBooleanConfiguration
  invFun z := fun i => symbol (z i)
  left_inv z := by funext i; exact symbol_ofBoolean (z i)
  right_inv z := by funext i; exact bitIndex_symbol (z i)

def basisConfigurationLaw (V : UnaryFrame) (hV : AlgebraicFrame V) {n : ℕ}
    (x : Bits n) : FiniteLaw (Bits n) := (basisLaw V hV x).map (configurationEquiv n)

theorem basisConfigurationLaw_mass (V : UnaryFrame) (hV : AlgebraicFrame V)
    {n : ℕ} (x z : Bits n) :
    (basisConfigurationLaw V hV x).mass z = ‖framedEndpoint V x z‖^2 := by
  rw [basisConfigurationLaw,FiniteLaw.map_equiv_mass,basisLaw_mass]
  rw [show ofBooleanConfiguration ((configurationEquiv n).symm z) = z from
    (configurationEquiv n).apply_symm_apply z]

def canonicalBasisLaw (V : UnaryFrame) (hV : AlgebraicFrame V)
    {S : Signature} (side : Bool) (i : Instance S) (clock : Binary) : FiniteLaw (Bits i.width) :=
  outputLaw (i.width*(clock.length+1)) (canonicalBasisConfiguration V hV side i clock)

theorem canonicalBasisLaw_tv_le (V : UnaryFrame) (hV : AlgebraicFrame V)
    {S : Signature} (side : Bool) (i : Instance S) (clock : Binary) :
    (canonicalBasisLaw V hV side i clock).tv
      (basisConfigurationLaw V hV (if side then i.output else i.input)) ≤
        (i.width:ℝ)*(2:ℝ)^(-(clock.length:ℤ)) := by
  let f := canonicalTableOutput (basisTable V hV) clock i.width
    (basisIndices V hV (if side then i.output else i.input))
  have ht : (outputLaw (i.width*(clock.length+1)) f).tv
      (basisLaw V hV (if side then i.output else i.input)) ≤
        (i.width:ℝ)*(2:ℝ)^(-(clock.length:ℤ)) := by
    rw [basisLaw_eq_table_product]
    exact canonicalTableOutput_tv_le (basisTable V hV) clock i.width
      (basisIndices V hV (if side then i.output else i.input))
  have hh := FiniteLaw.tv_map_le (outputLaw (i.width*(clock.length+1)) f)
    (basisLaw V hV (if side then i.output else i.input)) (configurationEquiv i.width)
  change (outputLaw (i.width*(clock.length+1))
    (fun seed => configurationEquiv i.width (f seed))).tv _ ≤ _
  rw [outputLaw_postprocess]
  exact hh.trans ht

def targetLaw (G : GateLibrary) (V : UnaryFrame) (h : LibraryMonomialIn G V)
    (hV : AlgebraicFrame V) (i : Instance (nativeSignature G)) : FiniteLaw (Bits i.width) :=
  averageLaw (basisConfigurationLaw V hV i.input)
    ((basisConfigurationLaw V hV i.output).map (circuitTable V h i.circuit).perm.symm)

theorem targetLaw_mass (G : GateLibrary) (V : UnaryFrame) (h : LibraryMonomialIn G V)
    (hV : AlgebraicFrame V) (i : Instance (nativeSignature G)) (z : Bits i.width) :
    (targetLaw G V h hV i).mass z = mixtureMass (framedEndpoint V i.input)
      (framedEndpoint V i.output) (circuitTable V h i.circuit).perm z := by
  change ((basisConfigurationLaw V hV i.input).mass z +
    ((basisConfigurationLaw V hV i.output).map (circuitTable V h i.circuit).perm.symm).mass z)/2 = _
  rw [FiniteLaw.map_equiv_mass,basisConfigurationLaw_mass,basisConfigurationLaw_mass]
  rfl

theorem targetLaw_eq_mixtureLaw (G : GateLibrary) (V : UnaryFrame) (h : LibraryMonomialIn G V)
    (hV : AlgebraicFrame V) (i : Instance (nativeSignature G)) :
    targetLaw G V h hV i = mixtureLaw (framedEndpoint V i.input) (framedEndpoint V i.output)
      (circuitTable V h i.circuit).perm (framedEndpoint_isUnitVector V i.input)
        (framedEndpoint_isUnitVector V i.output) := by
  apply FiniteLaw.ext
  exact targetLaw_mass G V h hV i

def outputConfiguration {n : ℕ} (bits : Binary) : Bits n :=
  ofBooleanConfiguration (readWires n bits)

@[simp] theorem outputConfiguration_tupleCode {n : ℕ} (z : Bits n) :
    outputConfiguration (tupleCode z) = z := by
  change ofBooleanConfiguration (readWires n (List.ofFn (fun i => symbol (z i)))) = z
  rw [readWires_ofFn]
  exact (configurationEquiv n).apply_symm_apply z

def samplerLaw (G : GateLibrary) (V : UnaryFrame) (h : LibraryMonomialIn G V)
    (hV : AlgebraicFrame V) (i : Instance (nativeSignature G)) (clock : Binary) :
    FiniteLaw (Bits i.width) :=
  outputLaw (i.width*(clock.length+1)+1) (fun seed => outputConfiguration
    (mixtureOutput G V h hV (pack clock (pack (encodeInstance i) (seedBits seed)))))

theorem samplerLaw_eq_average (G : GateLibrary) (V : UnaryFrame) (h : LibraryMonomialIn G V)
    (hV : AlgebraicFrame V) (i : Instance (nativeSignature G)) (clock : Binary) :
    samplerLaw G V h hV i clock = averageLaw (canonicalBasisLaw V hV false i clock)
      ((canonicalBasisLaw V hV true i clock).map (circuitTable V h i.circuit).perm.symm) := by
  have ho (seed : Seed (i.width*(clock.length+1)+1)) :
      outputConfiguration
        (mixtureOutput G V h hV (pack clock (pack (encodeInstance i) (seedBits seed)))) =
        if (flagSeedEquiv _ seed).1 then (circuitTable V h i.circuit).perm.symm
          (canonicalBasisConfiguration V hV true i clock (flagSeedEquiv _ seed).2)
        else canonicalBasisConfiguration V hV false i clock (flagSeedEquiv _ seed).2 := by
    rw [mixtureOutput_encoded,outputConfiguration_tupleCode]
  simp_rw [samplerLaw,ho]
  calc
    _ = averageLaw
        (outputLaw (i.width*(clock.length+1)) (canonicalBasisConfiguration V hV false i clock))
        (outputLaw (i.width*(clock.length+1)) (fun seed => (circuitTable V h i.circuit).perm.symm
          (canonicalBasisConfiguration V hV true i clock seed))) :=
      outputLaw_flag _ _ _
    _ = _ := by
      rw [outputLaw_postprocess (i.width*(clock.length+1))
        (canonicalBasisConfiguration V hV true i clock) (circuitTable V h i.circuit).perm.symm]
      rfl

/-- Variation error of the real finite bit machine, including the single
fair branch bit and the physical reverse-circuit traversal. -/
theorem samplerLaw_tv_le (G : GateLibrary) (V : UnaryFrame) (h : LibraryMonomialIn G V)
    (hV : AlgebraicFrame V) (i : Instance (nativeSignature G)) (clock : Binary) :
    (samplerLaw G V h hV i clock).tv (targetLaw G V h hV i) ≤
      (i.width:ℝ)*(2:ℝ)^(-(clock.length:ℤ)) := by
  rw [samplerLaw_eq_average]
  have h₀ := canonicalBasisLaw_tv_le V hV false i clock
  have h₁ := canonicalBasisLaw_tv_le V hV true i clock
  have hm := FiniteLaw.tv_map_le (canonicalBasisLaw V hV true i clock)
    (basisConfigurationLaw V hV i.output) (circuitTable V h i.circuit).perm.symm
  have ht := averageLaw_tv_le (canonicalBasisLaw V hV false i clock)
    ((canonicalBasisLaw V hV true i clock).map (circuitTable V h i.circuit).perm.symm)
    (basisConfigurationLaw V hV i.input)
    ((basisConfigurationLaw V hV i.output).map (circuitTable V h i.circuit).perm.symm)
  simp only [Bool.false_eq_true,ite_false,ite_true] at h₀ h₁
  change _ ≤ _ at ht
  change _ ≤ _
  exact ht.trans (by linarith)

theorem monomial_condition_gives_mixture_sampler (G : GateLibrary)
    (hG : SatisfiesMonomialCondition G) :
    ∃ (V : UnaryFrame) (h : LibraryMonomialIn G V) (hV : AlgebraicFrame V),
      BitPolyTime (mixtureOutput G V h hV) ∧
      ∀ (i : Instance (nativeSignature G)) (clock : Binary),
        (samplerLaw G V h hV i clock).tv (targetLaw G V h hV i) ≤
          (i.width:ℝ)*(2:ℝ)^(-(clock.length:ℤ)) := by
  obtain ⟨V,hV,h⟩ := NativeAlgebraicMonomialFrame.exists_algebraic_monomial_frame G hG
  exact ⟨V,h,hV,bitPolyTime_mixtureOutput G V h hV,samplerLaw_tv_le G V h hV⟩

end
end AdditiveDichotomyRebuild.BinaryMonomialMixtureSampler
