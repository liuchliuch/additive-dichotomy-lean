import AdditiveDichotomyRebuild.VariableGapQuantumTrial
import AdditiveDichotomyRebuild.StandardRepeatedThresholdDecision
import AdditiveDichotomyRebuild.VariableGapDecisionBounds
import AdditiveDichotomyRebuild.QuantumComplexityClosure
import AdditiveDichotomyRebuild.StructuralUnionEstimatorCorrectness

/-! Promise-BQP membership on every accepted input of the physical codec. -/
namespace AdditiveDichotomyRebuild.VariableGapQuantumMembership

open GateSemantics ComputationalBitModel MainDichotomySpecification VariableGapSpecification Computability
open StandardGateCompilation StandardQuantumGateLibrary StandardThresholdCircuit
open BinaryGapThreshold
open BinaryNaturalPower (pack)
open BinaryUnaryPolynomialClock NativeCompilerClocks
noncomputable section
set_option backward.isDefEq.respectTransparency false

def decisionBytes (G : GateLibrary) (sq : Bool) (bits : Binary) : Binary :=
  StandardRepeatedThresholdDecision.output (StandardRepeatedThresholdDecision.request
    (trialClock bits) (BinaryGapThreshold.output sq (pack (trialClock bits)
      (BinaryGapInput.inputSuffix bits))) (trialBytes G bits))

theorem bitPolyTime_decisionBytes (G : GateLibrary) (sq : Bool) :
    BitPolyTime (decisionBytes G sq) := by
  have hcut := (BinaryGapThreshold.bitPolyTime_output sq).comp
    (BinaryBranchingRecursion.bitPolyTime_pack bitPolyTime_trialClock BinaryGapInput.bitPolyTime_inputSuffix)
  unfold decisionBytes StandardRepeatedThresholdDecision.request
  simpa only [Function.comp_def] using StandardRepeatedThresholdDecision.bitPolyTime_output.comp
    (BinaryBranchingRecursion.bitPolyTime_pack bitPolyTime_trialClock
      (BinaryBranchingRecursion.bitPolyTime_pack hcut (bitPolyTime_trialBytes G)))

theorem decisionBytes_valid (G : GateLibrary) (sq : Bool) (bits : Binary) :
    ∃ q : QuantumInstance, decisionBytes G sq bits = encodeInstance q.val := by
  obtain ⟨i, hi⟩ := BinaryNativeInstanceSanitize.sanitize_valid (nativeSignature G)
    (BinaryGapInput.inputPrefix bits)
  unfold decisionBytes
  rw [trialBytes_encoded hi, StandardRepeatedThresholdDecision.output_encoded]
  exact ⟨_, rfl⟩

private def circuit (G : GateLibrary) (sq : Bool) (bits : Binary) : QuantumInstance :=
  Classical.choose (decisionBytes_valid G sq bits)

private theorem circuit_encoded (G : GateLibrary) (sq : Bool) (bits : Binary) :
    decisionBytes G sq bits = encodeInstance (circuit G sq bits).val :=
  Classical.choose_spec (decisionBytes_valid G sq bits)

private def family (G : GateLibrary) (sq : Bool) : UniformQuantumFamily :=
  uniformFamily (circuit G sq) (by
    simp only [← circuit_encoded]
    exact bitPolyTime_decisionBytes G sq)

private theorem circuit_of_decoded {G : GateLibrary} (sq : Bool) {bits : Binary}
    {i : GapInstance (nativeSignature G)} (h : decodeGapInstance (nativeSignature G) bits = some i) :
    circuit G sq bits = StandardRepeatedThresholdDecision.decisionInstance
      (trialInstance G bits i.native) (trialClock bits).length
      (StandardRepeatedThresholdDecision.clampCut (trialClock bits).length
        (encodeNat (cutoff sq (trialClock bits).length i.lowThreshold i.highThreshold))) := by
  obtain ⟨hp, hs, _⟩ := BinaryGapInput.inputFields_decoded h
  apply Subtype.ext
  apply encodeInstance_injective standardSignature
  rw [← circuit_encoded, decisionBytes,
    trialBytes_encoded (BinaryNativeInstanceSanitize.sanitize_of_decode hp),
    BinaryGapThreshold.output_decoded sq (trialClock bits) _ hs,
    StandardRepeatedThresholdDecision.output_encoded]
  rfl

private theorem concentration_of_decoded {G : GateLibrary} (sq : Bool) {bits : Binary}
    {i : GapInstance (nativeSignature G)} (h : decodeGapInstance (nativeSignature G) bits = some i) :
    (i.native.probability ≤ probabilityThreshold sq i.lowThreshold →
      acceptance ((family G sq).circuit bits) ≤ 1/3) ∧
    (probabilityThreshold sq i.highThreshold ≤ i.native.probability →
      2/3 ≤ acceptance ((family G sq).circuit bits)) := by
  let a := probabilityThreshold sq i.lowThreshold
  let b := probabilityThreshold sq i.highThreshold
  let q := trialInstance G bits i.native
  let L := bits.length
  have hg : gapLowerBound L ≤ b-a :=
    VariableGapDecisionBounds.inverse_square_le_probability_gap sq h
  have hcount : cutoff sq (trialClock bits).length i.lowThreshold i.highThreshold = countCut L a b := by
    rw [VariableGapDecisionBounds.cutoff_eq_ceil, trialClock_length]
    rfl
  have hclamp : (StandardRepeatedThresholdDecision.clampCut (trialClock bits).length
      (encodeNat (cutoff sq (trialClock bits).length i.lowThreshold i.highThreshold))).val =
        countCut L a b := by
    rw [← hcount]
    simp only [StandardRepeatedThresholdDecision.clampCut, decode_encodeNat,
      min_eq_left (VariableGapDecisionBounds.cutoff_le_trial_count sq _ i)]
  have hprob :
      acceptance ((family G sq).circuit bits) =
        (MixtureConcentration.iidLaw (StandardRepeatedThresholdDecision.trialPMF q) (trials L)).real
          {xs | countCut L a b ≤ estimatedCount StandardRepeatedThresholdDecision.boolBit xs} := by
    change acceptance (circuit G sq bits) = _
    rw [circuit_of_decoded sq h, StandardRepeatedThresholdDecision.acceptance_decisionInstance, hclamp]
    exact congrArg (fun M =>
      (MixtureConcentration.iidLaw (StandardRepeatedThresholdDecision.trialPMF q) M).real
        {xs | countCut L a b ≤ estimatedCount StandardRepeatedThresholdDecision.boolBit xs})
      (trialClock_length bits)
  have hc := midpoint_probability_gap (StandardRepeatedThresholdDecision.trialPMF q)
    StandardRepeatedThresholdDecision.boolBit L a b hg
  simp only [StandardRepeatedThresholdDecision.trialPMF_expectation, ← hprob] at hc
  have he := abs_le.mp (trial_probability_error h)
  constructor
  · intro hno
    exact hc.1 (by linarith [he.2])
  · intro hyes
    exact hc.2 (by linarith [he.1])

private theorem inBQP (G : GateLibrary) (sq : Bool) :
    InBQP (variableGapProblem (S := nativeSignature G)
      (if sq then Instance.modulus else Instance.probability)) := by
  refine ⟨family G sq, ?_, ?_⟩
  · rintro bits ⟨i, hi, hn⟩
    apply (concentration_of_decoded sq hi).1
    apply VariableGapDecisionBounds.probability_le_low sq i
    cases sq <;> exact hn
  · rintro bits ⟨i, hi, hy⟩
    apply (concentration_of_decoded sq hi).2
    apply VariableGapDecisionBounds.probability_high_le sq i
    cases sq <;> exact hy

theorem variableModulus_inBQP (G : GateLibrary) : InBQP (nativeVariableModulusGap G) :=
  inBQP G true

theorem variableProbability_inBQP (G : GateLibrary) : InBQP (nativeVariableProbabilityGap G) :=
  inBQP G false

theorem variableGap_membership (G : GateLibrary) : VariableGapMembershipClaim G :=
  ⟨variableModulus_inBQP G, variableProbability_inBQP G⟩

theorem fixedModulus_inBQP (G : GateLibrary) : InBQP (nativeModulusGap G) :=
  modulus_fixed_inBQP_of_variable (variableModulus_inBQP G)

theorem fixedProbability_inBQP (G : GateLibrary) : InBQP (nativeProbabilityGap G) :=
  probability_fixed_inBQP_of_variable (variableProbability_inBQP G)

/-- Once both original fixed-gap reductions are available off the structural
union, all quantum membership and easy-case obligations are discharged. -/
theorem fullMainDichotomy_iff_fixed_hardness (G : GateLibrary) :
    FullMainDichotomyClaim G ↔
      (¬ InStructuralUnion G →
        BQPHard (nativeModulusGap G) ∧ BQPHard (nativeProbabilityGap G)) := by
  constructor
  · intro h hG
    obtain ⟨hm,hp⟩ := h.1.2 hG
    exact ⟨hm.2,hp.2⟩
  · intro h
    constructor
    · apply (StructuralUnionEstimatorCorrectness.mainDichotomyClaim_iff_hard_direction G).2
      intro hG
      obtain ⟨hm,hp⟩ := h hG
      exact ⟨⟨fixedModulus_inBQP G,hm⟩,⟨fixedProbability_inBQP G,hp⟩⟩
    · intro hG
      obtain ⟨hm,hp⟩ := h hG
      exact ⟨⟨variableModulus_inBQP G,modulus_variable_hard_of_fixed hm⟩,
        ⟨variableProbability_inBQP G, probability_variable_hard_of_fixed hp⟩⟩

end
end AdditiveDichotomyRebuild.VariableGapQuantumMembership
