import AdditiveDichotomyRebuild.NativeCircuitCompiler
import AdditiveDichotomyRebuild.PositiveNativeWordInstance
import AdditiveDichotomyRebuild.PromiseGapArithmetic

/-! A fixed target compiled at its original native width can be queried at
any two complete computational endpoints using the paper's own encoding. -/
namespace AdditiveDichotomyRebuild.NativeFixedTargetInstance
open GateSemantics ComputationalBitModel PositiveWordSubstitution PositiveNativeWordCodec
open PositiveNativeWordInstance NativeCircuitCompiler NativeLocalMatrixLog
open ClosedMatrixIdentityComponent ClosedMatrixCommutatorClosure
open Computability BinaryBlockDecoderMachine BinarySecondBlockDecoder
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)
open BinaryNaturalDivision (bitPolyTime_const)
open BinaryBranchingRecursion (bitPolyTime_pack)
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {G : GateLibrary} {n : ℕ}

def output (G : GateLibrary) (n : ℕ) (U : QubitMatrix n)
    (hAlg : CollectiveConservation.AlgebraicMatrix U) (bits : Binary) : Binary :=
  instanceOutput (request (encodeNat n) (firstPayload bits) (firstPayload (secondPayload bits))
    (nativeFixedTargetCircuit G n U hAlg (secondPayload (secondPayload bits))))

theorem bitPolyTime_output (G : GateLibrary) (n : ℕ) (U : QubitMatrix n)
    (hAlg : CollectiveConservation.AlgebraicMatrix U) : BitPolyTime (output G n U hAlg) := by
  unfold output request
  have h := (bitPolyTime_nativeFixedTargetCircuit G n U hAlg).comp
    (bitPolyTime_secondPayload.comp bitPolyTime_secondPayload)
  simpa only [Function.comp_def] using bitPolyTime_instanceOutput.comp
    (bitPolyTime_pack (bitPolyTime_const (encodeNat n)) (bitPolyTime_pack bitPolyTime_firstPayload
      (bitPolyTime_pack (bitPolyTime_firstPayload.comp bitPolyTime_secondPayload) h)))

theorem output_correct (U : QubitMatrix n)
    (hU : U ∈ commutatorClosure (nativeMatrixMonoid G n))
    (hAlg : CollectiveConservation.AlgebraicMatrix U) (x y accuracy : Binary)
    (hx : x.length = n) (hy : y.length = n) :
    ∃ i : Instance (nativeSignature G),
      decodeInstance (nativeSignature G) (output G n U hAlg (pack x (pack y accuracy))) = some i ∧
      let a := U (endpoint y hy) (endpoint x hx)
      let ε := 1/(accuracy.length+1:ℝ)
      ‖i.amplitude-a‖ ≤ ε ∧ |i.modulus-‖a‖| ≤ ε ∧ |i.probability-‖a‖^2| ≤ 2*ε := by
  obtain ⟨c,hc,he⟩ := nativeFixedTargetCircuit_correct G n U hU hAlg accuracy
  let i := nativeInstance x y c hx hy
  let a := U (endpoint y hy) (endpoint x hx)
  let ε : ℝ := 1/(accuracy.length+1:ℝ)
  have hdec : decodeInstance (nativeSignature G) (output G n U hAlg (pack x (pack y accuracy))) =
      some i := by
    simp only [output, firstPayload_pack, secondPayload_pack, hc, instanceOutput_encoded x y c hx hy,
      decode_encode_instance, i]
  have hentry := entry_norm_le_operator_norm (evaluate c-U) (endpoint x hx) (endpoint y hy)
  have heq : ‖i.amplitude-a‖ ≤ ε := by
    rw [nativeInstance_amplitude]
    simpa only [a, ε, Matrix.sub_apply, operatorNorm, Matrix.l2_opNorm_toEuclideanCLM,
      operatorNorm_eq] using hentry.trans (by simpa only [operatorNorm_eq, Matrix.l2_opNorm_toEuclideanCLM] using he)
  have hmod : |i.modulus - ‖a‖| ≤ ε := (abs_norm_sub_norm_le _ _).trans heq
  have hUu : IsUnitary U := Unitary.mem_iff.mp (commutatorClosure_unitary (nativeMatrixMonoid G n)
    (nativeMatrixMonoid_closed G n) (nativeMatrixMonoid_unitary G n) (nativeMatrixMonoid_star G n) hU)
  have hm : i.modulus ≤ 1 := by
    unfold Instance.modulus
    rw [nativeInstance_amplitude]
    exact (evaluate_isUnitary c).entry_norm_le_one _ _
  refine ⟨i,hdec,heq,hmod,?_⟩
  rw [Instance.probability_eq_modulus_sq]
  exact PromiseGapArithmetic.squared_error_le_twice (norm_nonneg _) hm (norm_nonneg _)
    (hUu.entry_norm_le_one _ _) hmod

end
end AdditiveDichotomyRebuild.NativeFixedTargetInstance
