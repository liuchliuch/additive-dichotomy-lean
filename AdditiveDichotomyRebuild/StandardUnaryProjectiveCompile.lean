import AdditiveDichotomyRebuild.StandardUnaryFlow
import AdditiveDichotomyRebuild.ProjectiveTracelessExponential
import AdditiveDichotomyRebuild.NativeCircuitCompiler

/-! Every fixed algebraic one-qubit unitary has an actual polynomial-time
standard H/T circuit generator up to a fixed unit phase. -/
namespace AdditiveDichotomyRebuild.StandardUnaryProjectiveCompile
open GateSemantics ComputationalBitModel PositiveNativeWordCodec
open StandardQuantumGateLibrary StandardUnaryFlow NativeCircuitCompiler
open ClosedMatrixFlowLie ClosedMatrixIdentityComponent ClosedMatrixCommutatorClosure
open NativeLocalMatrixLog ProjectiveTracelessExponential
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem exists_projective_compilation (U : QubitMatrix 1) (hU : IsUnitary U)
    (hAlg : CollectiveConservation.AlgebraicMatrix U) :
    ∃ (z : ℂ) (program : Binary → Binary), ‖z‖ = 1 ∧ BitPolyTime program ∧
      ∀ bits, ∃ c : Circuit standardLibrary 1, program bits = encodeCircuit c ∧
        operatorNorm (evaluate c-z • U) ≤ 1/(bits.length+1:ℝ) := by
  obtain ⟨z,hz,_,hVAlg,hmem⟩ := exists_algebraic_phase_mem_commutatorClosure (standardGroup 1)
    (nativeMatrixMonoid_unitary standardLibrary 1)
    (fun _ hskew htrace => traceless_skew_mem_standard_unary hskew htrace) U hU hAlg
  refine ⟨z,nativeFixedTargetCircuit standardLibrary 1 (z • U) hVAlg,hz,?_,?_⟩
  · exact bitPolyTime_nativeFixedTargetCircuit _ _ _ _
  · exact nativeFixedTargetCircuit_correct _ _ _ hmem hVAlg

end
end AdditiveDichotomyRebuild.StandardUnaryProjectiveCompile
