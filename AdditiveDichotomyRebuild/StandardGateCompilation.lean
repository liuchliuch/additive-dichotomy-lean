import AdditiveDichotomyRebuild.StandardGateCompilationCore
import AdditiveDichotomyRebuild.StandardAllWidthFlow
import AdditiveDichotomyRebuild.ProjectiveTracelessExponential
import AdditiveDichotomyRebuild.NativeCircuitCompiler

/-! The gate programs are selected from the verified standard commutator
flow and the fixed-width compiler, for arbitrary native gate arity. -/
namespace AdditiveDichotomyRebuild.StandardGateCompilation

open GateSemantics ComputationalBitModel StandardQuantumGateLibrary
open StandardUnaryFlow NativeCircuitCompiler ProjectiveTracelessExponential NativeLocalMatrixLog
open ClosedMatrixIdentityComponent
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem exists_localProgram (G : GateLibrary) (g : Fin G.size) : Nonempty (LocalProgram G g) := by
  obtain ⟨z,hz,hAlg,hTarget,hMem⟩ := StandardAllWidthFlow.exists_algebraic_phase_mem_standardCommGroup
    (G.matrix g) (G.unitary g) (G.algebraic g)
  let compile := nativeFixedTargetCircuit standardLibrary (G.arity g) (z • G.matrix g) hTarget
  have h (clock : Binary) := nativeFixedTargetCircuit_correct standardLibrary (G.arity g)
    (z • G.matrix g) hMem hTarget clock
  choose c hEncoded hError using h
  refine ⟨⟨z,hz,hAlg,compile,bitPolyTime_nativeFixedTargetCircuit _ _ _ _,c,hEncoded,?_⟩⟩
  intro clock
  simpa only [operatorNorm_eq] using hError clock

def localPrograms (G : GateLibrary) : LocalPrograms G :=
  fun g => Classical.choice (exists_localProgram G g)

/-- Raw original instances can be converted to the actual standard library
with a numerical budget derived from physical input length. -/
theorem probability_compiler (G : GateLibrary) :
    ∃ f : Binary → Binary, BitPolyTime f ∧ ∀ i : Instance (nativeSignature G),
      ∃ j : Instance (nativeSignature standardLibrary), decodeInstance (nativeSignature standardLibrary)
        (f (encodeInstance i)) = some j ∧
      |j.probability-i.probability| ≤ 1/(8*(((encodeInstance i).length:ℝ)+1)^2) := by
  refine ⟨approximationOutput (localPrograms G), bitPolyTime_approximationOutput _, ?_⟩
  intro i
  refine ⟨compiledInstance (localPrograms G) (approximationClock (encodeInstance i)) i, ?_,
    approximation_probability_error _ i⟩
  rw [approximationOutput_encoded, decode_encode_instance]

end
end AdditiveDichotomyRebuild.StandardGateCompilation
