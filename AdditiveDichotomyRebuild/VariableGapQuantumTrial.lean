import AdditiveDichotomyRebuild.StandardGateCompilation
import AdditiveDichotomyRebuild.BinaryNativeInstanceSanitize
import AdditiveDichotomyRebuild.StandardEndpointCircuitMachine
import AdditiveDichotomyRebuild.StandardEndpointCircuitMachineCorrectness
import AdditiveDichotomyRebuild.BinaryGapInput
import AdditiveDichotomyRebuild.StandardThresholdCircuitConcentration

/-! The actual standard-gate endpoint trial and its probability error bound. -/
namespace AdditiveDichotomyRebuild.VariableGapQuantumMembership

open GateSemantics ComputationalBitModel MainDichotomySpecification VariableGapSpecification Computability
open StandardGateCompilation StandardQuantumGateLibrary StandardThresholdCircuit
open BinaryNaturalPower (pack)
open BinaryBranchingRecursion (bitPolyTime_pack)
open BinaryUnaryPolynomialClock NativeCompilerClocks
noncomputable section
set_option backward.isDefEq.respectTransparency false

def trialClock : Binary → Binary := polynomialClock 64 4 ∘ incrementClock

theorem bitPolyTime_trialClock : BitPolyTime trialClock :=
  (bitPolyTime_polynomialClock 64 4).comp bitPolyTime_incrementClock

@[simp] theorem trialClock_length (bits : Binary) :
    (trialClock bits).length = trials bits.length := by
  simp only [trialClock, Function.comp_apply, polynomialClock_length, incrementClock_length, trials]

def standardBytes (G : GateLibrary) (bits : Binary) : Binary :=
  instanceOutput (localPrograms G) (pack (approximationClock bits)
    (BinaryNativeInstanceSanitize.sanitize (nativeSignature G) (BinaryGapInput.inputPrefix bits)))

theorem bitPolyTime_standardBytes (G : GateLibrary) : BitPolyTime (standardBytes G) :=
  (bitPolyTime_instanceOutput (localPrograms G)).comp
    (bitPolyTime_pack bitPolyTime_approximationClock
      ((BinaryNativeInstanceSanitize.bitPolyTime_sanitize (nativeSignature G)).comp
        BinaryGapInput.bitPolyTime_inputPrefix))

def trialBytes (G : GateLibrary) : Binary → Binary :=
  StandardEndpointCircuitMachine.output ∘ standardBytes G

theorem bitPolyTime_trialBytes (G : GateLibrary) : BitPolyTime (trialBytes G) :=
  StandardEndpointCircuitMachine.bitPolyTime_output.comp (bitPolyTime_standardBytes G)

def trialInstance (G : GateLibrary) (bits : Binary)
    (i : Instance (nativeSignature G)) : QuantumInstance :=
  StandardEndpointCircuitMachine.endpointQuantumInstance
    (compiledInstance (localPrograms G) (approximationClock bits) i)

theorem trialBytes_encoded {G : GateLibrary} {bits : Binary} {i : Instance (nativeSignature G)}
    (h : BinaryNativeInstanceSanitize.sanitize (nativeSignature G) (BinaryGapInput.inputPrefix bits)
      = encodeInstance i) :
    trialBytes G bits = encodeInstance (trialInstance G bits i).val := by
  simp only [trialBytes, Function.comp_apply, standardBytes, h, instanceOutput_encoded,
    StandardEndpointCircuitMachine.output_encoded, trialInstance]

theorem trial_probability_error {G : GateLibrary} {bits : Binary}
    {i : GapInstance (nativeSignature G)} (h : decodeGapInstance (nativeSignature G) bits = some i) :
    |acceptance (trialInstance G bits i.native) - i.native.probability| ≤
      trialTolerance bits.length := by
  obtain ⟨hp, _, he⟩ := BinaryGapInput.inputFields_decoded h
  have hg := BinaryProductCircuitInstanceCoordinates.circuit_length_le_decoded_length hp
  have hle : (BinaryGapInput.inputPrefix bits).length ≤ bits.length := by
    conv_rhs => rw [he]
    simp
  unfold trialInstance
  rw [StandardEndpointCircuitMachine.acceptance_endpointQuantumInstance]
  have hc := compiledInstance_probability_error (localPrograms G) (approximationClock bits) i.native
  rw [approximationClock_length] at hc
  have hb := approximationBudget (hg.trans hle)
  have heq : 1/(8*((bits.length:ℝ)+1)^2) = trialTolerance bits.length := by
    rw [trialTolerance, gapLowerBound, div_div, mul_comm (8:ℝ)]
  exact hc.trans (hb.trans_eq heq)

end
end AdditiveDichotomyRebuild.VariableGapQuantumMembership
