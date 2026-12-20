import AdditiveDichotomyRebuild.BinaryProductCircuitSimulationCore
import AdditiveDichotomyRebuild.BinaryProductStateSizeClock
import AdditiveDichotomyRebuild.BinaryProductEndpoint

/-! The complete actual product-condition estimator program. A physical
request of length `K` supplies a precision clock of length `3*K+5` and a
gate-budget clock of length `K`. Input and output basis words come directly
from the encoded native instance. Initialization, capped circuit simulation,
coordinate selection, contraction, rounded product, and modulus are all
actual finite bit programs composed here. -/
namespace AdditiveDichotomyRebuild.BinaryProductEstimator

open ComputationalBitModel GateSemantics BinaryBlockDecoderMachine BinarySecondBlockDecoder
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)
open BinaryProductStateSize (repeatFixed bitPolyTime_repeatFixed repeatFixed_length)
open BinaryNativeApplicationParser (skipBlocks bitPolyTime_skipBlocks)
noncomputable section

def rawInstance (bits : Binary) : Binary := firstPayload bits
def budget (bits : Binary) : Binary := BinaryUnaryLengthMachine.lengthClock bits
def clock (bits : Binary) : Binary := repeatFixed 3 (budget bits) ++ List.replicate 5 true
def inputBits (bits : Binary) : Binary := secondPayload (rawInstance bits)
def outputBits (bits : Binary) : Binary := firstPayload (skipBlocks 2 (rawInstance bits))
def capacity (bits : Binary) : Binary := BinaryProductStateSize.capClock (pack (clock bits) (inputBits bits))

def simulation (G : GateLibrary) (hG : SatisfiesProductCondition G) (bits : Binary) : Binary :=
  BinaryProductCircuitSimulation.output G hG
    (BinaryProductCircuitSimulation.request (clock bits) (capacity bits) (rawInstance bits))

def endpointRequest (G : GateLibrary) (hG : SatisfiesProductCondition G) (bits : Binary) : Binary :=
  BinaryProductEndpoint.request (clock bits) (simulation G hG bits) (outputBits bits) (budget bits)

def output (G : GateLibrary) (hG : SatisfiesProductCondition G) (bits : Binary) : Binary :=
  BinaryProductEndpoint.output (endpointRequest G hG bits)

theorem bitPolyTime_rawInstance : BitPolyTime rawInstance := bitPolyTime_firstPayload
theorem bitPolyTime_budget : BitPolyTime budget := BinaryUnaryLengthMachine.bitPolyTime_lengthClock

theorem bitPolyTime_clock : BitPolyTime clock := by
  unfold clock
  simpa only [Function.comp_def] using
    (BinarySuffixMachine.bitPolyTime_append_fixed (List.replicate 5 true)).comp
      ((bitPolyTime_repeatFixed 3).comp bitPolyTime_budget)

theorem bitPolyTime_inputBits : BitPolyTime inputBits := bitPolyTime_secondPayload.comp bitPolyTime_rawInstance
theorem bitPolyTime_outputBits : BitPolyTime outputBits :=
  bitPolyTime_firstPayload.comp ((bitPolyTime_skipBlocks 2).comp bitPolyTime_rawInstance)

theorem bitPolyTime_capacity : BitPolyTime capacity := by
  unfold capacity
  simpa only [Function.comp_def,pack,binaryCodec] using BinaryProductStateSize.bitPolyTime_capClock.comp
    (bitPolyTime_clock.pair bitPolyTime_inputBits)

theorem bitPolyTime_simulation (G : GateLibrary) (hG : SatisfiesProductCondition G) :
    BitPolyTime (simulation G hG) := by
  unfold simulation BinaryProductCircuitSimulation.request
  simpa only [Function.comp_def,pack,binaryCodec] using
    (BinaryProductCircuitSimulation.bitPolyTime_output G hG).comp
      (bitPolyTime_clock.pair (bitPolyTime_capacity.pair bitPolyTime_rawInstance))

theorem bitPolyTime_endpointRequest (G : GateLibrary) (hG : SatisfiesProductCondition G) :
    BitPolyTime (endpointRequest G hG) := by
  unfold endpointRequest BinaryProductEndpoint.request
  simpa only [pack,binaryCodec] using bitPolyTime_clock.pair
    ((bitPolyTime_simulation G hG).pair (bitPolyTime_outputBits.pair bitPolyTime_budget))

/-- One actual finite program halts in polynomially many bit steps on
every raw estimation request. Numeric stability and input validity are
used only by subsequent output-correctness theorems. -/
theorem bitPolyTime_output (G : GateLibrary) (hG : SatisfiesProductCondition G) :
    BitPolyTime (output G hG) := by
  unfold output
  simpa only [Function.comp_def] using BinaryProductEndpoint.bitPolyTime_output.comp
    (bitPolyTime_endpointRequest G hG)

@[simp] theorem budget_length (bits : Binary) : (budget bits).length = bits.length :=
  BinaryUnaryLengthMachine.lengthClock_length bits

@[simp] theorem clock_length (bits : Binary) : (clock bits).length = 3*bits.length+5 := by
  simp only [clock,List.length_append,repeatFixed_length,budget_length,List.length_replicate]

theorem capacity_formula (bits : Binary) :
    capacity bits = List.replicate ((inputBits bits).length*(16*(3*bits.length+5)+113)) true := by
  rw [capacity,BinaryProductStateSize.capClock_pack,clock_length]

@[simp] theorem capacity_length (bits : Binary) :
    (capacity bits).length = (inputBits bits).length*(16*(3*bits.length+5)+113) := by
  rw [capacity_formula,List.length_replicate]

@[simp] theorem rawInstance_estimationRequest (description : Binary) (a s : ℕ) :
    rawInstance (estimationRequest description a s) = description := by
  simp only [rawInstance,estimationRequest,Codec.pair,binaryCodec,firstPayload_block_append]

@[simp] theorem inputBits_on_instance {S : Signature} (i : Instance S) (a s : ℕ) :
    inputBits (estimationRequest (encodeInstance i) a s) = i.val.2.1 := by
  simp only [inputBits,rawInstance_estimationRequest,encodeInstance,rawCodec,Codec.pair,
    natCodec,binaryCodec,secondPayload,afterFirstBlock_block_append,firstPayload_block_append]

@[simp] theorem outputBits_on_instance {S : Signature} (i : Instance S) (a s : ℕ) :
    outputBits (estimationRequest (encodeInstance i) a s) = i.val.2.2.1 := by
  simp only [outputBits,rawInstance_estimationRequest,encodeInstance,rawCodec,Codec.pair,
    natCodec,binaryCodec,skipBlocks,afterFirstBlock_block_append,firstPayload_block_append]

theorem simulation_on_request (G : GateLibrary) (hG : SatisfiesProductCondition G)
    (i : Instance (nativeSignature G)) (a s : ℕ) :
    simulation G hG (estimationRequest (encodeInstance i) a s) =
      BinaryProductCircuitSimulation.output G hG
        (BinaryProductCircuitSimulation.request
          (clock (estimationRequest (encodeInstance i) a s))
          (BinaryProductStateSize.capClock
            (pack (clock (estimationRequest (encodeInstance i) a s)) i.val.2.1))
          (encodeInstance i)) := by
  simp only [simulation,capacity,rawInstance_estimationRequest,inputBits_on_instance]

theorem output_eq_endpoint (G : GateLibrary) (hG : SatisfiesProductCondition G) (bits : Binary) :
    output G hG bits = BinaryProductEndpoint.output
      (BinaryProductEndpoint.request (clock bits) (simulation G hG bits) (outputBits bits) (budget bits)) := rfl

theorem output_on_request (G : GateLibrary) (hG : SatisfiesProductCondition G)
    (i : Instance (nativeSignature G)) (a s : ℕ) :
    output G hG (estimationRequest (encodeInstance i) a s) = BinaryProductEndpoint.output
      (BinaryProductEndpoint.request (clock (estimationRequest (encodeInstance i) a s))
        (simulation G hG (estimationRequest (encodeInstance i) a s)) i.val.2.2.1
        (budget (estimationRequest (encodeInstance i) a s))) := by
  rw [output_eq_endpoint,outputBits_on_instance]

end
end AdditiveDichotomyRebuild.BinaryProductEstimator
