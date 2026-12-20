import AdditiveDichotomyRebuild.PositiveNativeWordCompiler
import AdditiveDichotomyRebuild.BinaryProductEndpointRounding
import AdditiveDichotomyRebuild.BinaryProductCircuitInstanceCoordinates

/-! Output of positive word compilation in the paper's original instance
syntax. Gate payloads lose only the outer stream escapes. The native gate
indices, ordered wire lists, width and complete endpoints are preserved. -/
namespace AdditiveDichotomyRebuild.PositiveNativeWordInstance
open GateSemantics ComputationalBitModel Computability PositiveWordSubstitution
open PositiveNativeWordCodec PositiveNativeWordCompiler
open BinaryBlockDecoderMachine BinarySecondBlockDecoder
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)
open BinaryNaturalDivision (bitPolyTime_const)
open BinaryNativeApplicationParser (rawApplicationCodec)
open BinaryProductEndpoint (flattenStream bitPolyTime_flattenStream flattenStream_encoded)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

def rawCircuitOutput (bits : Binary) : Binary :=
  block (firstPayload bits) ++ flattenStream (afterFirstBlock bits)

theorem bitPolyTime_rawCircuitOutput : BitPolyTime rawCircuitOutput :=
  (BinaryCodecMachine.bitPolyTime_block.comp bitPolyTime_firstPayload).append
    (bitPolyTime_flattenStream.comp bitPolyTime_afterFirstBlock)

theorem rawCircuitOutput_encoded {G : GateLibrary} {n : ℕ} (c : Circuit G n) :
    rawCircuitOutput (encodeCircuit c) = (rawApplicationCodec.list).put (c.map rawApplication) := by
  rw [encodeCircuit_eq]
  simp only [rawCircuitOutput, natCodec, firstPayload_block_append, afterFirstBlock_block_append,
    flattenStream_encoded, Codec.list, List.length_map, List.flatMap_map]
  rfl

def request (width input output circuit : Binary) : Binary :=
  pack width (pack input (pack output circuit))

def inputField (bits : Binary) : Binary := firstPayload (secondPayload bits)
def outputField (bits : Binary) : Binary := firstPayload (secondPayload (secondPayload bits))
def circuitField (bits : Binary) : Binary := secondPayload (secondPayload (secondPayload bits))

theorem bitPolyTime_inputField : BitPolyTime inputField :=
  bitPolyTime_firstPayload.comp bitPolyTime_secondPayload
theorem bitPolyTime_outputField : BitPolyTime outputField :=
  bitPolyTime_firstPayload.comp (bitPolyTime_secondPayload.comp bitPolyTime_secondPayload)
theorem bitPolyTime_circuitField : BitPolyTime circuitField :=
  bitPolyTime_secondPayload.comp (bitPolyTime_secondPayload.comp bitPolyTime_secondPayload)

def instanceOutput (bits : Binary) : Binary :=
  block (firstPayload bits) ++ block (inputField bits) ++ block (outputField bits) ++
    rawCircuitOutput (circuitField bits)

theorem bitPolyTime_instanceOutput : BitPolyTime instanceOutput :=
  (((BinaryCodecMachine.bitPolyTime_block.comp bitPolyTime_firstPayload).append
    (BinaryCodecMachine.bitPolyTime_block.comp bitPolyTime_inputField)).append
    (BinaryCodecMachine.bitPolyTime_block.comp bitPolyTime_outputField)).append
    (bitPolyTime_rawCircuitOutput.comp bitPolyTime_circuitField)

theorem rawApplication_valid {G : GateLibrary} {n : ℕ} (a : GateApplication G n) :
    (rawApplication a).Valid (nativeSignature G) n := by
  refine ⟨a.gate.isLt, by simp [rawApplication, nativeSignature], ?_, ?_⟩
  · exact List.nodup_ofFn_ofInjective (fun _ _ h => a.placement.injective (Fin.ext h))
  · intro wire hw
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw
    exact (a.placement i).isLt

def nativeInstance {G : GateLibrary} {n : ℕ} (x y : Binary) (c : Circuit G n)
    (hx : x.length = n) (hy : y.length = n) : Instance (nativeSignature G) :=
  ⟨(n, x, y, c.map rawApplication), hx, hy, fun a ha => by
    obtain ⟨g, _, rfl⟩ := List.mem_map.mp ha
    exact rawApplication_valid g⟩

@[simp] theorem nativeInstance_width {G : GateLibrary} {n : ℕ} (x y : Binary) (c : Circuit G n)
    (hx : x.length = n) (hy : y.length = n) : (nativeInstance x y c hx hy).width = n := rfl

@[simp] theorem nativeInstance_circuit {G : GateLibrary} {n : ℕ} (x y : Binary) (c : Circuit G n)
    (hx : x.length = n) (hy : y.length = n) : (nativeInstance x y c hx hy).circuit = c := by
  apply (List.map_injective_iff.mpr (rawApplication_injective G n))
  exact BinaryProductCircuitInstanceCoordinates.circuit_applicationData (nativeInstance x y c hx hy)

def endpoint {n : ℕ} (bits : Binary) (h : bits.length = n) : Bits n :=
  fun i => if bits[i.val]'(by rw [h]; exact i.isLt) then 1 else 0

@[simp] theorem nativeInstance_amplitude {G : GateLibrary} {n : ℕ} (x y : Binary) (c : Circuit G n)
    (hx : x.length = n) (hy : y.length = n) :
    (nativeInstance x y c hx hy).amplitude = evaluate c (endpoint y hy) (endpoint x hx) := by
  rw [Instance.amplitude_eq_native, nativeInstance_circuit]
  rfl

theorem instanceOutput_encoded {G : GateLibrary} {n : ℕ} (x y : Binary) (c : Circuit G n)
    (hx : x.length = n) (hy : y.length = n) :
    instanceOutput (request (encodeNat n) x y (encodeCircuit c)) = encodeInstance (nativeInstance x y c hx hy) := by
  simp only [instanceOutput, request, inputField, outputField, circuitField, firstPayload_pack, secondPayload_pack,
    rawCircuitOutput_encoded, encodeInstance, nativeInstance, rawCodec, Codec.pair, natCodec, binaryCodec, List.append_assoc]
  rfl

/-- The request includes the two complete endpoints and the signed-compiler
request, `pack input (pack output (pack accuracy signedWord))`. -/
def compileInstanceOutput (G : GateLibrary) (n : ℕ) (bits : Binary) : Binary :=
  instanceOutput (request (encodeNat n) (firstPayload bits) (inputField bits)
    (compileOutput G n (secondPayload (secondPayload bits))))

theorem bitPolyTime_compileInstanceOutput (G : GateLibrary) (n : ℕ) :
    BitPolyTime (compileInstanceOutput G n) := by
  unfold compileInstanceOutput request
  simpa only [Function.comp_def, pack, binaryCodec] using bitPolyTime_instanceOutput.comp
    ((bitPolyTime_const (encodeNat n)).pair
      (bitPolyTime_firstPayload.pair (bitPolyTime_inputField.pair
        ((bitPolyTime_compileOutput G n).comp (bitPolyTime_secondPayload.comp bitPolyTime_secondPayload)))))

theorem compileInstanceOutput_decodes {G : GateLibrary} {n : ℕ} (x y r : Binary)
    (w : SignedWord G n) (hx : x.length = n) (hy : y.length = n) :
    decodeInstance (nativeSignature G)
      (compileInstanceOutput G n (pack x (pack y (pack r (encodeSignedWord w))))) =
      some (nativeInstance x y (compiledCircuit r w) hx hy) := by
  simp only [compileInstanceOutput, inputField, firstPayload_pack, secondPayload_pack,
    compileOutput_encoded, instanceOutput_encoded x y (compiledCircuit r w) hx hy, decode_encode_instance]

/-- Complete endpoint error on the actual decoded instance, simultaneously
for the three observables used in the reduction. -/
theorem compiledInstance_endpoint_error {G : GateLibrary} {n : ℕ} (x y r : Binary)
    (w : SignedWord G n) (hx : x.length = n) (hy : y.length = n) :
    let i := nativeInstance x y (compiledCircuit r w) hx hy
    let a := evaluateSigned w (endpoint y hy) (endpoint x hx)
    let ε := 1 / ((r.length:ℝ)+1)
    ‖i.amplitude - a‖ ≤ ε ∧ |i.modulus - ‖a‖| ≤ ε ∧
      |i.probability - ‖a‖^2| ≤ 2*ε := by
  have h := complete_endpoint_error_le (compiledCircuit r w) w (endpoint x hx) (endpoint y hy)
  have he := compiledCircuit_error r w
  dsimp only
  rw [Instance.probability_eq_modulus_sq, Instance.modulus, nativeInstance_amplitude]
  change ‖amplitude (compiledCircuit r w) (endpoint x hx) (endpoint y hy) - _‖ ≤ _ ∧
    |modulus (compiledCircuit r w) (endpoint x hx) (endpoint y hy) - _| ≤ _ ∧
    |probability (compiledCircuit r w) (endpoint x hx) (endpoint y hy) - _| ≤ _
  exact ⟨h.1.trans he, h.2.1.trans he, h.2.2.trans (mul_le_mul_of_nonneg_left he (by norm_num))⟩

end
end AdditiveDichotomyRebuild.PositiveNativeWordInstance
