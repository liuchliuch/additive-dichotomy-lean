import AdditiveDichotomyRebuild.BinaryFiniteLocalPauliCircuitGate
import AdditiveDichotomyRebuild.BinaryFiniteLocalPermutationCircuitBits
import AdditiveDichotomyRebuild.BinaryCappedFold
import AdditiveDichotomyRebuild.BinaryNativeApplicationParserStream
import AdditiveDichotomyRebuild.BinaryProductCircuitInstanceCoordinates

/-! Actual forward and reverse traversal of original native circuit
applications. The only loop clocks are physical stream lengths. Reverse
traversal reverses that stream and uses fixed inverse permutation tables;
the native library need not contain inverse gates. -/
namespace AdditiveDichotomyRebuild.BinaryFiniteLocalPauliCircuit

open GateSemantics PauliSamplingCoordinates ComputationalBitModel Computability
open BinaryFiniteLocalPermutationCircuit (reverseStream bitPolyTime_reverseStream reverseStream_stream)
open BinaryBlockDecoderMachine BinarySecondBlockDecoder BinaryFramedListFold
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)
open BinaryNaturalDivision (bitPolyTime_const)
open BinaryNativeApplicationParser (rawApplicationCodec instanceApplicationStream)
open BinaryProductGateUpdate (applicationData)
open MonomialCircuitEstimator (LibraryMonomialIn)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

def propagate {G : GateLibrary}
    (π : (g : Fin G.size) → Equiv.Perm (Label (G.arity g))) {n : ℕ} :
    Circuit G n → Label n → Label n
  | [], v => v
  | a :: c, v => propagate π c (step π a v)

theorem propagate_append {G : GateLibrary}
    (π : (g : Fin G.size) → Equiv.Perm (Label (G.arity g))) {n : ℕ}
    (c d : Circuit G n) (v : Label n) :
    propagate π (c ++ d) v = propagate π d (propagate π c v) := by
  induction c generalizing v with
  | nil => rfl
  | cons a c ih => exact ih (step π a v)

def encodeApplication {G : GateLibrary} {n : ℕ} (a : GateApplication G n) : Binary :=
  rawApplicationCodec.put (applicationData a)

theorem raw_fold_arrayCode (G : GateLibrary)
    (π : (g : Fin G.size) → Equiv.Perm (Label (G.arity g))) {n : ℕ}
    (c : Circuit G n) (v : Label n) :
    (c.map encodeApplication).foldl (BinaryCappedFold.rawUpdate (gateOutput G π) []) (arrayCode v) =
      arrayCode (propagate π c v) := by
  induction c generalizing v with
  | nil => rfl
  | cons a c ih =>
    simp only [List.map_cons, List.foldl_cons, BinaryCappedFold.rawUpdate, encodeApplication]
    have hstep := gateOutput_on_encoded G π a [] v
    change gateOutput G π (pack [] (pack (arrayCode v)
      (rawApplicationCodec.put (applicationData a)))) = _ at hstep
    rw [hstep]
    exact ih (step π a v)

theorem capped_circuit_correct (G : GateLibrary)
    (π : (g : Fin G.size) → Equiv.Perm (Label (G.arity g))) {n : ℕ}
    (c : Circuit G n) (v : Label n) :
    BinaryCappedFold.foldOutput (gateOutput G π)
      (BinaryCappedFold.state [] (BinaryUnaryLengthMachine.lengthClock (arrayCode v))
        (arrayCode v) (stream (c.map encodeApplication))) = arrayCode (propagate π c v) := by
  rw [BinaryCappedFold.foldOutput_uncapped]
  · exact raw_fold_arrayCode G π c v
  · intro k hk
    rw [← List.map_take, raw_fold_arrayCode, arrayCode_length,
      BinaryUnaryLengthMachine.lengthClock_length, arrayCode_length]

/-- The request contains an original circuit description and a framed
complete configuration. The configuration's physical length supplies the
cap; neither the binary width nor gate count supplies a loop budget. -/
def circuitRequest (description configuration : Binary) : Binary := pack description configuration

def inputState (G : GateLibrary) (backwards : Bool) (bits : Binary) : Binary :=
  BinaryCappedFold.state [] (BinaryUnaryLengthMachine.lengthClock (secondPayload bits))
    (secondPayload bits)
    (if backwards then reverseStream (instanceApplicationStream (nativeSignature G) (firstPayload bits))
     else instanceApplicationStream (nativeSignature G) (firstPayload bits))

def output (G : GateLibrary)
    (π : (g : Fin G.size) → Equiv.Perm (Label (G.arity g)))
    (backwards : Bool) (bits : Binary) : Binary :=
  BinaryCappedFold.foldOutput
    (gateOutput G (if backwards then fun g => (π g).symm else π))
    (inputState G backwards bits)

theorem bitPolyTime_inputState (G : GateLibrary) (backwards : Bool) :
    BitPolyTime (inputState G backwards) := by
  have happ := (BinaryNativeApplicationParser.bitPolyTime_instanceApplicationStream
    (nativeSignature G)).comp bitPolyTime_firstPayload
  have hr : BitPolyTime (fun bits => reverseStream
      (instanceApplicationStream (nativeSignature G) (firstPayload bits))) := by
    simpa only [Function.comp_def] using bitPolyTime_reverseStream.comp happ
  have hstream : BitPolyTime (fun bits =>
      if backwards then reverseStream (instanceApplicationStream (nativeSignature G) (firstPayload bits))
      else instanceApplicationStream (nativeSignature G) (firstPayload bits)) := by
    cases backwards
    · exact happ
    · exact hr
  unfold inputState
  exact BinaryCappedFold.bitPolyTime_state (bitPolyTime_const [])
    (BinaryUnaryLengthMachine.bitPolyTime_lengthClock.comp bitPolyTime_secondPayload)
    bitPolyTime_secondPayload hstream

/-- Unconditional actual polynomial running time, including malformed
descriptions, out-of-range ports, and exponentially large binary headers. -/
theorem bitPolyTime_output (G : GateLibrary)
    (π : (g : Fin G.size) → Equiv.Perm (Label (G.arity g))) (backwards : Bool) :
    BitPolyTime (output G π backwards) := by
  unfold output
  simpa only [Function.comp_def] using
    (BinaryCappedFold.bitPolyTime_foldOutput (bitPolyTime_gateOutput G _)).comp
      (bitPolyTime_inputState G backwards)

theorem output_forward_encoded (G : GateLibrary)
    (π : (g : Fin G.size) → Equiv.Perm (Label (G.arity g)))
    (i : Instance (nativeSignature G)) (v : Label i.width) :
    output G π false (circuitRequest (encodeInstance i) (arrayCode v)) =
      arrayCode (propagate π i.circuit v) := by
  unfold output inputState circuitRequest
  simp only [firstPayload_pack, secondPayload_pack, Bool.false_eq_true, ite_false,
    BinaryNativeApplicationParser.instanceApplicationStream_encoded]
  rw [← BinaryProductCircuitInstanceCoordinates.circuit_encoded_applications]
  exact capped_circuit_correct G π i.circuit v

theorem output_reverse_encoded (G : GateLibrary)
    (π : (g : Fin G.size) → Equiv.Perm (Label (G.arity g)))
    (i : Instance (nativeSignature G)) (v : Label i.width) :
    output G π true (circuitRequest (encodeInstance i) (arrayCode v)) =
      arrayCode (propagate (fun g => (π g).symm) i.circuit.reverse v) := by
  unfold output inputState circuitRequest
  simp only [firstPayload_pack, secondPayload_pack, ite_true,
    BinaryNativeApplicationParser.instanceApplicationStream_encoded, reverseStream_stream]
  rw [← BinaryProductCircuitInstanceCoordinates.circuit_encoded_applications, ← List.map_reverse]
  exact capped_circuit_correct G (fun g => (π g).symm) i.circuit.reverse v

end
end AdditiveDichotomyRebuild.BinaryFiniteLocalPauliCircuit
