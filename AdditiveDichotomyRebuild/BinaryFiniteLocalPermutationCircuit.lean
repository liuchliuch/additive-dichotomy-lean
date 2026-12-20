import AdditiveDichotomyRebuild.BinaryFiniteLocalPermutationCircuitGate
import AdditiveDichotomyRebuild.BinaryCappedFold
import AdditiveDichotomyRebuild.BinaryNativeApplicationParserStream
import AdditiveDichotomyRebuild.BinaryProductCircuitInstanceCoordinates

/-! Actual forward and reverse traversal of original native circuit
applications. The only loop clocks are physical stream lengths. Reverse
traversal reverses that stream and uses fixed inverse permutation tables;
the native library need not contain inverse gates. -/
namespace AdditiveDichotomyRebuild.BinaryFiniteLocalPermutationCircuit

open GateSemantics ComputationalBitModel Computability
open BinaryBlockDecoderMachine BinarySecondBlockDecoder BinaryFramedListFold
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)
open BinaryNaturalDivision (bitPolyTime_const)
open BinaryNativeApplicationParser (rawApplicationCodec instanceApplicationStream)
open BinaryProductGateUpdate (applicationData)
open MonomialCircuitEstimator (LibraryMonomialIn)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

def reverseUpdate (bits : Binary) : Binary := block (secondPayload bits) ++ firstPayload bits

theorem bitPolyTime_reverseUpdate : BitPolyTime reverseUpdate :=
  (BinaryCodecMachine.bitPolyTime_block.comp bitPolyTime_secondPayload).append bitPolyTime_firstPayload

theorem reverseUpdate_growth : LinearAccumulatorGrowth reverseUpdate 2 := by
  intro acc item
  simp only [reverseUpdate, firstPayload_pack, secondPayload_pack, List.length_append, length_block]
  omega

def reverseStream (bits : Binary) : Binary := foldStream reverseUpdate (pack [] bits)

theorem bitPolyTime_reverseStream : BitPolyTime reverseStream := by
  unfold reverseStream
  simpa only [Function.comp_def, pack, binaryCodec, id_eq] using
    (bitPolyTime_foldStream_linear bitPolyTime_reverseUpdate reverseUpdate_growth (by decide)).comp
      ((bitPolyTime_const []).pair bitPolyTime_id)

theorem foldl_reverseUpdate (items : List Binary) (acc : Binary) :
    items.foldl (fun a item => reverseUpdate (pack a item)) acc =
      stream items.reverse ++ acc := by
  induction items generalizing acc with
  | nil => simp
  | cons item rest ih =>
    rw [List.foldl_cons, ih]
    simp [reverseUpdate, List.reverse_cons, stream, List.flatMap_append, List.append_assoc]

theorem reverseStream_stream (items : List Binary) :
    reverseStream (stream items) = stream items.reverse := by
  simp [reverseStream, foldStream_pack, foldl_reverseUpdate]

def propagate {G : GateLibrary}
    (π : (g : Fin G.size) → Equiv.Perm (Bits (G.arity g))) {n : ℕ} :
    Circuit G n → Bits n → Bits n
  | [], v => v
  | a :: c, v => propagate π c (step π a v)

theorem propagate_append {G : GateLibrary}
    (π : (g : Fin G.size) → Equiv.Perm (Bits (G.arity g))) {n : ℕ}
    (c d : Circuit G n) (v : Bits n) :
    propagate π (c ++ d) v = propagate π d (propagate π c v) := by
  induction c generalizing v with
  | nil => rfl
  | cons a c ih => exact ih (step π a v)

def encodeApplication {G : GateLibrary} {n : ℕ} (a : GateApplication G n) : Binary :=
  rawApplicationCodec.put (applicationData a)

theorem raw_fold_arrayCode (G : GateLibrary)
    (π : (g : Fin G.size) → Equiv.Perm (Bits (G.arity g))) {n : ℕ}
    (c : Circuit G n) (v : Bits n) :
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
    (π : (g : Fin G.size) → Equiv.Perm (Bits (G.arity g))) {n : ℕ}
    (c : Circuit G n) (v : Bits n) :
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
    (π : (g : Fin G.size) → Equiv.Perm (Bits (G.arity g)))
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
    (π : (g : Fin G.size) → Equiv.Perm (Bits (G.arity g))) (backwards : Bool) :
    BitPolyTime (output G π backwards) := by
  unfold output
  simpa only [Function.comp_def] using
    (BinaryCappedFold.bitPolyTime_foldOutput (bitPolyTime_gateOutput G _)).comp
      (bitPolyTime_inputState G backwards)

theorem output_forward_encoded (G : GateLibrary)
    (π : (g : Fin G.size) → Equiv.Perm (Bits (G.arity g)))
    (i : Instance (nativeSignature G)) (v : Bits i.width) :
    output G π false (circuitRequest (encodeInstance i) (arrayCode v)) =
      arrayCode (propagate π i.circuit v) := by
  unfold output inputState circuitRequest
  simp only [firstPayload_pack, secondPayload_pack, Bool.false_eq_true, ite_false,
    BinaryNativeApplicationParser.instanceApplicationStream_encoded]
  rw [← BinaryProductCircuitInstanceCoordinates.circuit_encoded_applications]
  exact capped_circuit_correct G π i.circuit v

theorem output_reverse_encoded (G : GateLibrary)
    (π : (g : Fin G.size) → Equiv.Perm (Bits (G.arity g)))
    (i : Instance (nativeSignature G)) (v : Bits i.width) :
    output G π true (circuitRequest (encodeInstance i) (arrayCode v)) =
      arrayCode (propagate (fun g => (π g).symm) i.circuit.reverse v) := by
  unfold output inputState circuitRequest
  simp only [firstPayload_pack, secondPayload_pack, ite_true,
    BinaryNativeApplicationParser.instanceApplicationStream_encoded, reverseStream_stream]
  rw [← BinaryProductCircuitInstanceCoordinates.circuit_encoded_applications, ← List.map_reverse]
  exact capped_circuit_correct G (fun g => (π g).symm) i.circuit.reverse v

def nativePerms (G : GateLibrary) (V : UnaryFrame) (h : LibraryMonomialIn G V)
    (g : Fin G.size) : Equiv.Perm (Bits (G.arity g)) :=
  (MonomialCircuitEstimator.nativeTable G V h g).perm

theorem propagate_nativePerms (G : GateLibrary) (V : UnaryFrame)
    (h : LibraryMonomialIn G V) {n : ℕ} (c : Circuit G n) (v : Bits n) :
    propagate (nativePerms G V h) c v = (MonomialCircuitEstimator.circuitTable V h c).perm v := by
  induction c generalizing v with
  | nil => rfl
  | cons a c ih =>
    rw [propagate, ih, step_eq_placedPerm]
    rfl

theorem propagate_reverse_nativePerms (G : GateLibrary) (V : UnaryFrame)
    (h : LibraryMonomialIn G V) {n : ℕ} (c : Circuit G n) (v : Bits n) :
    propagate (fun g => (nativePerms G V h g).symm) c.reverse v =
      (MonomialCircuitEstimator.circuitTable V h c).perm.symm v := by
  induction c generalizing v with
  | nil => rfl
  | cons a c ih =>
    rw [List.reverse_cons, propagate_append, ih]
    simp only [propagate, step_eq_placedPerm]
    rfl

/-- Matrix monomiality supplies the fixed tables internally. Runtime
inputs carry no support oracle, phase table, or native inverse gates. -/
theorem output_native_forward (G : GateLibrary) (V : UnaryFrame)
    (h : LibraryMonomialIn G V) (i : Instance (nativeSignature G)) (v : Bits i.width) :
    output G (nativePerms G V h) false (circuitRequest (encodeInstance i) (arrayCode v)) =
      arrayCode ((MonomialCircuitEstimator.circuitTable V h i.circuit).perm v) := by
  rw [output_forward_encoded, propagate_nativePerms]

theorem output_native_reverse (G : GateLibrary) (V : UnaryFrame)
    (h : LibraryMonomialIn G V) (i : Instance (nativeSignature G)) (v : Bits i.width) :
    output G (nativePerms G V h) true (circuitRequest (encodeInstance i) (arrayCode v)) =
      arrayCode ((MonomialCircuitEstimator.circuitTable V h i.circuit).perm.symm v) := by
  rw [output_reverse_encoded, propagate_reverse_nativePerms]

end
end AdditiveDichotomyRebuild.BinaryFiniteLocalPermutationCircuit
