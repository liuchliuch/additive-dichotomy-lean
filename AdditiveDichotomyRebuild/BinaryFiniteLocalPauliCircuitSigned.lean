import AdditiveDichotomyRebuild.BinaryFiniteLocalPauliCircuitSignedGate

/-! One physical capped circuit traversal keeps a four-valued Pauli
configuration and its exact sign. Reverse traversal uses the inverse
fixed local tables and reversed original application stream. -/
namespace AdditiveDichotomyRebuild.BinaryFiniteLocalPauliCircuit
open GateSemantics PauliSamplingCoordinates ComputationalBitModel
open BinaryBlockDecoderMachine BinarySecondBlockDecoder BinaryFramedListFold
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)
open BinaryNaturalDivision (bitPolyTime_const)
open BinaryProductGateUpdate (applicationData)
open BinaryNativeApplicationParser (rawApplicationCodec instanceApplicationStream)
open BinaryFiniteLocalPermutationCircuit (reverseStream bitPolyTime_reverseStream reverseStream_stream
  flattenConfiguration bitPolyTime_flattenConfiguration)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

def signedPropagate {G : GateLibrary} (π : ∀ g, Equiv.Perm (Label (G.arity g)))
    (ε : ∀ g, Label (G.arity g) → Bool) {n : ℕ} :
    Circuit G n → (Label n × Bool) → (Label n × Bool)
  | [], v => v
  | a :: c, v => signedPropagate π ε c (signedStep π ε a v)

theorem raw_fold_signedArrayCode (G : GateLibrary)
    (π : ∀ g, Equiv.Perm (Label (G.arity g))) (ε : ∀ g, Label (G.arity g) → Bool)
    {n : ℕ} (c : Circuit G n) (v : Label n × Bool) :
    (c.map encodeApplication).foldl (BinaryCappedFold.rawUpdate (signedGateOutput G π ε) [])
      (signedArrayCode v.1 v.2) =
      signedArrayCode (signedPropagate π ε c v).1 (signedPropagate π ε c v).2 := by
  induction c generalizing v with
  | nil => rfl
  | cons a c ih =>
    simp only [List.map_cons,List.foldl_cons,BinaryCappedFold.rawUpdate,encodeApplication]
    have hs := signedGateOutput_on_encoded G π ε a [] v.1 v.2
    change signedGateOutput G π ε (pack [] (pack (signedArrayCode v.1 v.2)
      (rawApplicationCodec.put (applicationData a)))) = _ at hs
    rw [hs]
    exact ih (signedStep π ε a v)

theorem capped_signed_circuit_correct (G : GateLibrary)
    (π : ∀ g, Equiv.Perm (Label (G.arity g))) (ε : ∀ g, Label (G.arity g) → Bool)
    {n : ℕ} (c : Circuit G n) (v : Label n × Bool) :
    BinaryCappedFold.foldOutput (signedGateOutput G π ε)
      (BinaryCappedFold.state [] (BinaryUnaryLengthMachine.lengthClock (signedArrayCode v.1 v.2))
        (signedArrayCode v.1 v.2) (stream (c.map encodeApplication))) =
      signedArrayCode (signedPropagate π ε c v).1 (signedPropagate π ε c v).2 := by
  rw [BinaryCappedFold.foldOutput_uncapped]
  · exact raw_fold_signedArrayCode G π ε c v
  · intro k hk
    rw [← List.map_take,raw_fold_signedArrayCode,signedArrayCode_length,
      BinaryUnaryLengthMachine.lengthClock_length,signedArrayCode_length]

def signedInputState (G : GateLibrary) (backwards : Bool) (bits : Binary) : Binary :=
  let acc := pack (frameConfiguration (secondPayload bits)) [false]
  BinaryCappedFold.state [] (BinaryUnaryLengthMachine.lengthClock acc) acc
    (if backwards then reverseStream (instanceApplicationStream (nativeSignature G) (firstPayload bits))
     else instanceApplicationStream (nativeSignature G) (firstPayload bits))

theorem bitPolyTime_signedInputState (G : GateLibrary) (backwards : Bool) :
    BitPolyTime (signedInputState G backwards) := by
  have hacc := (bitPolyTime_frameConfiguration.comp bitPolyTime_secondPayload).pair
    (bitPolyTime_const [false])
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
  unfold signedInputState
  simpa only [Function.comp_def,pack,binaryCodec] using
    BinaryCappedFold.bitPolyTime_state (bitPolyTime_const [])
      (BinaryUnaryLengthMachine.bitPolyTime_lengthClock.comp hacc) hacc hstream

def signedResult (G : GateLibrary) (π : ∀ g, Equiv.Perm (Label (G.arity g)))
    (ε : ∀ g, Label (G.arity g) → Bool) (backwards : Bool) (bits : Binary) : Binary :=
  BinaryCappedFold.foldOutput
    (signedGateOutput G (if backwards then fun g => (π g).symm else π)
      (if backwards then fun g p => ε g ((π g).symm p) else ε))
    (signedInputState G backwards bits)

theorem bitPolyTime_signedResult (G : GateLibrary)
    (π : ∀ g, Equiv.Perm (Label (G.arity g))) (ε : ∀ g, Label (G.arity g) → Bool)
    (backwards : Bool) : BitPolyTime (signedResult G π ε backwards) := by
  unfold signedResult
  simpa only [Function.comp_def] using
    (BinaryCappedFold.bitPolyTime_foldOutput (bitPolyTime_signedGateOutput G _ _)).comp
      (bitPolyTime_signedInputState G backwards)

def signedBitOutput (G : GateLibrary) (π : ∀ g, Equiv.Perm (Label (G.arity g)))
    (ε : ∀ g, Label (G.arity g) → Bool) (backwards : Bool) (bits : Binary) : Binary :=
  let result := signedResult G π ε backwards bits
  pack (flattenConfiguration (firstPayload result)) (secondPayload result)

theorem bitPolyTime_signedBitOutput (G : GateLibrary)
    (π : ∀ g, Equiv.Perm (Label (G.arity g))) (ε : ∀ g, Label (G.arity g) → Bool)
    (backwards : Bool) : BitPolyTime (signedBitOutput G π ε backwards) := by
  have hr := bitPolyTime_signedResult G π ε backwards
  unfold signedBitOutput
  simpa only [Function.comp_def,pack,binaryCodec] using
    (bitPolyTime_flattenConfiguration.comp (bitPolyTime_firstPayload.comp hr)).pair
      (bitPolyTime_secondPayload.comp hr)

theorem signedResult_forward_encoded (G : GateLibrary)
    (π : ∀ g, Equiv.Perm (Label (G.arity g))) (ε : ∀ g, Label (G.arity g) → Bool)
    (i : Instance (nativeSignature G)) (v : Label i.width) :
    signedResult G π ε false (circuitRequest (encodeInstance i) (tupleCode v)) =
      signedArrayCode (signedPropagate π ε i.circuit (v,false)).1
        (signedPropagate π ε i.circuit (v,false)).2 := by
  unfold signedResult signedInputState circuitRequest
  simp only [firstPayload_pack,secondPayload_pack,Bool.false_eq_true,ite_false,
    frameConfiguration_tupleCode,BinaryNativeApplicationParser.instanceApplicationStream_encoded]
  rw [← BinaryProductCircuitInstanceCoordinates.circuit_encoded_applications]
  exact capped_signed_circuit_correct G π ε i.circuit (v,false)

theorem signedResult_reverse_encoded (G : GateLibrary)
    (π : ∀ g, Equiv.Perm (Label (G.arity g))) (ε : ∀ g, Label (G.arity g) → Bool)
    (i : Instance (nativeSignature G)) (v : Label i.width) :
    signedResult G π ε true (circuitRequest (encodeInstance i) (tupleCode v)) =
      signedArrayCode
        (signedPropagate (fun g => (π g).symm) (fun g p => ε g ((π g).symm p)) i.circuit.reverse (v,false)).1
        (signedPropagate (fun g => (π g).symm) (fun g p => ε g ((π g).symm p)) i.circuit.reverse (v,false)).2 := by
  unfold signedResult signedInputState circuitRequest
  simp only [firstPayload_pack,secondPayload_pack,ite_true,frameConfiguration_tupleCode,
    BinaryNativeApplicationParser.instanceApplicationStream_encoded,reverseStream_stream]
  rw [← BinaryProductCircuitInstanceCoordinates.circuit_encoded_applications,← List.map_reverse]
  exact capped_signed_circuit_correct G (fun g => (π g).symm) (fun g p => ε g ((π g).symm p)) i.circuit.reverse (v,false)

theorem signedBitOutput_forward_encoded (G : GateLibrary)
    (π : ∀ g, Equiv.Perm (Label (G.arity g))) (ε : ∀ g, Label (G.arity g) → Bool)
    (i : Instance (nativeSignature G)) (v : Label i.width) :
    signedBitOutput G π ε false (circuitRequest (encodeInstance i) (tupleCode v)) =
      pack (tupleCode (signedPropagate π ε i.circuit (v,false)).1)
        [(signedPropagate π ε i.circuit (v,false)).2] := by
  unfold signedBitOutput
  rw [signedResult_forward_encoded]
  simp only [signedArrayCode,firstPayload_pack,secondPayload_pack,flattenConfiguration_arrayCode]

end
end AdditiveDichotomyRebuild.BinaryFiniteLocalPauliCircuit
