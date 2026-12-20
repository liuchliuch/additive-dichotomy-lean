import AdditiveDichotomyRebuild.BinaryFiniteLocalPauliCircuitBits

/-! A literal signed local Pauli transition. All signs are fixed Boolean
truth tables; accumulating them uses exact Boolean xor, without numerical
approximation. Every table key is read from the immutable old array. -/
namespace AdditiveDichotomyRebuild.BinaryFiniteLocalPauliCircuit
open GateSemantics PauliSamplingCoordinates ComputationalBitModel Computability
open BinaryBlockDecoderMachine BinarySecondBlockDecoder BinaryConditionalMachine
open BinaryProductGateUpdate (request arrayField gatePayload applicationField applicationData
  arrayField_request applicationField_request bitPolyTime_arrayField bitPolyTime_applicationField
  bitPolyTime_gatePayload gatePayload_encoded)
open BinaryNativeApplicationParser (rawApplicationCodec)
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)
open BinaryNaturalDivision (bitPolyTime_const)
noncomputable section
set_option backward.isDefEq.respectTransparency false

def signEntries {k : ℕ} (ε : Label k → Bool) : List (Binary × (Binary → Binary)) :=
  (Finset.univ : Finset (Label k)).toList.map (fun x => (tupleCode x, fun _ => [ε x]))

def localSignOutput {k : ℕ} (ε : Label k → Bool) : Binary → Binary :=
  dispatchBy (localKey (k := k)) (fun _ => [false]) (signEntries ε)

theorem bitPolyTime_localSignOutput {k : ℕ} (ε : Label k → Bool) : BitPolyTime (localSignOutput ε) := by
  apply bitPolyTime_dispatchBy (bitPolyTime_readPorts _) (bitPolyTime_const _)
  intro e he
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp he
  exact bitPolyTime_const _

theorem localSignOutput_on_encoded {G : GateLibrary} {n : ℕ} (a : GateApplication G n)
    (ε : Label (G.arity a.gate) → Bool) (clock : Binary) (v : Label n) :
    localSignOutput ε (request clock (arrayCode v) (rawApplicationCodec.put (applicationData a))) =
      [ε (restrictLabel a.placement v)] := by
  apply dispatchBy_eq_of_mem _ _ _ _ (tupleCode (restrictLabel a.placement v))
    (fun _ => [ε (restrictLabel a.placement v)]) _ _ (localKey_on_encoded a clock v)
  · simp only [signEntries,List.map_map,Function.comp_def]
    exact (Finset.nodup_toList _).map (tupleCode_injective _)
  · exact List.mem_map.mpr ⟨restrictLabel a.placement v,by simp,rfl⟩

def signBranches (G : GateLibrary) (ε : ∀ g, Label (G.arity g) → Bool) :
    List (ℕ × (Binary → Binary)) :=
  List.ofFn (fun g : Fin G.size => (g.val,localSignOutput (ε g)))

def gateSignOutput (G : GateLibrary) (ε : ∀ g, Label (G.arity g) → Bool) : Binary → Binary :=
  dispatchNatural gatePayload (fun _ => [false]) (signBranches G ε)

theorem bitPolyTime_gateSignOutput (G : GateLibrary) (ε : ∀ g, Label (G.arity g) → Bool) :
    BitPolyTime (gateSignOutput G ε) := by
  apply bitPolyTime_dispatchNatural bitPolyTime_gatePayload (bitPolyTime_const _)
  intro e he
  obtain ⟨g,rfl⟩ := List.mem_ofFn.mp he
  exact bitPolyTime_localSignOutput _

theorem gateSignOutput_on_encoded (G : GateLibrary) (ε : ∀ g, Label (G.arity g) → Bool)
    {n : ℕ} (a : GateApplication G n) (clock : Binary) (v : Label n) :
    gateSignOutput G ε (request clock (arrayCode v) (rawApplicationCodec.put (applicationData a))) =
      [ε a.gate (restrictLabel a.placement v)] := by
  have hs : gateSignOutput G ε
      (request clock (arrayCode v) (rawApplicationCodec.put (applicationData a))) =
      localSignOutput (ε a.gate)
        (request clock (arrayCode v) (rawApplicationCodec.put (applicationData a))) := by
    apply BinaryAlgebraicTableLookup.dispatchNatural_eq_of_mem gatePayload (fun _ => [false])
      (signBranches G ε) _ a.gate.val (localSignOutput (ε a.gate)) _ _
      (gatePayload_encoded a clock (arrayCode v))
    · simp only [signBranches,List.map_ofFn,Function.comp_def]
      exact List.nodup_ofFn_ofInjective Fin.val_injective
    · exact List.mem_ofFn.mpr ⟨a.gate,rfl⟩
  rw [hs,localSignOutput_on_encoded]

def xorWord (bits : Binary) : Binary :=
  if (firstPayload bits).head? = some true then
    (if (secondPayload bits).head? = some true then [false] else [true])
  else (if (secondPayload bits).head? = some true then [true] else [false])

theorem bitPolyTime_xorWord : BitPolyTime xorWord := by
  have hp := (bitPolyTime_headEq true).comp bitPolyTime_firstPayload
  have hq := (bitPolyTime_headEq true).comp bitPolyTime_secondPayload
  unfold xorWord
  exact hp.ite (hq.ite (bitPolyTime_const _) (bitPolyTime_const _))
    (hq.ite (bitPolyTime_const _) (bitPolyTime_const _))

@[simp] theorem xorWord_pack (a b : Bool) : xorWord (pack [a] [b]) = [Bool.xor a b] := by
  cases a <;> cases b <;> simp [xorWord]

def signedArrayCode {n : ℕ} (v : Label n) (s : Bool) : Binary := pack (arrayCode v) [s]

@[simp] theorem signedArrayCode_length {n : ℕ} (v : Label n) (s : Bool) :
    (signedArrayCode v s).length = 10*n+4 := by
  simp only [signedArrayCode,pack,List.length_append,length_block,arrayCode_length,List.length_singleton]
  omega

def unsignedRequest (bits : Binary) : Binary :=
  request (firstPayload bits) (firstPayload (arrayField bits)) (applicationField bits)

theorem bitPolyTime_unsignedRequest : BitPolyTime unsignedRequest := by
  unfold unsignedRequest request
  simpa only [Function.comp_def,pack,binaryCodec] using bitPolyTime_firstPayload.pair
    ((bitPolyTime_firstPayload.comp bitPolyTime_arrayField).pair bitPolyTime_applicationField)

@[simp] theorem unsignedRequest_signed {n : ℕ} (clock app : Binary) (v : Label n) (s : Bool) :
    unsignedRequest (request clock (signedArrayCode v s) app) = request clock (arrayCode v) app := by
  simp [unsignedRequest,signedArrayCode,request,arrayField,applicationField]

def signedGateOutput (G : GateLibrary)
    (π : ∀ g, Equiv.Perm (Label (G.arity g))) (ε : ∀ g, Label (G.arity g) → Bool)
    (bits : Binary) : Binary :=
  pack (gateOutput G π (unsignedRequest bits))
    (xorWord (pack (secondPayload (arrayField bits)) (gateSignOutput G ε (unsignedRequest bits))))

theorem bitPolyTime_signedGateOutput (G : GateLibrary)
    (π : ∀ g, Equiv.Perm (Label (G.arity g))) (ε : ∀ g, Label (G.arity g) → Bool) :
    BitPolyTime (signedGateOutput G π ε) := by
  have ha := (bitPolyTime_gateOutput G π).comp bitPolyTime_unsignedRequest
  have hs := (bitPolyTime_gateSignOutput G ε).comp bitPolyTime_unsignedRequest
  have hx := bitPolyTime_xorWord.comp
    ((bitPolyTime_secondPayload.comp bitPolyTime_arrayField).pair hs)
  unfold signedGateOutput
  simpa only [Function.comp_def,pack,binaryCodec] using ha.pair hx

def signedStep {G : GateLibrary} (π : ∀ g, Equiv.Perm (Label (G.arity g)))
    (ε : ∀ g, Label (G.arity g) → Bool) {n : ℕ} (a : GateApplication G n)
    (v : Label n × Bool) : Label n × Bool :=
  (step π a v.1, Bool.xor v.2 (ε a.gate (restrictLabel a.placement v.1)))

theorem signedGateOutput_on_encoded (G : GateLibrary)
    (π : ∀ g, Equiv.Perm (Label (G.arity g))) (ε : ∀ g, Label (G.arity g) → Bool)
    {n : ℕ} (a : GateApplication G n) (clock : Binary) (v : Label n) (s : Bool) :
    signedGateOutput G π ε (request clock (signedArrayCode v s)
      (rawApplicationCodec.put (applicationData a))) =
      signedArrayCode (signedStep π ε a (v,s)).1 (signedStep π ε a (v,s)).2 := by
  unfold signedGateOutput
  rw [unsignedRequest_signed,gateOutput_on_encoded,gateSignOutput_on_encoded]
  simp only [arrayField_request,signedArrayCode,secondPayload_pack,xorWord_pack,signedStep]

end
end AdditiveDichotomyRebuild.BinaryFiniteLocalPauliCircuit
