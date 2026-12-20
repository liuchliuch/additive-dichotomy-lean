import AdditiveDichotomyRebuild.BinaryProductGateUpdateCoordinates
import AdditiveDichotomyRebuild.BinaryAlgebraicTableLookup
import AdditiveDichotomyRebuild.MonomialCircuitEstimator

/-! A fixed Boolean local-permutation table compiled to an actual bit
machine. Ordered port reads use the immutable old configuration; fixed
table branches then write all output ports. No decoded number controls
the number of table entries or port updates. -/
namespace AdditiveDichotomyRebuild.BinaryFiniteLocalPermutationCircuit

open GateSemantics ComputationalBitModel Computability
open BinaryBlockDecoderMachine BinarySecondBlockDecoder
open BinaryFramedArray BinaryFramedListFold BinaryConditionalMachine
open BinaryProductGateUpdate (request arrayField gatePayload portPayload applicationData
  arrayField_request bitPolyTime_arrayField bitPolyTime_gatePayload bitPolyTime_portPayload
  portPayload_encoded gatePayload_encoded putPorts putPorts_mem putPorts_off ofFn_set)
open BinaryNativeApplicationParser (rawApplicationCodec)
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)
open BinaryNaturalDivision (bitPolyTime_const)
noncomputable section
set_option backward.isDefEq.respectTransparency false

def symbol (b : Bit) : Bool := decide (b = 1)

theorem symbol_injective : Function.Injective symbol := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp [symbol] at *

def tupleCode {n : ℕ} (v : Bits n) : Binary := List.ofFn (fun i => symbol (v i))

theorem tupleCode_injective (n : ℕ) : Function.Injective (@tupleCode n) := by
  intro v w h
  have hh := List.ofFn_injective h
  funext i
  exact symbol_injective (congrFun hh i)

def arrayCode {n : ℕ} (v : Bits n) : Binary :=
  stream (List.ofFn (fun i => [symbol (v i)]))

theorem readStream_arrayCode {n : ℕ} (v : Bits n) (i : Fin n) :
    readStream (pack (arrayCode v) (encodeNat i.val)) = [symbol (v i)] := by
  rw [arrayCode, readStream_encoded]
  simp [i.isLt]

theorem writeStream_arrayCode {n : ℕ} (v : Bits n) (i : Fin n) (b : Bit) :
    writeStream (pack (arrayCode v) (pack (encodeNat i.val) [symbol b])) =
      arrayCode (Function.update v i b) := by
  rw [arrayCode, writeStream_encoded, ofFn_set]
  congr 1
  apply congrArg List.ofFn
  funext j
  by_cases h : j = i
  · subst j; simp
  · simp [Function.update_of_ne h]

theorem arrayCode_length {n : ℕ} (v : Bits n) : (arrayCode v).length = 3 * n := by
  have hl : ∀ (items : List Bool), (stream (items.map (fun b => [b]))).length =
      3 * items.length := by
    intro items
    induction items with
    | nil => simp
    | cons b rest ih => simp [stream_cons, length_block, ih, Nat.mul_add, Nat.add_comm]
  simpa only [tupleCode, arrayCode, List.map_ofFn, Function.comp_def, List.length_ofFn]
    using hl (tupleCode v)

def oldSymbol (i : ℕ) (bits : Binary) : Binary :=
  readStream (pack (arrayField bits) (portPayload i bits))

theorem bitPolyTime_oldSymbol (i : ℕ) : BitPolyTime (oldSymbol i) := by
  unfold oldSymbol
  simpa only [Function.comp_def, pack, binaryCodec] using
    bitPolyTime_readStream.comp (bitPolyTime_arrayField.pair (bitPolyTime_portPayload i))

def readPorts {k : ℕ} : List (Fin k) → Binary → Binary
  | [], _ => []
  | i :: rest, bits => oldSymbol i.val bits ++ readPorts rest bits

theorem bitPolyTime_readPorts {k : ℕ} (ports : List (Fin k)) :
    BitPolyTime (readPorts ports) := by
  induction ports with
  | nil => exact bitPolyTime_const []
  | cons i rest ih => exact (bitPolyTime_oldSymbol i.val).append ih

theorem readPorts_on_encoded {G : GateLibrary} {n : ℕ} (a : GateApplication G n)
    (ports : List (Fin (G.arity a.gate))) (clock : Binary) (v : Bits n) :
    readPorts ports (request clock (arrayCode v) (rawApplicationCodec.put (applicationData a))) =
      ports.map (fun i => symbol (v (a.placement i))) := by
  induction ports with
  | nil => rfl
  | cons i rest ih =>
    rw [readPorts, oldSymbol, arrayField_request, portPayload_encoded, readStream_arrayCode, ih]
    rfl

def localKey {k : ℕ} : Binary → Binary := readPorts (List.finRange k)

theorem localKey_on_encoded {G : GateLibrary} {n : ℕ} (a : GateApplication G n)
    (clock : Binary) (v : Bits n) :
    localKey (k := G.arity a.gate)
      (request clock (arrayCode v) (rawApplicationCodec.put (applicationData a))) =
      tupleCode (restrict a.placement v) := by
  rw [localKey, readPorts_on_encoded]
  simp [tupleCode, List.finRange, restrict, Function.comp_def]

theorem dispatchBy_eq_of_mem (key fallback : Binary → Binary)
    (entries : List (Binary × (Binary → Binary)))
    (hkeys : (entries.map Prod.fst).Nodup) (word : Binary) (branch : Binary → Binary)
    (hmem : (word, branch) ∈ entries) (bits : Binary) (hkey : key bits = word) :
    dispatchBy key fallback entries bits = branch bits := by
  induction entries with
  | nil => simp at hmem
  | cons entry entries ih =>
    rcases entry with ⟨w, f⟩
    have hn := List.nodup_cons.mp hkeys
    rcases List.mem_cons.mp hmem with he | hm
    · cases he; simp [dispatchBy, hkey]
    · have hne : word ≠ w := by
        intro he
        exact hn.1 (List.mem_map.mpr ⟨(word, branch), hm, he⟩)
      simp only [dispatchBy, hkey, hne, ite_false]
      exact ih hn.2 hm

def tableEntries {k : ℕ} (π : Equiv.Perm (Bits k)) (i : Fin k) :
    List (Binary × (Binary → Binary)) :=
  (Finset.univ : Finset (Bits k)).toList.map
    (fun x => (tupleCode x, fun _ => [symbol (π x i)]))

def updatedSymbol {k : ℕ} (π : Equiv.Perm (Bits k)) (i : Fin k) : Binary → Binary :=
  dispatchBy (localKey (k := k)) (fun _ => [false]) (tableEntries π i)

theorem bitPolyTime_updatedSymbol {k : ℕ} (π : Equiv.Perm (Bits k)) (i : Fin k) :
    BitPolyTime (updatedSymbol π i) := by
  apply bitPolyTime_dispatchBy (bitPolyTime_readPorts _) (bitPolyTime_const _)
  intro entry he
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
  exact bitPolyTime_const _

theorem updatedSymbol_on_encoded {G : GateLibrary} {n : ℕ} (a : GateApplication G n)
    (π : Equiv.Perm (Bits (G.arity a.gate))) (i : Fin (G.arity a.gate))
    (clock : Binary) (v : Bits n) :
    updatedSymbol π i
      (request clock (arrayCode v) (rawApplicationCodec.put (applicationData a))) =
      [symbol (π (restrict a.placement v) i)] := by
  apply dispatchBy_eq_of_mem _ _ _ _ (tupleCode (restrict a.placement v))
    (fun _ => [symbol (π (restrict a.placement v) i)]) _ _ (localKey_on_encoded a clock v)
  · simp only [tableEntries, List.map_map, Function.comp_def]
    exact (Finset.nodup_toList _).map (tupleCode_injective _)
  · apply List.mem_map.mpr
    exact ⟨restrict a.placement v, by simp, rfl⟩

def writePorts {k : ℕ} (π : Equiv.Perm (Bits k)) : List (Fin k) → Binary → Binary
  | [], bits => arrayField bits
  | i :: rest, bits => writeStream (pack (writePorts π rest bits)
      (pack (portPayload i.val bits) (updatedSymbol π i bits)))

theorem bitPolyTime_writePorts {k : ℕ} (π : Equiv.Perm (Bits k)) (ports : List (Fin k)) :
    BitPolyTime (writePorts π ports) := by
  induction ports with
  | nil => exact bitPolyTime_arrayField
  | cons i rest ih =>
    simpa only [writePorts, Function.comp_def, pack, binaryCodec] using
      bitPolyTime_writeStream.comp
        (ih.pair ((bitPolyTime_portPayload i.val).pair (bitPolyTime_updatedSymbol π i)))

def step {G : GateLibrary} (π : (g : Fin G.size) → Equiv.Perm (Bits (G.arity g)))
    {n : ℕ} (a : GateApplication G n) (v : Bits n) : Bits n :=
  putPorts a.placement (π a.gate (restrict a.placement v)) (List.finRange _) v

theorem step_eq_placedPerm {G : GateLibrary}
    (π : (g : Fin G.size) → Equiv.Perm (Bits (G.arity g)))
    {n : ℕ} (a : GateApplication G n) (v : Bits n) :
    step π a v = MonomialCircuitEstimator.placedPerm a.placement (π a.gate) v := by
  apply eq_of_restrict_eq_of_agreeOff (p := a.placement)
  · funext i
    rw [restrict, step, putPorts_mem _ _ _ _ i (by simp)]
    simp
  · intro j hj
    rw [step, putPorts_off _ _ _ _ j hj]
    exact (fillPlacement_agreeOff a.placement v _ j hj).symm

def branches (G : GateLibrary)
    (π : (g : Fin G.size) → Equiv.Perm (Bits (G.arity g))) :
    List (ℕ × (Binary → Binary)) :=
  List.ofFn (fun g : Fin G.size => (g.val, writePorts (π g) (List.finRange _)))

def gateOutput (G : GateLibrary)
    (π : (g : Fin G.size) → Equiv.Perm (Bits (G.arity g))) : Binary → Binary :=
  dispatchNatural gatePayload arrayField (branches G π)

theorem bitPolyTime_gateOutput (G : GateLibrary)
    (π : (g : Fin G.size) → Equiv.Perm (Bits (G.arity g))) :
    BitPolyTime (gateOutput G π) := by
  apply bitPolyTime_dispatchNatural bitPolyTime_gatePayload bitPolyTime_arrayField
  intro entry he
  obtain ⟨g, rfl⟩ := List.mem_ofFn.mp he
  exact bitPolyTime_writePorts _ _

theorem writePorts_on_encoded {G : GateLibrary} {n : ℕ} (a : GateApplication G n)
    (π : Equiv.Perm (Bits (G.arity a.gate))) (ports : List (Fin (G.arity a.gate)))
    (clock : Binary) (v : Bits n) :
    writePorts π ports (request clock (arrayCode v) (rawApplicationCodec.put (applicationData a))) =
      arrayCode (putPorts a.placement (π (restrict a.placement v)) ports v) := by
  induction ports with
  | nil => exact arrayField_request _ _ _
  | cons i rest ih =>
    rw [writePorts, ih, portPayload_encoded, updatedSymbol_on_encoded, writeStream_arrayCode]
    rfl

theorem gateOutput_on_encoded (G : GateLibrary)
    (π : (g : Fin G.size) → Equiv.Perm (Bits (G.arity g)))
    {n : ℕ} (a : GateApplication G n) (clock : Binary) (v : Bits n) :
    gateOutput G π (request clock (arrayCode v) (rawApplicationCodec.put (applicationData a))) =
      arrayCode (step π a v) := by
  have hs : gateOutput G π
      (request clock (arrayCode v) (rawApplicationCodec.put (applicationData a))) =
      writePorts (π a.gate) (List.finRange _)
        (request clock (arrayCode v) (rawApplicationCodec.put (applicationData a))) := by
    apply BinaryAlgebraicTableLookup.dispatchNatural_eq_of_mem
      gatePayload arrayField (branches G π) _ a.gate.val
      (writePorts (π a.gate) (List.finRange _)) _ _
      (gatePayload_encoded a clock (arrayCode v))
    · simp only [branches, List.map_ofFn, Function.comp_def]
      exact List.nodup_ofFn_ofInjective Fin.val_injective
    · exact List.mem_ofFn.mpr ⟨a.gate, rfl⟩
  rw [hs, writePorts_on_encoded]
  rfl

end
end AdditiveDichotomyRebuild.BinaryFiniteLocalPermutationCircuit
