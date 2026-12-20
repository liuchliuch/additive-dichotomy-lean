import AdditiveDichotomyRebuild.BinaryFiniteLocalPermutationCircuit
import AdditiveDichotomyRebuild.BinaryProductStateInitializationLoop

/-! Raw Boolean-string input and output adapters for the actual native
permutation circuit. These adapters scan physical symbols and framed items;
they do not enumerate global configurations or decode the binary width. -/
namespace AdditiveDichotomyRebuild.BinaryFiniteLocalPermutationCircuit

open GateSemantics ComputationalBitModel Computability
open BinaryBlockDecoderMachine BinarySecondBlockDecoder BinaryFramedListFold
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)
open BinaryNaturalDivision (bitPolyTime_const)
open MonomialCircuitEstimator (LibraryMonomialIn)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

def ofBooleanConfiguration {n : ℕ} (v : Fin n → Bool) : Bits n :=
  fun i => if v i then 1 else 0

theorem symbol_ofBoolean (b : Bool) : symbol (if b then (1 : Bit) else 0) = b := by
  cases b <;> rfl

theorem tupleCode_ofBooleanConfiguration {n : ℕ} (v : Fin n → Bool) :
    tupleCode (ofBooleanConfiguration v) = List.ofFn v := by
  apply congrArg List.ofFn
  funext i
  exact symbol_ofBoolean (v i)

theorem tupleCode_input {S : Signature} (i : Instance S) :
    tupleCode i.input = i.val.2.1 := by
  apply List.ext_getElem
  · simpa only [tupleCode, List.length_ofFn, Instance.width] using i.property.1.symm
  · intro j hj hj'
    simp only [tupleCode, List.getElem_ofFn, Instance.input]
    exact symbol_ofBoolean _

def frameConfiguration (bits : Binary) : Binary :=
  BinaryFramedArray.accumulator (unaryIteration BinaryProductStateInitialization.mapStep
    (pack (BinaryFramedArray.state [false] [true] [] bits)
      (BinaryUnaryLengthMachine.lengthClock bits)))

theorem bitPolyTime_frameConfiguration : BitPolyTime frameConfiguration := by
  have hs := BinaryFramedArray.bitPolyTime_state
    (bitPolyTime_const [false]) (bitPolyTime_const [true]) (bitPolyTime_const []) bitPolyTime_id
  have hi := hs.pair BinaryUnaryLengthMachine.bitPolyTime_lengthClock
  unfold frameConfiguration
  simpa only [Function.comp_def, pack, binaryCodec, id_eq] using
    BinaryFramedArray.bitPolyTime_accumulator.comp
      (BinaryProductStateInitialization.bitPolyTime_mapLoop.comp hi)

theorem frameConfiguration_formula (bits : Binary) :
    frameConfiguration bits = stream (bits.map (fun b => [b])) := by
  simp only [frameConfiguration, unaryIteration, firstPayload_pack, secondPayload_pack,
    BinaryUnaryLengthMachine.lengthClock_length,
    BinaryProductStateInitialization.mapLoop_done _ _ _ _ _ le_rfl,
    BinaryFramedArray.accumulator_state, List.nil_append,
    BinaryProductStateInitialization.mapped, stream, List.flatMap_map]
  congr 1
  funext b
  cases b <;> rfl

theorem frameConfiguration_tupleCode {n : ℕ} (v : Bits n) :
    frameConfiguration (tupleCode v) = arrayCode v := by
  simp only [frameConfiguration_formula, tupleCode, arrayCode, List.map_ofFn, Function.comp_def]

def flattenUpdate (bits : Binary) : Binary := firstPayload bits ++ secondPayload bits

theorem bitPolyTime_flattenUpdate : BitPolyTime flattenUpdate :=
  bitPolyTime_firstPayload.append bitPolyTime_secondPayload

theorem flattenUpdate_growth : LinearAccumulatorGrowth flattenUpdate 1 := by
  intro acc item
  simp [flattenUpdate]

def flattenConfiguration (bits : Binary) : Binary := foldStream flattenUpdate (pack [] bits)

theorem bitPolyTime_flattenConfiguration : BitPolyTime flattenConfiguration := by
  unfold flattenConfiguration
  simpa only [Function.comp_def, pack, binaryCodec, id_eq] using
    (bitPolyTime_foldStream_linear bitPolyTime_flattenUpdate flattenUpdate_growth (by decide)).comp
      ((bitPolyTime_const []).pair bitPolyTime_id)

theorem foldl_flattenUpdate (items : List Binary) (acc : Binary) :
    items.foldl (fun a item => flattenUpdate (pack a item)) acc =
      acc ++ items.flatten := by
  induction items generalizing acc with
  | nil => simp
  | cons item rest ih =>
    rw [List.foldl_cons, ih]
    simp [flattenUpdate, List.append_assoc]

theorem flattenConfiguration_stream (items : List Binary) :
    flattenConfiguration (stream items) = items.flatten := by
  simp [flattenConfiguration, foldStream_pack, foldl_flattenUpdate]

theorem flattenConfiguration_frameConfiguration (bits : Binary) :
    flattenConfiguration (frameConfiguration bits) = bits := by
  rw [frameConfiguration_formula, flattenConfiguration_stream]
  induction bits with
  | nil => rfl
  | cons b rest ih => simpa using congrArg (List.cons b) ih

theorem flattenConfiguration_arrayCode {n : ℕ} (v : Bits n) :
    flattenConfiguration (arrayCode v) = tupleCode v := by
  rw [← frameConfiguration_tupleCode, flattenConfiguration_frameConfiguration]

/-- The raw request is the original native circuit description paired with
a plain configuration bitstring, as produced by a coordinate sampler. -/
def bitOutput (G : GateLibrary)
    (π : (g : Fin G.size) → Equiv.Perm (Bits (G.arity g)))
    (backwards : Bool) (bits : Binary) : Binary :=
  flattenConfiguration (output G π backwards
    (circuitRequest (firstPayload bits) (frameConfiguration (secondPayload bits))))

theorem bitPolyTime_bitOutput (G : GateLibrary)
    (π : (g : Fin G.size) → Equiv.Perm (Bits (G.arity g))) (backwards : Bool) :
    BitPolyTime (bitOutput G π backwards) := by
  have hi := bitPolyTime_firstPayload.pair
    (bitPolyTime_frameConfiguration.comp bitPolyTime_secondPayload)
  unfold bitOutput circuitRequest
  simpa only [Function.comp_def, pack, binaryCodec] using
    bitPolyTime_flattenConfiguration.comp ((bitPolyTime_output G π backwards).comp hi)

theorem bitOutput_forward_encoded (G : GateLibrary)
    (π : (g : Fin G.size) → Equiv.Perm (Bits (G.arity g)))
    (i : Instance (nativeSignature G)) (v : Bits i.width) :
    bitOutput G π false (circuitRequest (encodeInstance i) (tupleCode v)) =
      tupleCode (propagate π i.circuit v) := by
  simp only [bitOutput, circuitRequest, firstPayload_pack, secondPayload_pack,
    frameConfiguration_tupleCode]
  change flattenConfiguration
    (output G π false (circuitRequest (encodeInstance i) (arrayCode v))) = _
  rw [output_forward_encoded, flattenConfiguration_arrayCode]

theorem bitOutput_reverse_encoded (G : GateLibrary)
    (π : (g : Fin G.size) → Equiv.Perm (Bits (G.arity g)))
    (i : Instance (nativeSignature G)) (v : Bits i.width) :
    bitOutput G π true (circuitRequest (encodeInstance i) (tupleCode v)) =
      tupleCode (propagate (fun g => (π g).symm) i.circuit.reverse v) := by
  simp only [bitOutput, circuitRequest, firstPayload_pack, secondPayload_pack,
    frameConfiguration_tupleCode]
  change flattenConfiguration
    (output G π true (circuitRequest (encodeInstance i) (arrayCode v))) = _
  rw [output_reverse_encoded, flattenConfiguration_arrayCode]

theorem bitOutput_native_forward (G : GateLibrary) (V : UnaryFrame)
    (h : LibraryMonomialIn G V) (i : Instance (nativeSignature G)) (v : Bits i.width) :
    bitOutput G (nativePerms G V h) false (circuitRequest (encodeInstance i) (tupleCode v)) =
      tupleCode ((MonomialCircuitEstimator.circuitTable V h i.circuit).perm v) := by
  rw [bitOutput_forward_encoded, propagate_nativePerms]

theorem bitOutput_native_reverse (G : GateLibrary) (V : UnaryFrame)
    (h : LibraryMonomialIn G V) (i : Instance (nativeSignature G)) (v : Bits i.width) :
    bitOutput G (nativePerms G V h) true (circuitRequest (encodeInstance i) (tupleCode v)) =
      tupleCode ((MonomialCircuitEstimator.circuitTable V h i.circuit).perm.symm v) := by
  rw [bitOutput_reverse_encoded, propagate_reverse_nativePerms]

theorem bitOutput_native_roundtrip (G : GateLibrary) (V : UnaryFrame)
    (h : LibraryMonomialIn G V) (i : Instance (nativeSignature G)) (v : Bits i.width) :
    bitOutput G (nativePerms G V h) true
      (circuitRequest (encodeInstance i)
        (bitOutput G (nativePerms G V h) false
          (circuitRequest (encodeInstance i) (tupleCode v)))) = tupleCode v := by
  rw [bitOutput_native_forward, bitOutput_native_reverse, Equiv.symm_apply_apply]

/-- Source monomiality produces actual fixed forward and reverse programs
with their exact native-circuit actions. Only finite library data is chosen
when compiling those programs; runtime arguments contain ordinary bits. -/
theorem satisfiesMonomialCondition_gives_bitMachines (G : GateLibrary)
    (hG : SatisfiesMonomialCondition G) :
    ∃ (V : UnaryFrame) (h : LibraryMonomialIn G V) (forward backward : Binary → Binary),
      BitPolyTime forward ∧ BitPolyTime backward ∧
      (∀ (i : Instance (nativeSignature G)) (v : Bits i.width),
        forward (circuitRequest (encodeInstance i) (tupleCode v)) =
          tupleCode ((MonomialCircuitEstimator.circuitTable V h i.circuit).perm v)) ∧
      (∀ (i : Instance (nativeSignature G)) (v : Bits i.width),
        backward (circuitRequest (encodeInstance i) (tupleCode v)) =
          tupleCode ((MonomialCircuitEstimator.circuitTable V h i.circuit).perm.symm v)) := by
  obtain ⟨V, h⟩ := hG
  exact ⟨V, h, bitOutput G (nativePerms G V h) false, bitOutput G (nativePerms G V h) true,
    bitPolyTime_bitOutput G _ false, bitPolyTime_bitOutput G _ true,
    bitOutput_native_forward G V h, bitOutput_native_reverse G V h⟩

end
end AdditiveDichotomyRebuild.BinaryFiniteLocalPermutationCircuit
