import AdditiveDichotomyRebuild.NativeEncodedCleanCompositionRange
import AdditiveDichotomyRebuild.NativeCleanCompression
import AdditiveDichotomyRebuild.NativeCircuitCleanBlock

/-! Exact bit serialization for a clean original native block. Auxiliary
width is the physical length of its complete auxiliary endpoint. Fresh
composition leaves the first circuit's labels fixed and skips exactly its
fresh auxiliary register when relabeling the second circuit. -/
namespace AdditiveDichotomyRebuild.NativeEncodedCleanComposition
open GateSemantics ComputationalBitModel Computability NativeFreshAncillaComposition
open PositiveNativeWordCodec BinaryNativeCircuitTransport
open BinaryBlockDecoderMachine BinarySecondBlockDecoder
open BinaryFramedListFold (stream)
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)
open BinaryNaturalDivision (bitPolyTime_const)
open BinaryBranchingRecursion (bitPolyTime_pack)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

def encodeBits {n : ℕ} (x : Bits n) : Binary := List.ofFn (fun i => decide (x i = 1))

@[simp] theorem encodeBits_length {n : ℕ} (x : Bits n) : (encodeBits x).length = n := by
  simp [encodeBits]

@[simp] theorem encodeBits_append {n m : ℕ} (x : Bits n) (y : Bits m) :
    encodeBits (Fin.append x y) = encodeBits x ++ encodeBits y := by
  simp [encodeBits,List.ofFn_add]

@[simp] theorem endpoint_encodeBits {n : ℕ} (x : Bits n) :
    PositiveNativeWordInstance.endpoint (encodeBits x) (encodeBits_length x) = x := by
  funext i
  simp only [PositiveNativeWordInstance.endpoint,encodeBits,List.getElem_ofFn,Fin.eta,decide_eq_true_eq]
  have hx : x i = 0 ∨ x i = 1 := by
    have hb := (x i).isLt
    by_cases h0 : (x i).val = 0
    · exact Or.inl (Fin.ext h0)
    · exact Or.inr (Fin.ext (by change (x i).val = 1; omega))
  rcases hx with h | h <;> simp [h]

def blockWord (auxInput auxOutput circuit : Binary) : Binary := pack auxInput (pack auxOutput circuit)
def auxIn (bits : Binary) : Binary := firstPayload bits
def auxOut (bits : Binary) : Binary := firstPayload (secondPayload bits)
def gates (bits : Binary) : Binary := secondPayload (secondPayload bits)

@[simp] theorem auxIn_blockWord (x y c : Binary) : auxIn (blockWord x y c) = x := by
  simp [auxIn,blockWord]
@[simp] theorem auxOut_blockWord (x y c : Binary) : auxOut (blockWord x y c) = y := by
  simp [auxOut,blockWord]
@[simp] theorem gates_blockWord (x y c : Binary) : gates (blockWord x y c) = c := by
  simp [gates,blockWord]

theorem bitPolyTime_auxIn : BitPolyTime auxIn := bitPolyTime_firstPayload
theorem bitPolyTime_auxOut : BitPolyTime auxOut := bitPolyTime_firstPayload.comp bitPolyTime_secondPayload
theorem bitPolyTime_gates : BitPolyTime gates := bitPolyTime_secondPayload.comp bitPolyTime_secondPayload

theorem bitPolyTime_blockWord {f g h : Binary → Binary}
    (hf : BitPolyTime f) (hg : BitPolyTime g) (hh : BitPolyTime h) :
    BitPolyTime (fun bits => blockWord (f bits) (g bits) (h bits)) :=
  bitPolyTime_pack hf (bitPolyTime_pack hg hh)

def encodeBlock {G : GateLibrary} {n : ℕ} (u : NativeBlock G n) : Binary :=
  blockWord (encodeBits u.input) (encodeBits u.output) (encodeCircuit u.circuit)

@[simp] theorem auxIn_encodeBlock {G : GateLibrary} {n : ℕ} (u : NativeBlock G n) :
    auxIn (encodeBlock u) = encodeBits u.input := auxIn_blockWord _ _ _
@[simp] theorem auxOut_encodeBlock {G : GateLibrary} {n : ℕ} (u : NativeBlock G n) :
    auxOut (encodeBlock u) = encodeBits u.output := auxOut_blockWord _ _ _
@[simp] theorem gates_encodeBlock {G : GateLibrary} {n : ℕ} (u : NativeBlock G n) :
    gates (encodeBlock u) = encodeCircuit u.circuit := gates_blockWord _ _ _

def zeroAuxOutput (bits : Binary) : Binary := blockWord [] [] bits

theorem bitPolyTime_zeroAuxOutput : BitPolyTime zeroAuxOutput :=
  bitPolyTime_blockWord (bitPolyTime_const []) (bitPolyTime_const []) bitPolyTime_id

@[simp] theorem zeroAuxOutput_encoded {G : GateLibrary} {n : ℕ} (c : Circuit G n) :
    zeroAuxOutput (encodeCircuit c) = encodeBlock (NativeCircuitCleanBlock.ofCircuit c) := rfl

theorem encode_transportCircuit_preserves_labels {G : GateLibrary} {n m : ℕ}
    (p : Placement n m) (hp : ∀ i, (p i).val = i.val) (c : Circuit G n) :
    encodeCircuit (transportCircuit p c) = encodeCircuit c := by
  simp only [encodeCircuit_eq,transportCircuit,List.length_map,List.map_map,Function.comp_def]
  congr 2
  apply List.map_congr_left
  intro a _
  simp only [applicationPayload,rawApplication,transportApplication,Function.Embedding.trans_apply,hp]

def groupedRight (n p q : ℕ) : Placement (n+q) (n+(p+q)) :=
  (lastWires n p q).trans (finCongr (Nat.add_assoc n p q)).toEmbedding

theorem flatMap_natLabels {k : ℕ} (f : Fin k → ℕ) :
    (List.ofFn f).flatMap (fun j => block (encodeNat j)) =
      (List.ofFn (fun i => encodeNat (f i))).flatMap block := by
  simp only [List.ofFn_comp' f encodeNat, List.flatMap_map]

theorem encodePlacement_groupedRight (n p q : ℕ) :
    encodePlacement (groupedRight n p q) =
      block (encodeNat (n+q)) ++ (wireLabels 0 n ++ wireLabels (n+p) q) := by
  simp [encodePlacement,Codec.list,natCodec,wireLabels,stream,List.ofFn_add,List.flatMap_append,
    groupedRight,Function.Embedding.trans_apply,lastWires_apply,flatMap_natLabels]

def dataClock (n : ℕ) : Binary := List.replicate n false

def secondPlacement (n : ℕ) (bits : Binary) : Binary :=
  let p := auxIn (firstPayload bits)
  let q := auxIn (secondPayload bits)
  block (RationalToDyadic.lengthPayload (dataClock n ++ q)) ++
    (wireRangeOutput (pack [] (dataClock n)) ++ wireRangeOutput (pack (dataClock n ++ p) q))

theorem bitPolyTime_secondPlacement (n : ℕ) : BitPolyTime (secondPlacement n) := by
  have hp := bitPolyTime_auxIn.comp bitPolyTime_firstPayload
  have hq := bitPolyTime_auxIn.comp bitPolyTime_secondPayload
  have hn := bitPolyTime_const (dataClock n)
  have hh := BinaryCodecMachine.bitPolyTime_block.comp
    (RationalToDyadic.bitPolyTime_lengthPayload.comp (hn.append hq))
  have hr := bitPolyTime_wireRangeOutput.comp (bitPolyTime_pack (hn.append hp) hq)
  unfold secondPlacement
  simpa only [Function.comp_def] using hh.append
    ((bitPolyTime_const (wireRangeOutput (pack [] (dataClock n)))).append hr)

theorem secondPlacement_encoded {G : GateLibrary} {n : ℕ} (u v : NativeBlock G n) :
    secondPlacement n (pack (encodeBlock u) (encodeBlock v)) =
      encodePlacement (groupedRight n u.auxiliary v.auxiliary) := by
  rw [encodePlacement_groupedRight]
  simp only [secondPlacement, firstPayload_pack, secondPayload_pack, auxIn_encodeBlock,
    wireRangeOutput_pack, RationalToDyadic.lengthPayload_formula, List.length_append,
    encodeBits_length, List.length_nil, dataClock, List.length_replicate]

def freshGates (n : ℕ) (bits : Binary) : Binary :=
  concatWordOutput (pack (gates (firstPayload bits))
    (circuitTransportOutput (pack (secondPlacement n bits) (gates (secondPayload bits)))))

theorem bitPolyTime_freshGates (n : ℕ) : BitPolyTime (freshGates n) :=
  bitPolyTime_concatWordOutput.comp
    (bitPolyTime_pack (bitPolyTime_gates.comp bitPolyTime_firstPayload)
      (bitPolyTime_circuitTransportOutput.comp (bitPolyTime_pack (bitPolyTime_secondPlacement n)
        (bitPolyTime_gates.comp bitPolyTime_secondPayload))))

theorem freshGates_encoded {G : GateLibrary} {n : ℕ} (u v : NativeBlock G n) :
    freshGates n (pack (encodeBlock u) (encodeBlock v)) = encodeCircuit (u.thenFresh v).circuit := by
  let e := (firstWires n u.auxiliary v.auxiliary).trans
    (finCongr (Nat.add_assoc n u.auxiliary v.auxiliary)).toEmbedding
  have hleft : encodeCircuit (transportCircuit e u.circuit) = encodeCircuit u.circuit :=
    encode_transportCircuit_preserves_labels e (fun _ => rfl) _
  have hcir : (u.thenFresh v).circuit =
      transportCircuit e u.circuit ++ transportCircuit (groupedRight n u.auxiliary v.auxiliary) v.circuit := by
    simp only [NativeBlock.thenFresh,appendFreshGrouped,appendFreshCircuit,transportCircuit,
      List.map_append,List.map_map,Function.comp_def]
    rfl
  simp only [freshGates,firstPayload_pack,secondPayload_pack,gates_encodeBlock,secondPlacement_encoded,
    circuitTransportOutput_encoded,hcir]
  rw [← concatWordOutput_circuit_encoded,hleft]

def thenFreshOutput (n : ℕ) (bits : Binary) : Binary :=
  blockWord (auxIn (firstPayload bits) ++ auxIn (secondPayload bits))
    (auxOut (firstPayload bits) ++ auxOut (secondPayload bits)) (freshGates n bits)

theorem bitPolyTime_thenFreshOutput (n : ℕ) : BitPolyTime (thenFreshOutput n) :=
  bitPolyTime_blockWord
    ((bitPolyTime_auxIn.comp bitPolyTime_firstPayload).append (bitPolyTime_auxIn.comp bitPolyTime_secondPayload))
    ((bitPolyTime_auxOut.comp bitPolyTime_firstPayload).append (bitPolyTime_auxOut.comp bitPolyTime_secondPayload))
    (bitPolyTime_freshGates n)

@[simp] theorem thenFreshOutput_encoded {G : GateLibrary} {n : ℕ} (u v : NativeBlock G n) :
    thenFreshOutput n (pack (encodeBlock u) (encodeBlock v)) = encodeBlock (u.thenFresh v) := by
  simp only [thenFreshOutput, firstPayload_pack, secondPayload_pack, auxIn_encodeBlock,
    auxOut_encodeBlock,freshGates_encoded]
  unfold encodeBlock
  simp only [NativeBlock.thenFresh,encodeBits_append]

/-- Add the same complete computational endpoint to both sides. The wire
labels of the physical circuit are unchanged under width reassociation. -/
def compressOutput (bits : Binary) : Binary :=
  blockWord (firstPayload bits ++ auxIn (secondPayload bits))
    (firstPayload bits ++ auxOut (secondPayload bits)) (gates (secondPayload bits))

theorem bitPolyTime_compressOutput : BitPolyTime compressOutput :=
  bitPolyTime_blockWord
    (bitPolyTime_firstPayload.append (bitPolyTime_auxIn.comp bitPolyTime_secondPayload))
    (bitPolyTime_firstPayload.append (bitPolyTime_auxOut.comp bitPolyTime_secondPayload))
    (bitPolyTime_gates.comp bitPolyTime_secondPayload)

@[simp] theorem compressOutput_encoded {G : GateLibrary} {n q : ℕ} (a : Bits q)
    (u : NativeBlock G (n+q)) :
    compressOutput (pack (encodeBits a) (encodeBlock u)) = encodeBlock (u.compress a) := by
  have h := encode_transportCircuit_preserves_labels
    (finCongr (Nat.add_assoc n q u.auxiliary)).toEmbedding (fun _ => rfl) u.circuit
  simp only [compressOutput,firstPayload_pack,secondPayload_pack,auxIn_encodeBlock,auxOut_encodeBlock,
    gates_encodeBlock]
  simp only [encodeBlock,NativeBlock.compress,encodeBits_append,h]

def completeRequest (dataInput dataOutput block : Binary) : Binary :=
  pack dataInput (pack dataOutput block)

def completeInput (bits : Binary) : Binary :=
  firstPayload bits ++ auxIn (secondPayload (secondPayload bits))
def completeOutput (bits : Binary) : Binary :=
  firstPayload (secondPayload bits) ++ auxOut (secondPayload (secondPayload bits))

theorem bitPolyTime_completeInput : BitPolyTime completeInput :=
  bitPolyTime_firstPayload.append
    (bitPolyTime_auxIn.comp (bitPolyTime_secondPayload.comp bitPolyTime_secondPayload))
theorem bitPolyTime_completeOutput : BitPolyTime completeOutput :=
  (bitPolyTime_firstPayload.comp bitPolyTime_secondPayload).append
    (bitPolyTime_auxOut.comp (bitPolyTime_secondPayload.comp bitPolyTime_secondPayload))

def instanceRequest (bits : Binary) : Binary :=
  PositiveNativeWordInstance.request (RationalToDyadic.lengthPayload (completeInput bits))
    (completeInput bits) (completeOutput bits) (gates (secondPayload (secondPayload bits)))

theorem bitPolyTime_instanceRequest : BitPolyTime instanceRequest :=
  bitPolyTime_pack (RationalToDyadic.bitPolyTime_lengthPayload.comp bitPolyTime_completeInput)
    (bitPolyTime_pack bitPolyTime_completeInput
      (bitPolyTime_pack bitPolyTime_completeOutput
        (bitPolyTime_gates.comp (bitPolyTime_secondPayload.comp bitPolyTime_secondPayload))))

def instanceOutput : Binary → Binary := PositiveNativeWordInstance.instanceOutput ∘ instanceRequest

theorem bitPolyTime_instanceOutput : BitPolyTime instanceOutput :=
  PositiveNativeWordInstance.bitPolyTime_instanceOutput.comp bitPolyTime_instanceRequest

def nativeBlockInstance {G : GateLibrary} {n : ℕ} (u : NativeBlock G n) (x y : Bits n) :
    Instance (nativeSignature G) :=
  PositiveNativeWordInstance.nativeInstance (encodeBits (Fin.append x u.input))
    (encodeBits (Fin.append y u.output)) u.circuit (encodeBits_length _) (encodeBits_length _)

theorem instanceOutput_encoded {G : GateLibrary} {n : ℕ} (u : NativeBlock G n) (x y : Bits n) :
    instanceOutput (completeRequest (encodeBits x) (encodeBits y) (encodeBlock u)) =
      encodeInstance (nativeBlockInstance u x y) := by
  simp only [instanceOutput,Function.comp_apply,instanceRequest,completeInput,completeOutput,
    completeRequest,firstPayload_pack,secondPayload_pack,auxIn_encodeBlock,auxOut_encodeBlock,gates_encodeBlock,
    ← encodeBits_append, RationalToDyadic.lengthPayload_formula,encodeBits_length,nativeBlockInstance]
  exact PositiveNativeWordInstance.instanceOutput_encoded _ _ _ (encodeBits_length _) (encodeBits_length _)

theorem nativeBlockInstance_amplitude {G : GateLibrary} {n : ℕ} (u : NativeBlock G n)
    (x y : Bits n) : (nativeBlockInstance u x y).amplitude = u.block y x := by
  rw [nativeBlockInstance, PositiveNativeWordInstance.nativeInstance_amplitude]
  simp only [endpoint_encodeBits]
  rfl

theorem instanceOutput_decodes {G : GateLibrary} {n : ℕ} (u : NativeBlock G n) (x y : Bits n) :
    decodeInstance (nativeSignature G)
      (instanceOutput (completeRequest (encodeBits x) (encodeBits y) (encodeBlock u))) =
        some (nativeBlockInstance u x y) := by
  rw [instanceOutput_encoded, decode_encode_instance]

end
end AdditiveDichotomyRebuild.NativeEncodedCleanComposition
