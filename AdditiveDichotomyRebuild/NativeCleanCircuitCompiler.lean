import AdditiveDichotomyRebuild.NativeCleanCircuitCompilerBlocks
import AdditiveDichotomyRebuild.BinaryNativeCircuitSubstitution

/-! Compile a physical chronological stream of gate sites to the original
native instance format. Each local program sees the same accuracy word.
Its output is placed in its actual ordered ports, and fresh composition
retains all the auxiliary endpoints of every occurrence. -/
namespace AdditiveDichotomyRebuild.NativeCleanCircuitCompiler

open GateSemantics ComputationalBitModel Computability
open NativeFreshAncillaComposition NativeCleanBlockPlacement NativeEncodedCleanComposition
open PositiveNativeWordCodec (applicationPayload rawApplication)
open BinaryNativeCircuitTransport (encodePlacement)
open BinaryNativeCircuitSubstitution (selectedCompiler bitPolyTime_selectedCompiler selectedCompiler_encoded
  gateKey branches)
open BinaryNativeApplicationParser (rawApplicationCodec)
open BinaryBlockDecoderMachine BinarySecondBlockDecoder
open BinaryFramedListFold (stream)
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)
open BinaryBranchingRecursion (bitPolyTime_pack)
open BinaryConditionalMachine (dispatchNatural)
open BinaryProductEndpoint
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

abbrev GateSite (S : GateLibrary) (k n : ℕ) := Fin S.size × Placement k n

def encodeSite {S : GateLibrary} {k n : ℕ} (s : GateSite S k n) : Binary :=
  pack (encodeNat s.1.val) (encodePlacement s.2)

def request (accuracy input output siteStream : Binary) : Binary :=
  pack accuracy (pack input (pack output siteStream))

def dataInput (bits : Binary) : Binary := firstPayload (secondPayload bits)
def dataOutput (bits : Binary) : Binary := firstPayload (secondPayload (secondPayload bits))
def siteStream (bits : Binary) : Binary := secondPayload (secondPayload (secondPayload bits))

theorem bitPolyTime_dataInput : BitPolyTime dataInput := bitPolyTime_firstPayload.comp bitPolyTime_secondPayload
theorem bitPolyTime_dataOutput : BitPolyTime dataOutput :=
  bitPolyTime_firstPayload.comp (bitPolyTime_secondPayload.comp bitPolyTime_secondPayload)
theorem bitPolyTime_siteStream : BitPolyTime siteStream :=
  bitPolyTime_secondPayload.comp (bitPolyTime_secondPayload.comp bitPolyTime_secondPayload)

private theorem dispatch_congr_inputs (key fallback : Binary → Binary)
    (es : List (ℕ × (Binary → Binary))) (x y : Binary) (hk : key x = key y)
    (hf : fallback x = fallback y) (he : ∀ e ∈ es, e.2 x = e.2 y) :
    dispatchNatural key fallback es x = dispatchNatural key fallback es y := by
  induction es with
  | nil => exact hf
  | cons e es ih =>
    simp only [dispatchNatural,hk]
    split_ifs
    · exact he e (by simp)
    · exact ih (fun a ha => he a (List.mem_cons_of_mem _ ha))

theorem selectedCompiler_site {S : GateLibrary} {k n : ℕ}
    (compiler : Fin S.size → Binary → Binary) (accuracy : Binary) (s : GateSite S k n) :
    selectedCompiler S compiler (pack accuracy (encodeSite s)) = compiler s.1 accuracy := by
  let a : GateApplication S (S.arity s.1) := ⟨s.1,Function.Embedding.refl _⟩
  have ha : applicationPayload a =
      block (encodeNat a.gate.val) ++ encodePlacement a.placement := rfl
  calc
    _ = selectedCompiler S compiler (pack accuracy (applicationPayload a)) := by
      unfold selectedCompiler
      apply dispatch_congr_inputs
      · simp only [gateKey,secondPayload_pack,encodeSite,firstPayload_pack,ha,firstPayload_block_append]
        rfl
      · rfl
      · intro e he
        obtain ⟨j,rfl⟩ := List.mem_ofFn.mp he
        simp only [Function.comp_apply,firstPayload_pack]
    _ = _ := selectedCompiler_encoded compiler accuracy a

/-- Per-site request `pack (pack accuracy dataWidthClock) site`. -/
def siteCompilerRequest (bits : Binary) : Binary :=
  pack (firstPayload (firstPayload bits)) (secondPayload bits)

theorem bitPolyTime_siteCompilerRequest : BitPolyTime siteCompilerRequest :=
  bitPolyTime_pack (bitPolyTime_firstPayload.comp bitPolyTime_firstPayload) bitPolyTime_secondPayload

def sitePlacementRequest (S : GateLibrary) (compiler : Fin S.size → Binary → Binary) (bits : Binary) :
    Binary :=
  placementRequest (secondPayload (firstPayload bits)) (secondPayload (secondPayload bits))
    (selectedCompiler S compiler (siteCompilerRequest bits))

theorem bitPolyTime_sitePlacementRequest (S : GateLibrary) (compiler : Fin S.size → Binary → Binary)
    (hc : ∀ g, BitPolyTime (compiler g)) : BitPolyTime (sitePlacementRequest S compiler) := by
  unfold sitePlacementRequest placementRequest
  exact bitPolyTime_pack (bitPolyTime_secondPayload.comp bitPolyTime_firstPayload)
    (bitPolyTime_pack (bitPolyTime_secondPayload.comp bitPolyTime_secondPayload)
      ((bitPolyTime_selectedCompiler S compiler hc).comp bitPolyTime_siteCompilerRequest))

def siteBlockOutput (S : GateLibrary) (k : ℕ) (compiler : Fin S.size → Binary → Binary) :
    Binary → Binary :=
  placeBlockOutput k ∘ sitePlacementRequest S compiler

theorem bitPolyTime_siteBlockOutput (S : GateLibrary) (k : ℕ) (compiler : Fin S.size → Binary → Binary)
    (hc : ∀ g, BitPolyTime (compiler g)) : BitPolyTime (siteBlockOutput S k compiler) :=
  (bitPolyTime_placeBlockOutput k).comp (bitPolyTime_sitePlacementRequest S compiler hc)

theorem siteBlockOutput_encoded {G S : GateLibrary} {k n : ℕ}
    (compiler : Fin S.size → Binary → Binary) (accuracy clock : Binary) (hw : clock.length = n)
    (u : Fin S.size → NativeBlock G k) (hc : ∀ g, compiler g accuracy = encodeBlock (u g))
    (s : GateSite S k n) :
    siteBlockOutput S k compiler (pack (pack accuracy clock) (encodeSite s)) =
      encodeBlock (placeBlock s.2 (u s.1)) := by
  simp only [siteBlockOutput,Function.comp_apply,sitePlacementRequest,siteCompilerRequest,
    firstPayload_pack,secondPayload_pack,selectedCompiler_site,hc]
  have hp : secondPayload (encodeSite s) = encodePlacement s.2 := secondPayload_pack _ _
  rw [hp,placeBlockOutput_encoded clock hw]

def scheduledBlocks {G S : GateLibrary} {k n : ℕ} (u : Fin S.size → NativeBlock G k)
    (sites : List (GateSite S k n)) : List (NativeBlock G n) :=
  sites.map (fun s => placeBlock s.2 (u s.1))

def assembled {G S : GateLibrary} {k n : ℕ} (u : Fin S.size → NativeBlock G k)
    (sites : List (GateSite S k n)) : NativeBlock G n :=
  foldBlocks (scheduledBlocks u sites)

def blockStreamOutput (S : GateLibrary) (k : ℕ) (compiler : Fin S.size → Binary → Binary)
    (bits : Binary) : Binary :=
  ContextMap.output (siteBlockOutput S k compiler)
    (pack (pack (firstPayload bits) (dataInput bits)) (siteStream bits))

theorem bitPolyTime_blockStreamOutput (S : GateLibrary) (k : ℕ) (compiler : Fin S.size → Binary → Binary)
    (hc : ∀ g, BitPolyTime (compiler g)) : BitPolyTime (blockStreamOutput S k compiler) := by
  have hr := bitPolyTime_pack (bitPolyTime_pack bitPolyTime_firstPayload bitPolyTime_dataInput)
    bitPolyTime_siteStream
  unfold blockStreamOutput
  simpa only [Function.comp_def] using
    (ContextMap.bitPolyTime_output (bitPolyTime_siteBlockOutput S k compiler hc)).comp hr

theorem blockStreamOutput_encoded {G S : GateLibrary} {k n : ℕ}
    (compiler : Fin S.size → Binary → Binary) (accuracy : Binary) (x y : Bits n)
    (u : Fin S.size → NativeBlock G k) (hc : ∀ g, compiler g accuracy = encodeBlock (u g))
    (sites : List (GateSite S k n)) :
    blockStreamOutput S k compiler (request accuracy (encodeBits x) (encodeBits y)
      (stream (sites.map encodeSite))) = stream ((scheduledBlocks u sites).map encodeBlock) := by
  simp only [blockStreamOutput,request,dataInput,siteStream,firstPayload_pack,secondPayload_pack,
    ContextMap.output_pack,List.map_map,Function.comp_def,
    siteBlockOutput_encoded compiler accuracy (encodeBits x) (encodeBits_length x) u hc,scheduledBlocks]

def assembledBlockOutput (S G : GateLibrary) (k : ℕ) (compiler : Fin S.size → Binary → Binary)
    (bits : Binary) : Binary :=
  composeOutput G (pack (dataInput bits) (blockStreamOutput S k compiler bits))

theorem bitPolyTime_assembledBlockOutput (S G : GateLibrary) (k : ℕ)
    (compiler : Fin S.size → Binary → Binary) (hc : ∀ g, BitPolyTime (compiler g)) :
    BitPolyTime (assembledBlockOutput S G k compiler) := by
  have hr := bitPolyTime_pack bitPolyTime_dataInput (bitPolyTime_blockStreamOutput S k compiler hc)
  unfold assembledBlockOutput
  simpa only [Function.comp_def] using (bitPolyTime_composeOutput G).comp hr

theorem assembledBlockOutput_encoded {G S : GateLibrary} {k n : ℕ}
    (compiler : Fin S.size → Binary → Binary) (accuracy : Binary) (x y : Bits n)
    (u : Fin S.size → NativeBlock G k) (hc : ∀ g, compiler g accuracy = encodeBlock (u g))
    (sites : List (GateSite S k n)) :
    assembledBlockOutput S G k compiler (request accuracy (encodeBits x) (encodeBits y)
      (stream (sites.map encodeSite))) = encodeBlock (assembled u sites) := by
  rw [assembledBlockOutput,blockStreamOutput_encoded compiler accuracy x y u hc]
  simp only [request,dataInput,firstPayload_pack,secondPayload_pack]
  exact composeOutput_encoded (encodeBits x) (encodeBits_length x) _

def output (S G : GateLibrary) (k : ℕ) (compiler : Fin S.size → Binary → Binary) (bits : Binary) : Binary :=
  NativeEncodedCleanComposition.instanceOutput (completeRequest (dataInput bits) (dataOutput bits)
    (assembledBlockOutput S G k compiler bits))

theorem bitPolyTime_output (S G : GateLibrary) (k : ℕ)
    (compiler : Fin S.size → Binary → Binary) (hc : ∀ g, BitPolyTime (compiler g)) :
    BitPolyTime (output S G k compiler) := by
  have hr := bitPolyTime_pack bitPolyTime_dataInput
    (bitPolyTime_pack bitPolyTime_dataOutput (bitPolyTime_assembledBlockOutput S G k compiler hc))
  unfold output completeRequest
  simpa only [Function.comp_def] using NativeEncodedCleanComposition.bitPolyTime_instanceOutput.comp hr

theorem output_encoded {G S : GateLibrary} {k n : ℕ}
    (compiler : Fin S.size → Binary → Binary) (accuracy : Binary) (x y : Bits n)
    (u : Fin S.size → NativeBlock G k) (hc : ∀ g, compiler g accuracy = encodeBlock (u g))
    (sites : List (GateSite S k n)) :
    output S G k compiler (request accuracy (encodeBits x) (encodeBits y)
      (stream (sites.map encodeSite))) = encodeInstance (nativeBlockInstance (assembled u sites) x y) := by
  rw [output,assembledBlockOutput_encoded compiler accuracy x y u hc]
  simp only [request,dataInput,dataOutput,firstPayload_pack,secondPayload_pack]
  exact NativeEncodedCleanComposition.instanceOutput_encoded _ x y

theorem output_decodes {G S : GateLibrary} {k n : ℕ}
    (compiler : Fin S.size → Binary → Binary) (accuracy : Binary) (x y : Bits n)
    (u : Fin S.size → NativeBlock G k) (hc : ∀ g, compiler g accuracy = encodeBlock (u g))
    (sites : List (GateSite S k n)) :
    decodeInstance (nativeSignature G)
      (output S G k compiler (request accuracy (encodeBits x) (encodeBits y)
        (stream (sites.map encodeSite)))) = some (nativeBlockInstance (assembled u sites) x y) := by
  rw [output_encoded compiler accuracy x y u hc,decode_encode_instance]

end
end AdditiveDichotomyRebuild.NativeCleanCircuitCompiler
