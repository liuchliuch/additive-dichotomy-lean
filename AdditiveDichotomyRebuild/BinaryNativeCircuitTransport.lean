import AdditiveDichotomyRebuild.BinaryProductEndpointContextMap
import AdditiveDichotomyRebuild.BinaryFramedArray
import AdditiveDichotomyRebuild.NativeFreshAncillaComposition
import AdditiveDichotomyRebuild.PositiveNativeWordInstance

/-! Relabel each wire of an actual original-library circuit. The ordered
embedding is an input list of natural wire labels. Both the circuit and
the port lists are traversed by their physical streams. -/
namespace AdditiveDichotomyRebuild.BinaryNativeCircuitTransport

open GateSemantics ComputationalBitModel Computability
open NativeFreshAncillaComposition (transportApplication transportCircuit)
open PositiveNativeWordCodec (applicationPayload encodeCircuit encodeCircuit_eq rawApplication)
open BinaryNativeApplicationParser (rawApplicationCodec)
open BinaryBlockDecoderMachine BinarySecondBlockDecoder
open BinaryFramedListFold (stream)
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)
open BinaryProductEndpoint
noncomputable section
set_option backward.isDefEq.respectTransparency false

private theorem bitPolyTime_pack {f g : Binary → Binary}
    (hf : BitPolyTime f) (hg : BitPolyTime g) :
    BitPolyTime (fun bits => pack (f bits) (g bits)) := by
  simpa only [pack, binaryCodec] using hf.pair hg

/-- A context-preserving map of a counted, escaped stream. The encoded
count is copied verbatim; only physically present payloads are visited. -/
private def mapFramedList (f : Binary → Binary) (bits : Binary) : Binary :=
  block (firstPayload (secondPayload bits)) ++ ContextMap.output f
    (pack (firstPayload bits) (afterFirstBlock (secondPayload bits)))

private theorem bitPolyTime_mapFramedList {f : Binary → Binary} (hf : BitPolyTime f) :
    BitPolyTime (mapFramedList f) := by
  have hc := BinaryCodecMachine.bitPolyTime_block.comp (bitPolyTime_firstPayload.comp bitPolyTime_secondPayload)
  have hr := bitPolyTime_pack bitPolyTime_firstPayload
    (bitPolyTime_afterFirstBlock.comp bitPolyTime_secondPayload)
  unfold mapFramedList
  simpa only [Function.comp_def] using hc.append ((ContextMap.bitPolyTime_output hf).comp hr)

private theorem mapFramedList_stream (f : Binary → Binary) (ctx count : Binary)
    (items : List Binary) :
    mapFramedList f (pack ctx (block count ++ stream items)) =
      block count ++ stream (items.map (fun item => f (pack ctx item))) := by
  simp only [mapFramedList, firstPayload_pack, secondPayload_pack, firstPayload_block_append,
    afterFirstBlock_block_append, ContextMap.output_pack]

private theorem natList_put_stream (items : List ℕ) :
    natCodec.list.put items = block (encodeNat items.length) ++ stream (items.map encodeNat) := by
  simp only [Codec.list, natCodec, stream, List.flatMap_map]

private theorem natList_put_asBinary (items : List ℕ) :
    natCodec.list.put items = binaryCodec.list.put (items.map encodeNat) := by
  rw [natList_put_stream]
  simp only [Codec.list, natCodec, binaryCodec, List.length_map, stream]

/-- The literal native port-list format. Its order is the order on
the fixed-width source register. -/
def encodePlacement {k N : ℕ} (p : Placement k N) : Binary :=
  natCodec.list.put (List.ofFn (fun i => (p i).val))

theorem readPlacement_encoded {k N : ℕ} (p : Placement k N) (i : Fin k) :
    BinaryFramedArray.readList (pack (encodePlacement p) (encodeNat i.val)) = encodeNat (p i).val := by
  rw [encodePlacement, natList_put_asBinary, BinaryFramedArray.readList_pack, decode_encodeNat]
  simp only [List.map_ofFn, List.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.getD_some,
    Function.comp_apply, Fin.eta]

private theorem applicationPayload_exact {G : GateLibrary} {k : ℕ} (a : GateApplication G k) :
    applicationPayload a = block (encodeNat a.gate.val) ++
      natCodec.list.put (List.ofFn (fun i => (a.placement i).val)) := rfl

/-- Request `pack embedding applicationPayload`. Retain the encoded
gate identifier and relabel each of the encoded port labels. -/
def applicationTransportOutput (bits : Binary) : Binary :=
  block (firstPayload (secondPayload bits)) ++
    mapFramedList BinaryFramedArray.readList
      (pack (firstPayload bits) (afterFirstBlock (secondPayload bits)))

theorem bitPolyTime_applicationTransportOutput : BitPolyTime applicationTransportOutput :=
  (BinaryCodecMachine.bitPolyTime_block.comp (bitPolyTime_firstPayload.comp bitPolyTime_secondPayload)).append
    ((bitPolyTime_mapFramedList BinaryFramedArray.bitPolyTime_readList).comp
      (bitPolyTime_pack bitPolyTime_firstPayload (bitPolyTime_afterFirstBlock.comp bitPolyTime_secondPayload)))

@[simp] theorem applicationTransportOutput_encoded {G : GateLibrary} {k N : ℕ}
    (p : Placement k N) (a : GateApplication G k) :
    applicationTransportOutput (pack (encodePlacement p) (applicationPayload a)) =
      applicationPayload (transportApplication p a) := by
  simp only [applicationTransportOutput, firstPayload_pack, secondPayload_pack, applicationPayload_exact,
    firstPayload_block_append, afterFirstBlock_block_append, natList_put_stream, List.length_ofFn,
    mapFramedList_stream, List.map_ofFn, Function.comp_def, readPlacement_encoded,
    transportApplication, Function.Embedding.trans_apply]

/-- Request `pack embedding encodedCircuit`. Output the existing
escaped native circuit format, suitable for concatenation or conversion
to the paper's original raw instance syntax. -/
def circuitTransportOutput : Binary → Binary := mapFramedList applicationTransportOutput

theorem bitPolyTime_circuitTransportOutput : BitPolyTime circuitTransportOutput :=
  bitPolyTime_mapFramedList bitPolyTime_applicationTransportOutput

@[simp] theorem circuitTransportOutput_encoded {G : GateLibrary} {k N : ℕ}
    (p : Placement k N) (c : Circuit G k) :
    circuitTransportOutput (pack (encodePlacement p) (encodeCircuit c)) =
      encodeCircuit (transportCircuit p c) := by
  simp only [circuitTransportOutput, encodeCircuit_eq, natCodec, List.length_map,
    mapFramedList_stream, List.map_map, Function.comp_def, applicationTransportOutput_encoded,
    transportCircuit]

/-- Convert the transported circuit to the original raw application list. -/
def transportOutput : Binary → Binary :=
  PositiveNativeWordInstance.rawCircuitOutput ∘ circuitTransportOutput

theorem bitPolyTime_transportOutput : BitPolyTime transportOutput :=
  PositiveNativeWordInstance.bitPolyTime_rawCircuitOutput.comp bitPolyTime_circuitTransportOutput

@[simp] theorem transportOutput_encoded {G : GateLibrary} {k N : ℕ}
    (p : Placement k N) (c : Circuit G k) :
    transportOutput (pack (encodePlacement p) (encodeCircuit c)) =
      rawApplicationCodec.list.put ((transportCircuit p c).map rawApplication) := by
  simp only [transportOutput, Function.comp_apply, circuitTransportOutput_encoded,
    PositiveNativeWordInstance.rawCircuitOutput_encoded]

theorem transportOutput_decodes {G : GateLibrary} {k N : ℕ}
    (p : Placement k N) (c : Circuit G k) :
    rawApplicationCodec.list.decode (transportOutput (pack (encodePlacement p) (encodeCircuit c))) =
      some ((transportCircuit p c).map rawApplication) := by
  rw [transportOutput_encoded, Codec.decode_put]

/-- Complete raw instance request, with a transport request in the last
field of the existing native instance framing. -/
def instanceTransportOutput (bits : Binary) : Binary :=
  PositiveNativeWordInstance.instanceOutput
    (PositiveNativeWordInstance.request (firstPayload bits)
      (PositiveNativeWordInstance.inputField bits) (PositiveNativeWordInstance.outputField bits)
      (circuitTransportOutput (PositiveNativeWordInstance.circuitField bits)))

theorem bitPolyTime_instanceTransportOutput : BitPolyTime instanceTransportOutput :=
  PositiveNativeWordInstance.bitPolyTime_instanceOutput.comp
    (bitPolyTime_pack bitPolyTime_firstPayload
      (bitPolyTime_pack PositiveNativeWordInstance.bitPolyTime_inputField
        (bitPolyTime_pack PositiveNativeWordInstance.bitPolyTime_outputField
          (bitPolyTime_circuitTransportOutput.comp PositiveNativeWordInstance.bitPolyTime_circuitField))))

open PositiveNativeWordInstance in
theorem instanceTransportOutput_encoded {G : GateLibrary} {k N : ℕ} (p : Placement k N)
    (x y : Binary) (hx : x.length = N) (hy : y.length = N) (c : Circuit G k) :
    instanceTransportOutput (request (encodeNat N) x y (pack (encodePlacement p) (encodeCircuit c))) =
      encodeInstance (nativeInstance x y (transportCircuit p c) hx hy) := by
  simp only [instanceTransportOutput, request, inputField, outputField, circuitField, firstPayload_pack,
    secondPayload_pack, circuitTransportOutput_encoded]
  exact instanceOutput_encoded x y (transportCircuit p c) hx hy

open PositiveNativeWordInstance in
theorem instanceTransportOutput_decodes {G : GateLibrary} {k N : ℕ} (p : Placement k N)
    (x y : Binary) (hx : x.length = N) (hy : y.length = N) (c : Circuit G k) :
    decodeInstance (nativeSignature G)
      (instanceTransportOutput (request (encodeNat N) x y (pack (encodePlacement p) (encodeCircuit c)))) =
      some (nativeInstance x y (transportCircuit p c) hx hy) := by
  rw [instanceTransportOutput_encoded p x y hx hy c, decode_encode_instance]

end
end AdditiveDichotomyRebuild.BinaryNativeCircuitTransport
