import AdditiveDichotomyRebuild.StandardEndpointCircuitMachineSource
import AdditiveDichotomyRebuild.StandardEndpointCircuitMachineRows
import AdditiveDichotomyRebuild.AcceptanceAmplitudeCircuitMachine

/-! A total finite bit program from raw standard instances to the actual
positive gate word that measures their complete output endpoint. -/
namespace AdditiveDichotomyRebuild.StandardEndpointCircuitMachine

open GateSemantics ComputationalBitModel Computability MainDichotomySpecification
open StandardQuantumGateLibrary StandardQuantumToffoli
open PositiveNativeWordCodec (encodeCircuit encodeCircuit_eq applicationPayload rawApplication)
open BinaryNativeCircuitTransport (encodePlacement circuitTransportOutput
  bitPolyTime_circuitTransportOutput circuitTransportOutput_encoded)
open BinaryBlockDecoderMachine BinarySecondBlockDecoder BinaryFramedListFold
open BinaryNativeApplicationParser
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)
open BinaryNaturalDivision (bitPolyTime_const)
open BinaryProductStateSize (repeatFixed repeatFixed_length bitPolyTime_repeatFixed)
open BinaryProductEndpoint (flattenStream flattenStream_encoded bitPolyTime_flattenStream)
open AcceptanceAmplitudeCircuit (countStream countStream_length bitPolyTime_countStream)
open RationalToDyadic (lengthPayload lengthPayload_formula bitPolyTime_lengthPayload)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

def inputWord (bits : Binary) : Binary := firstPayload (afterFirstBlock bits)
def targetWord (bits : Binary) : Binary := firstPayload (skipBlocks 2 bits)

theorem bitPolyTime_inputWord : BitPolyTime inputWord := bitPolyTime_firstPayload.comp bitPolyTime_afterFirstBlock
theorem bitPolyTime_targetWord : BitPolyTime targetWord := bitPolyTime_firstPayload.comp (bitPolyTime_skipBlocks 2)

def labelWord (offset : ℕ) (bits : Binary) : Binary :=
  lengthPayload (repeatFixed 2 (firstPayload bits) ++ List.replicate offset false)

theorem bitPolyTime_labelWord (offset : ℕ) : BitPolyTime (labelWord offset) :=
  bitPolyTime_lengthPayload.comp
    (((bitPolyTime_repeatFixed 2).comp bitPolyTime_firstPayload).append (bitPolyTime_const _))

theorem labelWord_pack (offset : ℕ) (clock rest : Binary) :
    labelWord offset (pack clock rest) = encodeNat (2*clock.length+offset) := by
  simp only [labelWord,lengthPayload_formula,firstPayload_pack,List.length_append,repeatFixed_length,
    List.length_replicate]

def singlePort (label : Binary) : Binary := natCodec.put 1 ++ block label
def triplePorts (a b c : Binary) : Binary := natCodec.put 3 ++ block a ++ block b ++ block c
def finalPorts (label : Binary) : Binary := natCodec.put 2 ++ block label ++ natCodec.put 0

theorem bitPolyTime_singlePort : BitPolyTime singlePort :=
  (bitPolyTime_const (natCodec.put 1)).append BinaryCodecMachine.bitPolyTime_block

theorem bitPolyTime_triplePorts {f g h : Binary → Binary}
    (hf : BitPolyTime f) (hg : BitPolyTime g) (hh : BitPolyTime h) :
    BitPolyTime (fun bits => triplePorts (f bits) (g bits) (h bits)) := by
  unfold triplePorts
  have hb := BinaryCodecMachine.bitPolyTime_block
  exact (((bitPolyTime_const (natCodec.put 3)).append (hb.comp hf)).append (hb.comp hg)).append (hb.comp hh)

theorem bitPolyTime_finalPorts : BitPolyTime finalPorts :=
  ((bitPolyTime_const (natCodec.put 2)).append BinaryCodecMachine.bitPolyTime_block).append
    (bitPolyTime_const (natCodec.put 0))

def gatedStream (ports word : Binary) : Binary :=
  afterFirstBlock (circuitTransportOutput (pack ports word))

theorem bitPolyTime_gatedStream {p c : Binary → Binary} (hp : BitPolyTime p) (hc : BitPolyTime c) :
    BitPolyTime (fun bits => gatedStream (p bits) (c bits)) := by
  unfold gatedStream
  simpa only [Function.comp_def] using
    bitPolyTime_afterFirstBlock.comp (bitPolyTime_circuitTransportOutput.comp (bitPolyTime_pack hp hc))

theorem gatedStream_encoded {k N : ℕ} (p : Placement k N) (c : Circuit standardLibrary k) :
    gatedStream (encodePlacement p) (encodeCircuit c) =
      stream ((NativeFreshAncillaComposition.transportCircuit p c).map applicationPayload) := by
  rw [gatedStream,circuitTransportOutput_encoded,encodeCircuit_eq]
  exact afterFirstBlock_block_append _ _

def maskItem (selected : Bool) (bits : Binary) : Binary :=
  if secondPayload bits = [selected] then gatedStream (singlePort (labelWord 2 bits)) xCode else []

theorem bitPolyTime_maskItem (selected : Bool) : BitPolyTime (maskItem selected) := by
  have hp := (BinaryConditionalMachine.bitPolyTime_eq_fixed [selected]).comp bitPolyTime_secondPayload
  exact hp.ite (bitPolyTime_gatedStream (bitPolyTime_singlePort.comp (bitPolyTime_labelWord 2))
    (bitPolyTime_const xCode)) (bitPolyTime_const [])

def prefixItem (bits : Binary) : Binary :=
  gatedStream (triplePorts (labelWord 1 bits) (labelWord 2 bits) (labelWord 3 bits)) toffoliCode

theorem bitPolyTime_prefixItem : BitPolyTime prefixItem := by
  unfold prefixItem
  exact bitPolyTime_gatedStream (bitPolyTime_triplePorts (bitPolyTime_labelWord 1)
    (bitPolyTime_labelWord 2) (bitPolyTime_labelWord 3)) (bitPolyTime_const toffoliCode)

def rowMap (f : Binary → Binary) (bits : Binary) : Binary :=
  flattenStream (mapStream f (indexedStream bits))

theorem bitPolyTime_rowMap {f : Binary → Binary} (hf : BitPolyTime f) : BitPolyTime (rowMap f) := by
  unfold rowMap
  simpa only [Function.comp_def] using
    bitPolyTime_flattenStream.comp ((bitPolyTime_mapStream hf).comp bitPolyTime_indexedStream)

theorem rowMap_formula (f : Binary → Binary) (bits : Binary) :
    rowMap f bits =
      (List.ofFn (fun i : Fin bits.length => f (pack (List.replicate i.val true) [bits[i.val]]))).flatten := by
  simp only [rowMap,indexedStream_eq,indexedRows_eq_ofFn,Nat.zero_add,mapStream_stream,
    flattenStream_encoded,List.map_ofFn,Function.comp_def]

def dataPorts (bits : Binary) : Binary :=
  block (lengthPayload bits) ++ mapStream (labelWord 2) (indexedStream bits)

theorem bitPolyTime_dataPorts : BitPolyTime dataPorts := by
  have hlen := BinaryCodecMachine.bitPolyTime_block.comp bitPolyTime_lengthPayload
  have hp := (bitPolyTime_mapStream (bitPolyTime_labelWord 2)).comp bitPolyTime_indexedStream
  unfold dataPorts
  simpa only [Function.comp_def] using hlen.append hp

theorem dataPorts_encoded (b : Binary) :
    dataPorts b = encodePlacement (dataPlacement b.length) := by
  rw [dataPorts,indexedStream_eq,indexedRows_eq_ofFn,mapStream_stream,List.map_ofFn]
  simp only [Nat.zero_add,Function.comp_def,labelWord_pack,List.length_replicate,lengthPayload_formula,
    encodePlacement,Codec.list,natCodec,List.length_ofFn,stream]
  have hm : List.ofFn (fun i : Fin b.length => encodeNat (2*i.val+2)) =
      (List.ofFn (fun i => ((dataPlacement b.length) i).val)).map encodeNat := by
    simp only [List.map_ofFn,Function.comp_def]
    rfl
  rw [hm,List.flatMap_map]

private theorem singlePort_wirePlacement {N : ℕ} (i : Fin N) :
    singlePort (encodeNat i.val) = encodePlacement (wirePlacement i) := by
  simp [singlePort,encodePlacement,Codec.list,natCodec,List.ofFn_succ,List.ofFn_zero]

private theorem triplePorts_prefixPlacement (n : ℕ) (i : Fin n) :
    triplePorts (encodeNat (2*i.val+1)) (encodeNat (2*i.val+2)) (encodeNat (2*i.val+3)) =
      encodePlacement (prefixPlacement n i) := by
  simp only [triplePorts,encodePlacement,Codec.list,natCodec,List.ofFn_succ,List.ofFn_zero,
    List.length_cons,List.length_nil,List.flatMap_cons,List.flatMap_nil,List.append_nil,Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two,prefixPlacement_zero,prefixPlacement_one,prefixPlacement_two,prefixWire_val,
    dataWire_val,Fin.val_castSucc,Fin.val_succ,List.append_assoc]
  rw [show 2*(i.val+1)+1 = 2*i.val+3 by omega]

private theorem finalPorts_flagPlacement (n : ℕ) :
    finalPorts (encodeNat (2*n+1)) =
      encodePlacement (pairPlacement (prefixWire n (Fin.last n)) (flagWire n) (prefix_ne_flag _ _)) := by
  simp [finalPorts,encodePlacement,Codec.list,natCodec,List.ofFn_succ,List.ofFn_zero,List.append_assoc]

private theorem maskItem_row (selected b : Bool) (n : ℕ) (i : Fin n) :
    maskItem selected (pack (List.replicate i.val true) [b]) =
      stream ((if b = selected then placedX (dataWire n i) else []).map applicationPayload) := by
  by_cases h : b = selected
  · simp only [maskItem,secondPayload_pack,h,ite_true,labelWord_pack,List.length_replicate]
    rw [← dataWire_val n i,singlePort_wirePlacement]
    exact gatedStream_encoded (wirePlacement (dataWire n i)) _
  · simp [maskItem,h]

private theorem prefixItem_row (b : Bool) (n : ℕ) (i : Fin n) :
    prefixItem (pack (List.replicate i.val true) [b]) =
      stream ((prefixTerm n i).map applicationPayload) := by
  rw [prefixItem,labelWord_pack,labelWord_pack,labelWord_pack,List.length_replicate,
    triplePorts_prefixPlacement]
  exact gatedStream_encoded (prefixPlacement n i) _

private theorem stream_flatten_map_word {α : Type} {N : ℕ} (xs : List α)
    (f : α → Circuit standardLibrary N) :
    (xs.map (fun i => stream ((f i).map applicationPayload))).flatten =
      stream ((xs.flatMap f).map applicationPayload) := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    rw [List.map_cons,List.flatten_cons,ih,List.flatMap_cons,List.map_append]
    simp only [stream,List.flatMap_append]

theorem maskStream_encoded (selected : Bool) (bits : Binary) :
    rowMap (maskItem selected) bits =
      stream ((maskWord (fun i : Fin bits.length => decide (bits[i.val] = selected))).map applicationPayload) := by
  rw [rowMap_formula]
  simp only [maskItem_row]
  rw [List.ofFn_eq_map]
  simpa only [maskWord,decide_eq_true_eq] using stream_flatten_map_word (List.finRange bits.length)
    (fun i : Fin bits.length => if bits[i.val] = selected then placedX (dataWire bits.length i) else [])

theorem prefixStream_encoded (bits : Binary) :
    rowMap prefixItem bits = stream ((prefixWord bits.length).map applicationPayload) := by
  rw [rowMap_formula]
  simp only [prefixItem_row]
  rw [List.ofFn_eq_map]
  exact stream_flatten_map_word (List.finRange bits.length) (prefixTerm bits.length)

def markerStream : Binary := gatedStream (singlePort (encodeNat 1)) xCode

theorem markerStream_encoded (n : ℕ) :
    markerStream = stream ((markerWord n).map applicationPayload) := by
  have h : (prefixWire n 0).val = 1 := by simp
  rw [markerStream,← h,singlePort_wirePlacement]
  exact gatedStream_encoded (wirePlacement (prefixWire n 0)) _

def flagStream (bits : Binary) : Binary :=
  gatedStream (finalPorts (labelWord 1 (pack bits []))) (encodeCircuit localCnot)

theorem bitPolyTime_flagStream : BitPolyTime flagStream := by
  unfold flagStream
  exact bitPolyTime_gatedStream (bitPolyTime_finalPorts.comp ((bitPolyTime_labelWord 1).comp
    (bitPolyTime_pack bitPolyTime_id (bitPolyTime_const [])))) (bitPolyTime_const _)

theorem flagStream_encoded (bits : Binary) :
    flagStream bits = stream ((flagWord bits.length).map applicationPayload) := by
  rw [flagStream,labelWord_pack,finalPorts_flagPlacement]
  exact gatedStream_encoded _ _

def sourceWord (bits : Binary) : Binary :=
  frameApplicationList (nativeSignature standardLibrary) (skipBlocks 3 bits)

theorem bitPolyTime_sourceWord : BitPolyTime sourceWord :=
  (bitPolyTime_frameApplicationList (nativeSignature standardLibrary)).comp (bitPolyTime_skipBlocks 3)

theorem sourceWord_encoded (i : Instance (nativeSignature standardLibrary)) :
    sourceWord (encodeInstance i) = encodeCircuit i.circuit := by
  have hs : skipBlocks 3 (encodeInstance i) = rawApplicationCodec.list.put i.val.2.2.2 := by
    simp only [encodeInstance,rawCodec,Codec.pair,binaryCodec,natCodec,skipBlocks,afterFirstBlock_block_append]
    rfl
  rw [sourceWord,hs,frameApplicationList_valid _ i.width _ i.property.2.2,encodeCircuit_eq]
  have happs : i.circuit.map rawApplication = i.val.2.2.2 :=
    BinaryProductCircuitInstanceCoordinates.circuit_applicationData i
  have hlen := congrArg List.length happs
  simp only [List.length_map] at hlen
  simp only [Codec.list,binaryCodec,hlen,stream,List.flatMap_map,applicationPayload,List.length_map]
  rw [← happs]
  simp only [List.length_map,hlen,List.flatMap_map]

def shiftedStream (bits : Binary) : Binary :=
  gatedStream (dataPorts (inputWord bits)) (sourceWord bits)

theorem bitPolyTime_shiftedStream : BitPolyTime shiftedStream :=
  bitPolyTime_gatedStream (bitPolyTime_dataPorts.comp bitPolyTime_inputWord) bitPolyTime_sourceWord

def completeStream (bits : Binary) : Binary :=
  rowMap (maskItem true) (inputWord bits) ++ shiftedStream bits ++
    rowMap (maskItem false) (targetWord bits) ++ markerStream ++
    rowMap prefixItem (inputWord bits) ++ flagStream (inputWord bits)

theorem bitPolyTime_completeStream : BitPolyTime completeStream := by
  have hi := (bitPolyTime_rowMap (bitPolyTime_maskItem true)).comp bitPolyTime_inputWord
  have ht := (bitPolyTime_rowMap (bitPolyTime_maskItem false)).comp bitPolyTime_targetWord
  have hp := (bitPolyTime_rowMap bitPolyTime_prefixItem).comp bitPolyTime_inputWord
  have hf := bitPolyTime_flagStream.comp bitPolyTime_inputWord
  unfold completeStream
  simpa only [Function.comp_def] using
    ((((hi.append bitPolyTime_shiftedStream).append ht).append (bitPolyTime_const markerStream)).append hp).append hf

def completeCode (bits : Binary) : Binary :=
  block (lengthPayload (countStream (completeStream bits))) ++ completeStream bits

theorem bitPolyTime_completeCode : BitPolyTime completeCode := by
  have hc := bitPolyTime_lengthPayload.comp (bitPolyTime_countStream.comp bitPolyTime_completeStream)
  unfold completeCode
  simpa only [Function.comp_def] using (BinaryCodecMachine.bitPolyTime_block.comp hc).append bitPolyTime_completeStream

def zeroWord (bits : Binary) : Binary :=
  rowMap (fun _ => [false,false]) (inputWord bits) ++ [false,false]

theorem bitPolyTime_zeroWord : BitPolyTime zeroWord := by
  have h := (bitPolyTime_rowMap (bitPolyTime_const [false,false])).comp bitPolyTime_inputWord
  unfold zeroWord
  simpa only [Function.comp_def] using h.append (bitPolyTime_const [false,false])

theorem zeroWord_formula (bits : Binary) :
    zeroWord bits = List.replicate (width (inputWord bits).length) false := by
  rw [zeroWord,rowMap_formula]
  have flatten_const (n : ℕ) :
      (List.ofFn (fun _ : Fin n => [false,false])).flatten = List.replicate (2*n) false := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.ofFn_succ,List.flatten_cons,ih,show 2*(n+1) = 2+2*n by omega,List.replicate_add]
      rfl
  rw [flatten_const,width,List.replicate_add]
  rfl

/-- An original quantum-instance code on the physical extended register.
The two endpoint fields are dummy all-zero words, as required by the
machine's encoding of a quantum acceptance circuit. -/
def output (bits : Binary) : Binary :=
  PositiveNativeWordInstance.instanceOutput (PositiveNativeWordInstance.request
    (lengthPayload (zeroWord bits)) (zeroWord bits) (zeroWord bits) (completeCode bits))

theorem bitPolyTime_output : BitPolyTime output := by
  have h := bitPolyTime_pack (bitPolyTime_lengthPayload.comp bitPolyTime_zeroWord)
    (bitPolyTime_pack bitPolyTime_zeroWord (bitPolyTime_pack bitPolyTime_zeroWord bitPolyTime_completeCode))
  unfold output PositiveNativeWordInstance.request
  simpa only [Function.comp_def] using PositiveNativeWordInstance.bitPolyTime_instanceOutput.comp h

theorem inputWord_encoded (i : Instance (nativeSignature standardLibrary)) :
    inputWord (encodeInstance i) = i.val.2.1 := by
  simp [inputWord,encodeInstance,rawCodec,Codec.pair,binaryCodec,natCodec]

theorem targetWord_encoded (i : Instance (nativeSignature standardLibrary)) :
    targetWord (encodeInstance i) = i.val.2.2.1 := by
  simp [targetWord,encodeInstance,rawCodec,Codec.pair,binaryCodec,natCodec,skipBlocks]

private theorem endpoint_eq_one (b : Binary) (j : Fin b.length) :
    PositiveNativeWordInstance.endpoint b rfl j = 1 ↔ b[j.val] = true := by
  unfold PositiveNativeWordInstance.endpoint
  cases b[j.val] <;> decide

private theorem endpoint_eq_zero (b : Binary) (j : Fin b.length) :
    PositiveNativeWordInstance.endpoint b rfl j = 0 ↔ b[j.val] = false := by
  unfold PositiveNativeWordInstance.endpoint
  cases b[j.val] <;> decide

private theorem maskStream_input {n : ℕ} (b : Binary) (hb : b.length = n) :
    rowMap (maskItem true) b =
      stream ((maskWord (fun i => decide (PositiveNativeWordInstance.endpoint b hb i = 1))).map applicationPayload) := by
  subst n
  simp only [maskStream_encoded,endpoint_eq_one]

private theorem maskStream_target {n : ℕ} (b : Binary) (hb : b.length = n) :
    rowMap (maskItem false) b =
      stream ((maskWord (fun i => decide (PositiveNativeWordInstance.endpoint b hb i = 0))).map applicationPayload) := by
  subst n
  simp only [maskStream_encoded,endpoint_eq_zero]

theorem completeStream_encoded (i : Instance (nativeSignature standardLibrary)) :
    completeStream (encodeInstance i) =
      stream ((asNative (endpointQuantumInstance i)).circuit.map applicationPayload) := by
  have hx : i.val.2.1.length = i.width := i.property.1
  have hports : dataPorts i.val.2.1 = encodePlacement (dataPlacement i.width) := by
    rw [dataPorts_encoded,hx]
  have hp : rowMap prefixItem i.val.2.1 = stream ((prefixWord i.width).map applicationPayload) := by
    rw [prefixStream_encoded,hx]
  have hf : flagStream i.val.2.1 = stream ((flagWord i.width).map applicationPayload) := by
    rw [flagStream_encoded,hx]
  rw [endpointQuantumInstance,ofCircuit_circuit]
  rw [completeStream,shiftedStream,inputWord_encoded,targetWord_encoded,sourceWord_encoded,
    maskStream_input _ i.property.1,maskStream_target _ i.property.2.1,hports,
    gatedStream_encoded,hp,hf,markerStream_encoded i.width]
  simp only [endpointWord,compareWord,Instance.width,List.map_append,stream,List.flatMap_append,List.append_assoc]

theorem output_encoded (i : Instance (nativeSignature standardLibrary)) :
    output (encodeInstance i) = encodeInstance (endpointQuantumInstance i).val := by
  have hx : i.val.2.1.length = i.width := i.property.1
  have hz : zeroWord (encodeInstance i) = List.replicate (width i.width) false := by
    rw [zeroWord_formula,inputWord_encoded,hx]
  have hcode : completeCode (encodeInstance i) = encodeCircuit (asNative (endpointQuantumInstance i)).circuit := by
    rw [completeCode,completeStream_encoded,lengthPayload_formula,countStream_length,List.length_map,
      encodeCircuit_eq]
    rfl
  rw [output,hz,lengthPayload_formula,List.length_replicate,hcode]
  unfold endpointQuantumInstance
  rw [ofCircuit_circuit]
  exact (encode_ofCircuit _ _).symm

theorem output_decodes (i : Instance (nativeSignature standardLibrary)) :
    decodeInstance (nativeSignature standardLibrary) (output (encodeInstance i)) =
      some (asNative (endpointQuantumInstance i)) := by
  rw [output_encoded,decode_asNative]

end
end AdditiveDichotomyRebuild.StandardEndpointCircuitMachine
