import AdditiveDichotomyRebuild.AcceptanceAmplitudeCircuit
import AdditiveDichotomyRebuild.PositiveNativeWordCodecOperations
import AdditiveDichotomyRebuild.BinaryProductStateSizeClock

/-! A total bit program for the acceptance-to-amplitude reduction. The
application parser keeps wire numbers and gate identifiers literal. Only the
new flag wire, complete endpoints, and inverse applications are added. -/
namespace AdditiveDichotomyRebuild.AcceptanceAmplitudeCircuit
open GateSemantics ComputationalBitModel MainDichotomySpecification Computability
open StandardQuantumGateLibrary StandardQuantumGateInverse NativeFreshAncillaComposition
open PositiveNativeWordCodec PositiveNativeWordInstance
open BinaryBlockDecoderMachine BinarySecondBlockDecoder BinaryFramedListFold
open BinaryNativeApplicationParser
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)
open BinaryNaturalDivision (bitPolyTime_const sumPayload_pack)
open BinaryProductStateSize (repeatFixed bitPolyTime_repeatFixed)
open BinaryProductEndpoint (flattenStream bitPolyTime_flattenStream flattenStream_encoded)
open BinaryFiniteLocalPermutationCircuit (reverseStream bitPolyTime_reverseStream reverseStream_stream)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 250000

def originalWordOutput (bits : Binary) : Binary :=
  frameApplicationList standardSignature (skipBlocks 3 bits)

theorem bitPolyTime_originalWordOutput : BitPolyTime originalWordOutput :=
  (bitPolyTime_frameApplicationList standardSignature).comp (bitPolyTime_skipBlocks 3)

@[simp] theorem rawApplication_transport_dataWires {G : GateLibrary} {n : ℕ}
    (a : GateApplication G n) :
    rawApplication (transportApplication (dataWires n) a) = rawApplication a := rfl

theorem originalWordOutput_encoded (q : QuantumInstance) :
    originalWordOutput (encodeInstance q.val) =
      encodeCircuit (transportCircuit (dataWires q.val.width) (asNative q).circuit) := by
  have hs : skipBlocks 3 (encodeInstance q.val) = rawApplicationCodec.list.put q.val.val.2.2.2 := by
    simp only [encodeInstance, rawCodec, Codec.pair, binaryCodec, natCodec, skipBlocks, afterFirstBlock_block_append]
    rfl
  rw [originalWordOutput, hs, frameApplicationList_valid _ q.val.width _ q.val.property.2.2,
    encodeCircuit_eq]
  have happs : (asNative q).circuit.map rawApplication = q.val.val.2.2.2 :=
    BinaryProductCircuitInstanceCoordinates.circuit_applicationData (asNative q)
  have hl := congrArg List.length happs
  simp only [List.length_map] at hl
  have ht : (transportCircuit (dataWires q.val.width) (asNative q).circuit).map rawApplication =
      q.val.val.2.2.2 := by
    rw [transportCircuit, List.map_map, ← happs]
    apply List.map_congr_left
    intro a _
    exact rawApplication_transport_dataWires a
  simp only [Codec.list, binaryCodec, List.length_map, transportCircuit_length, hl]
  congr 1
  have hp : (transportCircuit (dataWires q.val.width) (asNative q).circuit).map applicationPayload =
      q.val.val.2.2.2.map rawApplicationCodec.put := by
    calc
      _ = ((transportCircuit (dataWires q.val.width) (asNative q).circuit).map rawApplication).map
          rawApplicationCodec.put := by
        rw [List.map_map]
        apply List.map_congr_left
        intro a _
        rfl
      _ = _ := congrArg (List.map rawApplicationCodec.put) ht
  exact congrArg (List.flatMap block) hp.symm

/-- In an encoded original gate item the first block is the gate number.
The inverse of T is seven copies and the other gates are self-adjoint. -/
def expandItem (bits : Binary) : Binary :=
  if firstPayload bits = encodeNat 1 then repeatFixed 7 (block bits) else block bits

theorem bitPolyTime_expandItem : BitPolyTime expandItem := by
  have hp := (BinaryConditionalMachine.bitPolyTime_eq_fixed (encodeNat 1)).comp bitPolyTime_firstPayload
  exact hp.ite ((bitPolyTime_repeatFixed 7).comp BinaryCodecMachine.bitPolyTime_block)
    BinaryCodecMachine.bitPolyTime_block

theorem expandItem_encoded {n : ℕ} (a : GateApplication standardLibrary n) :
    expandItem (applicationPayload a) =
      stream ((List.replicate (inverseCopies a.gate) a).map applicationPayload) := by
  have hg : firstPayload (applicationPayload a) = encodeNat a.gate.val := by
    simp [applicationPayload, rawApplication, rawApplicationCodec, Codec.pair, natCodec,
      firstPayload_block_append]
  have hh : encodeNat a.gate.val = encodeNat 1 ↔ a.gate.val = 1 := by
    constructor
    · intro h
      simpa only [decode_encodeNat] using congrArg decodeNat h
    · rintro h; rw [h]
  by_cases h : a.gate.val = 1 <;>
    simp [expandItem, hg, hh, inverseCopies, h, repeatFixed, List.replicate_succ, stream_cons]

def copyStream (bits : Binary) : Binary :=
  flattenStream (mapStream expandItem (reverseStream bits))

theorem bitPolyTime_copyStream : BitPolyTime copyStream := by
  unfold copyStream
  simpa only [Function.comp_def] using
    bitPolyTime_flattenStream.comp ((bitPolyTime_mapStream bitPolyTime_expandItem).comp bitPolyTime_reverseStream)

private theorem expandItems {n : ℕ} (c : Circuit standardLibrary n) :
    (c.map (fun a => expandItem (applicationPayload a))).flatten =
      stream ((c.flatMap (fun a => List.replicate (inverseCopies a.gate) a)).map applicationPayload) := by
  induction c with
  | nil => rfl
  | cons a c ih =>
    simp only [List.map_cons, List.flatten_cons, List.flatMap_cons, List.map_append]
    rw [ih, expandItem_encoded]
    simp only [stream, List.flatMap_append]

theorem copyStream_encoded {n : ℕ} (c : Circuit standardLibrary n) :
    copyStream (stream (c.map applicationPayload)) =
      stream ((inverseCircuit c).map applicationPayload) := by
  unfold copyStream inverseCircuit
  rw [reverseStream_stream, ← List.map_reverse, mapStream_stream, flattenStream_encoded, List.map_map]
  exact expandItems c.reverse

/-- The expanded stream determines its own length, independently of the
integer stored in the untrusted original list header. -/
def countStream (bits : Binary) : Binary := flattenStream (mapStream (fun _ => [true]) bits)

theorem bitPolyTime_countStream : BitPolyTime countStream := by
  unfold countStream
  simpa only [Function.comp_def] using
    bitPolyTime_flattenStream.comp (bitPolyTime_mapStream (bitPolyTime_const [true]))

@[simp] theorem countStream_length (items : List Binary) :
    (countStream (stream items)).length = items.length := by
  simp only [countStream, mapStream_stream, flattenStream_encoded]
  induction items with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append,
      List.length_cons, List.length_nil]
    omega

def inverseWordOutput (bits : Binary) : Binary :=
  let items := copyStream (afterFirstBlock bits)
  block (RationalToDyadic.lengthPayload (countStream items)) ++ items

theorem bitPolyTime_inverseWordOutput : BitPolyTime inverseWordOutput := by
  have hstream := bitPolyTime_copyStream.comp bitPolyTime_afterFirstBlock
  have hcount := (BinaryCodecMachine.bitPolyTime_block.comp RationalToDyadic.bitPolyTime_lengthPayload).comp
    (bitPolyTime_countStream.comp hstream)
  unfold inverseWordOutput
  simpa only [Function.comp_def] using hcount.append hstream

theorem inverseWordOutput_encoded {n : ℕ} (c : Circuit standardLibrary n) :
    inverseWordOutput (encodeCircuit c) = encodeCircuit (inverseCircuit c) := by
  rw [encodeCircuit_eq, encodeCircuit_eq]
  simp only [inverseWordOutput, natCodec, afterFirstBlock_block_append, copyStream_encoded,
    RationalToDyadic.lengthPayload_formula, countStream_length, List.length_map]

/-- This is the one new gate, CNOT with ordered wire list `[0,n]`.
The physical input carries its target index, so n need not be fixed. -/
def copyWordOutput (bits : Binary) : Binary :=
  natCodec.put 1 ++ block
    (natCodec.put 2 ++ natCodec.put 2 ++ natCodec.put 0 ++ block (firstPayload bits))

theorem bitPolyTime_copyWordOutput : BitPolyTime copyWordOutput := by
  have hinner := (bitPolyTime_const (natCodec.put 2 ++ natCodec.put 2 ++ natCodec.put 0)).append
    (BinaryCodecMachine.bitPolyTime_block.comp bitPolyTime_firstPayload)
  exact (bitPolyTime_const (natCodec.put 1)).append (BinaryCodecMachine.bitPolyTime_block.comp hinner)

theorem copyWordOutput_encoded (q : QuantumInstance) :
    copyWordOutput (encodeInstance q.val) = encodeCircuit [copyFlag q.val.width q.property] := by
  have hp : firstPayload (encodeInstance q.val) = encodeNat q.val.width := by
    simp [encodeInstance, rawCodec, Codec.pair, natCodec, firstPayload_block_append]
    rfl
  rw [copyWordOutput, hp, encodeCircuit_eq]
  have hindices : rawApplication (copyFlag q.val.width q.property) = (2,[0,q.val.width]) := by
    apply Prod.ext
    · rfl
    · change List.ofFn (fun i : Fin 2 => (copyPlacement q.val.width q.property i).val) = _
      rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
      simp [copyPlacement_zero, copyPlacement_one]
  simp only [List.map_cons, List.map_nil, stream_cons, stream_nil, List.append_nil,
    applicationPayload, hindices, rawApplicationCodec, Codec.pair, Codec.list, List.length_cons,
    List.length_nil, List.flatMap_cons, List.flatMap_nil, natCodec, List.append_assoc]

def completeWordOutput (bits : Binary) : Binary :=
  let c := originalWordOutput bits
  concatWordOutput (pack c (concatWordOutput (pack (copyWordOutput bits) (inverseWordOutput c))))

theorem bitPolyTime_completeWordOutput : BitPolyTime completeWordOutput := by
  have hi := bitPolyTime_inverseWordOutput.comp bitPolyTime_originalWordOutput
  have hr := bitPolyTime_concatWordOutput.comp (bitPolyTime_copyWordOutput.pair hi)
  unfold completeWordOutput
  simpa only [Function.comp_def, pack, binaryCodec] using
    bitPolyTime_concatWordOutput.comp (bitPolyTime_originalWordOutput.pair hr)

theorem completeWordOutput_encoded (q : QuantumInstance) :
    completeWordOutput (encodeInstance q.val) =
      encodeCircuit (completeWord q.property (asNative q).circuit) := by
  simp only [completeWordOutput, originalWordOutput_encoded, copyWordOutput_encoded,
    inverseWordOutput_encoded, concatWordOutput_circuit_encoded, completeWord]

private def appendFalse (bits : Binary) : Binary := bits ++ [false]

private theorem appendFalse_iterate (bits : Binary) (k : ℕ) :
    appendFalse^[k] bits = bits ++ List.replicate k false := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [appendFalse, List.append_assoc, List.replicate_succ']

private theorem appendFalse_size : PolynomialIntermediateSize appendFalse Polynomial.X := by
  intro bits count stage hs
  simp only [appendFalse_iterate, List.length_append, List.length_replicate, Polynomial.eval_X]
  omega

/-- Use the physically present dummy endpoint only for its length, since
the original quantum acceptance calculation always starts from zero. -/
def zeroDataOutput (bits : Binary) : Binary :=
  unaryIteration appendFalse (pack [] (firstPayload (afterFirstBlock bits)))

theorem bitPolyTime_zeroDataOutput : BitPolyTime zeroDataOutput := by
  have hs : BitPolyTime appendFalse := (bitPolyTime_id.append (bitPolyTime_const [false]))
  unfold zeroDataOutput
  exact (hs.unaryIteration _ appendFalse_size).comp
    ((bitPolyTime_const []).pair (bitPolyTime_firstPayload.comp bitPolyTime_afterFirstBlock))

theorem zeroDataOutput_encoded (q : QuantumInstance) :
    zeroDataOutput (encodeInstance q.val) = List.replicate q.val.width false := by
  have hlen : (firstPayload (afterFirstBlock (encodeInstance q.val))).length = q.val.width := by
    simp only [encodeInstance, rawCodec, Codec.pair, natCodec, binaryCodec, afterFirstBlock_block_append,
      firstPayload_block_append]
    exact q.val.property.1
  simp only [zeroDataOutput, unaryIteration, firstPayload_pack, secondPayload_pack,
    appendFalse_iterate, List.nil_append, hlen]

def widthOutput (bits : Binary) : Binary :=
  BinaryNaturalAddition.sumPayload (pack (firstPayload bits) (encodeNat 1))

theorem bitPolyTime_widthOutput : BitPolyTime widthOutput := by
  unfold widthOutput
  simpa only [Function.comp_def, pack, binaryCodec] using
    BinaryNaturalAddition.bitPolyTime_sumPayload.comp
      (bitPolyTime_firstPayload.pair (bitPolyTime_const (encodeNat 1)))

theorem widthOutput_encoded (q : QuantumInstance) :
    widthOutput (encodeInstance q.val) = encodeNat (q.val.width + 1) := by
  simp only [widthOutput, sumPayload_pack, encodeInstance, rawCodec, Codec.pair, natCodec,
    firstPayload_block_append, decode_encodeNat, Instance.width]

def completeOutput (bits : Binary) : Binary :=
  instanceOutput (request (widthOutput bits) (zeroDataOutput bits ++ [false])
    (zeroDataOutput bits ++ [true]) (completeWordOutput bits))

theorem bitPolyTime_completeOutput : BitPolyTime completeOutput := by
  unfold completeOutput request
  simpa only [Function.comp_def, pack, binaryCodec] using
    bitPolyTime_instanceOutput.comp (bitPolyTime_widthOutput.pair
      ((bitPolyTime_zeroDataOutput.append (bitPolyTime_const [false])).pair
        ((bitPolyTime_zeroDataOutput.append (bitPolyTime_const [true])).pair bitPolyTime_completeWordOutput)))

theorem completeOutput_encoded (q : QuantumInstance) :
    completeOutput (encodeInstance q.val) = encodeInstance (completeInstance q) := by
  simp only [completeOutput, widthOutput_encoded, zeroDataOutput_encoded, completeWordOutput_encoded]
  exact instanceOutput_encoded (endpointWord q.val.width false) (endpointWord q.val.width true)
    (completeWord q.property (asNative q).circuit) (endpointWord_length _ _) (endpointWord_length _ _)

theorem completeOutput_decodes (q : QuantumInstance) :
    decodeInstance standardSignature (completeOutput (encodeInstance q.val)) = some (completeInstance q) := by
  rw [completeOutput_encoded]
  exact decode_encode_instance (completeInstance q)

/-- The standard library's fixed modulus promise is already hard in the
original uniform finite-circuit model. -/
theorem standard_modulus_BQPHard : BQPHard (nativeModulusGap standardLibrary) := by
  intro P hP
  obtain ⟨Q, hno, hyes⟩ := hP
  have hu : BitPolyTime (fun x => encodeInstance (completeInstance (Q.circuit x))) := by
    simpa only [Function.comp_def, completeOutput_encoded] using bitPolyTime_completeOutput.comp Q.uniform
  apply reduction_of_native_constructor P Instance.modulus _ _ _ (completeInstance ∘ Q.circuit) hu
  · intro x hx
    rw [Function.comp_apply, completeInstance_modulus]
    exact (hno x hx).trans (by norm_num)
  · intro x hx
    rw [Function.comp_apply, completeInstance_modulus]
    exact (by norm_num : (3/5:ℝ) ≤ 2/3).trans (hyes x hx)

/-- The same program gives fixed probability hardness, since the lifted
endpoint's squared modulus is the original acceptance probability squared. -/
theorem standard_probability_BQPHard : BQPHard (nativeProbabilityGap standardLibrary) := by
  intro P hP
  obtain ⟨Q, hno, hyes⟩ := hP
  have hu : BitPolyTime (fun x => encodeInstance (completeInstance (Q.circuit x))) := by
    simpa only [Function.comp_def, completeOutput_encoded] using bitPolyTime_completeOutput.comp Q.uniform
  apply reduction_of_native_constructor P Instance.probability _ _ _ (completeInstance ∘ Q.circuit) hu
  · intro x hx
    rw [Function.comp_apply, completeInstance_probability]
    exact (pow_le_pow_left₀ (acceptance_nonneg _) (hno x hx) 2).trans (by norm_num)
  · intro x hx
    rw [Function.comp_apply, completeInstance_probability]
    exact (by norm_num : (1/3:ℝ) ≤ (2/3:ℝ)^2).trans
      (pow_le_pow_left₀ (by norm_num) (hyes x hx) 2)

end
end AdditiveDichotomyRebuild.AcceptanceAmplitudeCircuit
