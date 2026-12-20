import AdditiveDichotomyRebuild.StandardRepeatedTrials
import AdditiveDichotomyRebuild.StandardRepeatedTrialsIndex
import AdditiveDichotomyRebuild.BinaryNativeCircuitTransport
import AdditiveDichotomyRebuild.BinaryUnaryClockMultiplication

/-! A physical unary clock drives the number of disjoint repetitions.
The input instance's explicit endpoint bounds the width of every
relabeling loop, including on malformed input. -/
namespace AdditiveDichotomyRebuild.StandardRepeatedTrials
open GateSemantics ComputationalBitModel MainDichotomySpecification StandardQuantumGateLibrary
open Computability BinaryBlockDecoderMachine BinarySecondBlockDecoder
open PositiveNativeWordCodec NativeFreshAncillaComposition
open BinaryNativeApplicationParser (skipBlocks bitPolyTime_skipBlocks
  instanceApplicationStream instanceApplicationStream_encoded bitPolyTime_instanceApplicationStream)
open BinaryProductEndpoint (flattenStream flattenStream_encoded bitPolyTime_flattenStream)
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack productPayload_pack)
open BinaryNaturalDivision (bitPolyTime_const sumPayload_pack)
open BinaryFramedListFold (stream)
open RationalToDyadic (lengthPayload lengthPayload_formula bitPolyTime_lengthPayload
  increment increment_formula bitPolyTime_increment)
open BinaryNaturalAddition (sumPayload bitPolyTime_sumPayload)
open BinaryNaturalMultiplication (productPayload bitPolyTime_productPayload)
open BinaryNativeCircuitTransport (encodePlacement circuitTransportOutput bitPolyTime_circuitTransportOutput
  circuitTransportOutput_encoded)
open BinaryUnaryClockMultiplication (multiplyClocks multiplyClocks_pack bitPolyTime_multiplyClocks)
open StandardRepeatedTrialsIndex
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

private theorem bitPolyTime_pack {f g : Binary → Binary} (hf : BitPolyTime f) (hg : BitPolyTime g) :
    BitPolyTime (fun b => pack (f b) (g b)) := hf.pair hg

def sourceWidthClock (bits : Binary) : Binary := firstPayload (skipBlocks 1 bits)

theorem bitPolyTime_sourceWidthClock : BitPolyTime sourceWidthClock :=
  bitPolyTime_firstPayload.comp (bitPolyTime_skipBlocks 1)

@[simp] theorem sourceWidthClock_encoded (q : QuantumInstance) :
    sourceWidthClock (encodeInstance q.val) = q.val.val.2.1 := by
  simp only [sourceWidthClock, encodeInstance, rawCodec, Codec.pair, binaryCodec, natCodec,
    skipBlocks, afterFirstBlock_block_append, firstPayload_block_append]

def sourceCount (bits : Binary) : Binary := firstPayload (skipBlocks 3 bits)

theorem bitPolyTime_sourceCount : BitPolyTime sourceCount :=
  bitPolyTime_firstPayload.comp (bitPolyTime_skipBlocks 3)

@[simp] theorem sourceCount_encoded (q : QuantumInstance) :
    sourceCount (encodeInstance q.val) = encodeNat q.val.val.2.2.2.length := by
  simp only [sourceCount, encodeInstance, rawCodec, Codec.pair, Codec.list, binaryCodec, natCodec,
    skipBlocks, afterFirstBlock_block_append, firstPayload_block_append]

def sourceCircuitOutput (bits : Binary) : Binary :=
  block (sourceCount bits) ++ instanceApplicationStream standardSignature bits

theorem bitPolyTime_sourceCircuitOutput : BitPolyTime sourceCircuitOutput :=
  (BinaryCodecMachine.bitPolyTime_block.comp bitPolyTime_sourceCount).append
    (bitPolyTime_instanceApplicationStream standardSignature)

@[simp] theorem sourceCircuitOutput_encoded (q : QuantumInstance) :
    sourceCircuitOutput (encodeInstance q.val) = encodeCircuit (asNative q).circuit := by
  rw [sourceCircuitOutput, sourceCount_encoded, instanceApplicationStream_encoded, encodeCircuit_eq]
  have hlen := BinaryProductCircuitInstanceCoordinates.circuit_length (asNative q)
  have happ := BinaryProductCircuitInstanceCoordinates.circuit_encoded_applications (asNative q)
  change ((asNative q).circuit.map applicationPayload) = _ at happ
  rw [happ, hlen]
  rfl

private theorem range_eq_map_finRange (n : ℕ) : List.range n = (List.finRange n).map Fin.val := by
  apply List.ext_getElem
  · simp only [List.length_range, List.length_map, List.length_finRange]
  · intro i hi hj
    simp only [List.getElem_range, List.getElem_map, List.getElem_finRange]
    rfl

private def shiftPort (b : Binary) : Binary := sumPayload (pack (firstPayload b) (secondPayload b))

private theorem bitPolyTime_shiftPort : BitPolyTime shiftPort :=
  bitPolyTime_sumPayload.comp (bitPolyTime_pack bitPolyTime_firstPayload bitPolyTime_secondPayload)

private def placementOutput (b : Binary) : Binary :=
  block (lengthPayload (firstPayload b)) ++
    BinaryProductEndpoint.ContextMap.output shiftPort (pack (secondPayload b) (indexStream (firstPayload b)))

private theorem bitPolyTime_placementOutput : BitPolyTime placementOutput := by
  unfold placementOutput
  simpa only [Function.comp_def] using
    ((BinaryCodecMachine.bitPolyTime_block.comp bitPolyTime_lengthPayload).comp bitPolyTime_firstPayload).append
    ((BinaryProductEndpoint.ContextMap.bitPolyTime_output bitPolyTime_shiftPort).comp
      (bitPolyTime_pack bitPolyTime_secondPayload (bitPolyTime_indexStream.comp bitPolyTime_firstPayload)))

private theorem placementOutput_encoded {M n : ℕ} (r : Fin M) (clock : Binary)
    (hclock : clock.length = n) :
    placementOutput (pack clock (encodeNat (1+r.val*n))) = encodePlacement (trialWire (n:=n) r) := by
  simp only [placementOutput, firstPayload_pack, secondPayload_pack, lengthPayload_formula, indexStream_eq,
    hclock, BinaryProductEndpoint.ContextMap.output_pack, List.map_map, shiftPort,
    sumPayload_pack, decode_encodeNat]
  rw [range_eq_map_finRange n, List.map_map, encodePlacement]
  simp only [Codec.list, natCodec, List.ofFn_eq_map, List.length_map, List.length_finRange,
    stream, List.flatMap_map, Function.comp_apply, trialWire_val, decode_encodeNat]

private def trialOffset (b : Binary) : Binary :=
  increment (productPayload (pack (lengthPayload (firstPayload (firstPayload b))) (secondPayload b)))

private theorem bitPolyTime_trialOffset : BitPolyTime trialOffset := by
  unfold trialOffset
  simpa only [Function.comp_def] using bitPolyTime_increment.comp (bitPolyTime_productPayload.comp
      (bitPolyTime_pack (bitPolyTime_lengthPayload.comp (bitPolyTime_firstPayload.comp bitPolyTime_firstPayload))
        bitPolyTime_secondPayload))

private def trialGroup (b : Binary) : Binary :=
  afterFirstBlock (circuitTransportOutput
    (pack (placementOutput (pack (firstPayload (firstPayload b)) (trialOffset b)))
      (secondPayload (firstPayload b))))

private theorem bitPolyTime_trialGroup : BitPolyTime trialGroup := by
  unfold trialGroup
  simpa only [Function.comp_def] using bitPolyTime_afterFirstBlock.comp (bitPolyTime_circuitTransportOutput.comp
    (bitPolyTime_pack (bitPolyTime_placementOutput.comp
      (bitPolyTime_pack (bitPolyTime_firstPayload.comp bitPolyTime_firstPayload) bitPolyTime_trialOffset))
      (bitPolyTime_secondPayload.comp bitPolyTime_firstPayload)))

private theorem trialGroup_encoded {M n : ℕ} (r : Fin M) (clock : Binary)
    (hclock : clock.length = n) (c : Circuit standardLibrary n) :
    trialGroup (pack (pack clock (encodeCircuit c)) (encodeNat r.val)) =
      stream ((transportCircuit (trialWire r) c).map applicationPayload) := by
  have hoff : n*r.val + 1 = 1 + r.val*n := by ac_rfl
  simp only [trialGroup, trialOffset, productPayload_pack, increment_formula, lengthPayload_formula,
    firstPayload_pack, secondPayload_pack, hclock, decode_encodeNat, hoff, placementOutput_encoded r clock hclock,
    circuitTransportOutput_encoded]
  rw [encodeCircuit_eq]
  exact afterFirstBlock_block_append _ _

private def copyContext (b : Binary) : Binary :=
  pack (sourceWidthClock (secondPayload b)) (sourceCircuitOutput (secondPayload b))

private theorem bitPolyTime_copyContext : BitPolyTime copyContext :=
  bitPolyTime_pack (bitPolyTime_sourceWidthClock.comp bitPolyTime_secondPayload)
    (bitPolyTime_sourceCircuitOutput.comp bitPolyTime_secondPayload)

private def repeatCount (b : Binary) : Binary :=
  productPayload (pack (lengthPayload (firstPayload b)) (sourceCount (secondPayload b)))

private theorem bitPolyTime_repeatCount : BitPolyTime repeatCount := by
  unfold repeatCount
  simpa only [Function.comp_def] using bitPolyTime_productPayload.comp
    (bitPolyTime_pack (bitPolyTime_lengthPayload.comp bitPolyTime_firstPayload)
      (bitPolyTime_sourceCount.comp bitPolyTime_secondPayload))

/-- The repeated gate list in the native escaped circuit format, before
attaching the new width and all-zero endpoint fields. -/
def repeatCircuitOutput (bits : Binary) : Binary :=
  block (repeatCount bits) ++ flattenStream
    (BinaryProductEndpoint.ContextMap.output trialGroup (pack (copyContext bits) (indexStream (firstPayload bits))))

theorem bitPolyTime_repeatCircuitOutput : BitPolyTime repeatCircuitOutput := by
  unfold repeatCircuitOutput
  simpa only [Function.comp_def] using (BinaryCodecMachine.bitPolyTime_block.comp bitPolyTime_repeatCount).append
    (bitPolyTime_flattenStream.comp ((BinaryProductEndpoint.ContextMap.bitPolyTime_output bitPolyTime_trialGroup).comp
      (bitPolyTime_pack bitPolyTime_copyContext (bitPolyTime_indexStream.comp bitPolyTime_firstPayload))))

private theorem length_circuitCopies {M n : ℕ} (rs : List (Fin M)) (c : Circuit standardLibrary n) :
    (circuitCopies rs c).length = rs.length*c.length := by
  induction rs with
  | nil => simp [circuitCopies]
  | cons r rs ih =>
    simp only [circuitCopies, List.flatMap_cons, List.length_append, transportCircuit_length,
      List.length_cons, Nat.add_mul, Nat.one_mul] at *
    rw [ih, Nat.add_comm]

private theorem stream_circuitCopies {M n : ℕ} (rs : List (Fin M)) (c : Circuit standardLibrary n) :
    (rs.map (fun r => stream ((transportCircuit (trialWire r) c).map applicationPayload))).flatten =
      stream ((circuitCopies rs c).map applicationPayload) := by
  induction rs with
  | nil => simp [circuitCopies]
  | cons r rs ih =>
    rw [List.map_cons, List.flatten_cons, ih]
    simp only [circuitCopies, List.flatMap_cons, List.map_append,
      stream, List.flatMap_append]

theorem repeatCircuitOutput_encoded (clock : Binary) (q : QuantumInstance) :
    repeatCircuitOutput (pack clock (encodeInstance q.val)) = encodeCircuit (repeatedCircuit clock.length q) := by
  have hclock : q.val.val.2.1.length = q.val.width := q.val.property.1
  have hlen := BinaryProductCircuitInstanceCoordinates.circuit_length (asNative q)
  rw [encodeCircuit_eq]
  simp only [repeatCircuitOutput, repeatCount, copyContext, firstPayload_pack, secondPayload_pack,
    productPayload_pack, lengthPayload_formula, sourceCount_encoded, sourceWidthClock_encoded,
    sourceCircuitOutput_encoded, indexStream_eq, BinaryProductEndpoint.ContextMap.output_pack,
    flattenStream_encoded, decode_encodeNat, repeatedCircuit,
    length_circuitCopies, List.length_finRange, hlen]
  rw [range_eq_map_finRange, List.map_map, List.map_map]
  have hg : (List.finRange clock.length).map
      (fun r : Fin clock.length =>
        trialGroup (pack (pack q.val.val.2.1 (encodeCircuit (asNative q).circuit)) (encodeNat r.val))) =
      (List.finRange clock.length).map (fun r : Fin clock.length =>
        stream ((transportCircuit (trialWire r) (asNative q).circuit).map applicationPayload)) :=
    List.map_congr_left (fun r _ => trialGroup_encoded r q.val.val.2.1 hclock (asNative q).circuit)
  have hh := (congrArg List.flatten hg).trans
    (stream_circuitCopies (List.finRange clock.length) (asNative q).circuit)
  simp only [Function.comp_def, natCodec, asNative] at hh ⊢
  rw [hh]

private def zeroClock (clock : Binary) : Binary :=
  secondPayload (unaryIteration BinaryUnaryClockMultiplication.repeatStep (pack (pack [false] []) clock))

private theorem bitPolyTime_zeroClock : BitPolyTime zeroClock := by
  unfold zeroClock
  simpa only [Function.comp_def, id_eq] using bitPolyTime_secondPayload.comp
    ((BinaryUnaryClockMultiplication.bitPolyTime_repeatStep.unaryIteration _
      BinaryUnaryClockMultiplication.repeatStep_intermediateSize).comp
      (bitPolyTime_pack (bitPolyTime_const (pack [false] [])) bitPolyTime_id))

private theorem zeroClock_eq (clock : Binary) : zeroClock clock = List.replicate clock.length false := by
  simp only [zeroClock, unaryIteration, firstPayload_pack, secondPayload_pack]
  generalize clock.length = k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    simp only [BinaryUnaryClockMultiplication.repeatStep, firstPayload_pack, secondPayload_pack,
      BinaryUnaryClockMultiplication.firstPayload_iterate, ih, List.replicate_succ']

def repeatedZeros (b : Binary) : Binary :=
  false :: zeroClock (multiplyClocks (pack (firstPayload b) (sourceWidthClock (secondPayload b))))

theorem bitPolyTime_repeatedZeros : BitPolyTime repeatedZeros := by
  unfold repeatedZeros
  simpa only [Function.comp_def, List.singleton_append] using (bitPolyTime_const [false]).append
    (bitPolyTime_zeroClock.comp (bitPolyTime_multiplyClocks.comp
      (bitPolyTime_pack bitPolyTime_firstPayload (bitPolyTime_sourceWidthClock.comp bitPolyTime_secondPayload))))

@[simp] theorem repeatedZeros_encoded (clock : Binary) (q : QuantumInstance) :
    repeatedZeros (pack clock (encodeInstance q.val)) = List.replicate (1+clock.length*q.val.width) false := by
  simp only [repeatedZeros, firstPayload_pack, secondPayload_pack, sourceWidthClock_encoded,
    q.val.property.1, multiplyClocks_pack, zeroClock_eq, List.length_replicate]
  rw [Nat.add_comm, List.replicate_succ]
  rfl

def repeatedInstance (M : ℕ) (q : QuantumInstance) : QuantumInstance :=
  ofCircuit (repeatedCircuit M q) (by omega)

@[simp] theorem repeatedInstance_width (M : ℕ) (q : QuantumInstance) :
    (repeatedInstance M q).val.width = 1+M*q.val.width := rfl

@[simp] theorem repeatedInstance_circuit (M : ℕ) (q : QuantumInstance) :
    (asNative (repeatedInstance M q)).circuit = repeatedCircuit M q := ofCircuit_circuit _ _

/-- Source request is `pack trialClock encodedQuantumInstance`. The output
is an instance in the original quantum circuit syntax. -/
def output (b : Binary) : Binary :=
  PositiveNativeWordInstance.instanceOutput
    (PositiveNativeWordInstance.request (lengthPayload (repeatedZeros b)) (repeatedZeros b)
      (repeatedZeros b) (repeatCircuitOutput b))

theorem bitPolyTime_output : BitPolyTime output := by
  unfold output PositiveNativeWordInstance.request
  simpa only [Function.comp_def] using PositiveNativeWordInstance.bitPolyTime_instanceOutput.comp
    (bitPolyTime_pack (bitPolyTime_lengthPayload.comp bitPolyTime_repeatedZeros)
      (bitPolyTime_pack bitPolyTime_repeatedZeros
        (bitPolyTime_pack bitPolyTime_repeatedZeros bitPolyTime_repeatCircuitOutput)))

theorem output_encoded (clock : Binary) (q : QuantumInstance) :
    output (pack clock (encodeInstance q.val)) = encodeInstance (repeatedInstance clock.length q).val := by
  simp only [output, repeatedZeros_encoded, repeatCircuitOutput_encoded, lengthPayload_formula,
    List.length_replicate]
  exact (encode_ofCircuit _ _).symm

theorem output_decodes (clock : Binary) (q : QuantumInstance) :
    decodeInstance standardSignature (output (pack clock (encodeInstance q.val))) =
      some (repeatedInstance clock.length q).val := by
  rw [output_encoded, decode_encode_instance]

end
end AdditiveDichotomyRebuild.StandardRepeatedTrials
