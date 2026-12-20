import AdditiveDichotomyRebuild.BinaryFiniteLocalPauliCircuit

/-! Physical two-bit Pauli labels are framed without decoding a width.
The iterator consumes at most two physical bits per clock tick and
stutters once exhausted. Framing and flattening are actual bit machines. -/
namespace AdditiveDichotomyRebuild.BinaryFiniteLocalPauliCircuit
open GateSemantics PauliSamplingCoordinates ComputationalBitModel
open BinaryBlockDecoderMachine BinarySecondBlockDecoder BinaryFramedListFold
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)
open BinaryNaturalDivision (bitPolyTime_const bitPolyTime_tail)
open BinaryFiniteLocalPermutationCircuit (flattenConfiguration bitPolyTime_flattenConfiguration
  flattenConfiguration_stream)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

def pairStep (bits : Binary) : Binary :=
  if secondPayload bits = [] then pack (firstPayload bits) []
  else pack (firstPayload bits ++ block ((secondPayload bits).take 2))
    (secondPayload bits).tail.tail

theorem bitPolyTime_pairStep : BitPolyTime pairStep := by
  have ht := BinaryTakeByLength.bitPolyTime_takeByLength.comp
    (bitPolyTime_secondPayload.pair (bitPolyTime_const [false,false]))
  change BitPolyTime (fun bits => BinaryTakeByLength.takeByLength (pack (secondPayload bits) [false,false])) at ht
  have hh : BitPolyTime (fun bits : Binary => (secondPayload bits).take 2) := by
    simpa only [BinaryTakeByLength.takeByLength_pack,List.length_cons,List.length_nil] using ht
  have hnil := bitPolyTime_firstPayload.pair (bitPolyTime_const [])
  have hcons := (bitPolyTime_firstPayload.append (BinaryCodecMachine.bitPolyTime_block.comp hh)).pair
    (bitPolyTime_tail.comp (bitPolyTime_tail.comp bitPolyTime_secondPayload))
  unfold pairStep
  simpa only [Function.comp_def,pack,binaryCodec] using
    (BinaryConditionalMachine.bitPolyTime_eq_nil.comp bitPolyTime_secondPayload).ite hnil hcons

theorem payload_pairStep (bits : Binary) :
    (firstPayload (pairStep bits)).length + (secondPayload (pairStep bits)).length ≤
      (firstPayload bits).length + (secondPayload bits).length + 5 := by
  have ht : ((secondPayload bits).take 2).length ≤ 2 := List.length_take_le _ _
  unfold pairStep
  split_ifs <;> simp only [firstPayload_pack,secondPayload_pack,List.length_nil,List.length_append,
    length_block,List.length_tail] <;> omega

theorem payload_pairIterate (bits : Binary) (c : ℕ) :
    (firstPayload (pairStep^[c] bits)).length + (secondPayload (pairStep^[c] bits)).length ≤
      (firstPayload bits).length + (secondPayload bits).length + 5*c := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [Function.iterate_succ_apply']
    have hs := payload_pairStep (pairStep^[c] bits)
    omega

theorem pairStep_length (bits : Binary) :
    (pairStep bits).length = 2*((firstPayload (pairStep bits)).length +
      (secondPayload (pairStep bits)).length)+2 := by
  unfold pairStep
  split_ifs <;> simp only [firstPayload_pack,secondPayload_pack]
    <;> simp only [pack,List.length_append,length_block] <;> omega

theorem pairStep_intermediateSize : PolynomialIntermediateSize pairStep (14*Polynomial.X+2) := by
  intro bits count stage hs
  have ha := BinaryNaturalPower.firstPayload_length_le bits
  have hb := BinaryNaturalPower.secondPayload_length_le bits
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_X]
  cases stage with
  | zero => simp; omega
  | succ stage =>
    rw [Function.iterate_succ_apply',pairStep_length]
    have hi := payload_pairIterate bits (stage+1)
    rw [Function.iterate_succ_apply'] at hi
    omega

def pairBlocks : Binary → List Binary
  | [] => []
  | [a] => [[a]]
  | a :: b :: rest => [a,b] :: pairBlocks rest

theorem pairStep_done (count : ℕ) (acc rest : Binary) (hlen : rest.length ≤ count) :
    pairStep^[count] (pack acc rest) = pack (acc ++ stream (pairBlocks rest)) [] := by
  induction count generalizing acc rest with
  | zero => have hr : rest=[] := List.length_eq_zero_iff.mp (by omega); subst rest; simp [pairBlocks]
  | succ count ih =>
    rw [Function.iterate_succ_apply]
    cases rest with
    | nil =>
      simpa only [pairStep,firstPayload_pack,secondPayload_pack,ite_true,pairBlocks,stream,List.flatMap_nil,List.append_nil] using ih acc [] (by simp)
    | cons a rest =>
      cases rest with
      | nil =>
        simp only [pairStep,firstPayload_pack,secondPayload_pack,reduceCtorEq,ite_false,
          List.take_succ_cons,List.take_nil,List.tail_cons,List.tail_nil]
        rw [ih _ [] (by simp)]
        simp [pairBlocks,stream_cons]
      | cons b rest =>
        simp only [pairStep,firstPayload_pack,secondPayload_pack,reduceCtorEq,ite_false,
          List.take_succ_cons,List.take_zero,List.tail_cons]
        rw [ih _ rest (by simpa using (show rest.length ≤ count by simp only [List.length_cons] at hlen; omega))]
        simp [pairBlocks,stream_cons,List.append_assoc]

def frameConfiguration (bits : Binary) : Binary :=
  firstPayload (unaryIteration pairStep
    (pack (pack [] bits) (BinaryUnaryLengthMachine.lengthClock bits)))

theorem bitPolyTime_frameConfiguration : BitPolyTime frameConfiguration := by
  have hi := ((bitPolyTime_const []).pair bitPolyTime_id).pair
    BinaryUnaryLengthMachine.bitPolyTime_lengthClock
  unfold frameConfiguration
  simpa only [Function.comp_def,pack,binaryCodec,id_eq] using bitPolyTime_firstPayload.comp
    ((bitPolyTime_pairStep.unaryIteration _ pairStep_intermediateSize).comp hi)

theorem frameConfiguration_formula (bits : Binary) :
    frameConfiguration bits = stream (pairBlocks bits) := by
  simp only [frameConfiguration,unaryIteration,firstPayload_pack,secondPayload_pack,
    BinaryUnaryLengthMachine.lengthClock_length,pairStep_done _ _ _ le_rfl,List.nil_append]

theorem pairBlocks_flatten_map (items : List (Fin 4)) :
    pairBlocks (items.map localCode).flatten = items.map localCode := by
  induction items with
  | nil => rfl
  | cons j items ih =>
    simp only [List.map_cons,List.flatten_cons,localCode,List.cons_append,List.nil_append,pairBlocks]
    exact congrArg (List.cons (localCode j)) ih

theorem frameConfiguration_tupleCode {n : ℕ} (v : Label n) :
    frameConfiguration (tupleCode v) = arrayCode v := by
  rw [frameConfiguration_formula]
  have hh := pairBlocks_flatten_map (List.ofFn v)
  simpa only [List.map_ofFn,Function.comp_def,tupleCode,arrayCode] using congrArg stream hh

theorem flattenConfiguration_arrayCode {n : ℕ} (v : Label n) :
    flattenConfiguration (arrayCode v) = tupleCode v := by
  rw [arrayCode,flattenConfiguration_stream]
  rfl

def bitOutput (G : GateLibrary)
    (π : (g : Fin G.size) → Equiv.Perm (Label (G.arity g)))
    (backwards : Bool) (bits : Binary) : Binary :=
  flattenConfiguration (output G π backwards
    (circuitRequest (firstPayload bits) (frameConfiguration (secondPayload bits))))

theorem bitPolyTime_bitOutput (G : GateLibrary)
    (π : (g : Fin G.size) → Equiv.Perm (Label (G.arity g))) (backwards : Bool) :
    BitPolyTime (bitOutput G π backwards) := by
  have hi := bitPolyTime_firstPayload.pair
    (bitPolyTime_frameConfiguration.comp bitPolyTime_secondPayload)
  unfold bitOutput circuitRequest
  simpa only [Function.comp_def,pack,binaryCodec] using bitPolyTime_flattenConfiguration.comp
    ((bitPolyTime_output G π backwards).comp hi)

theorem bitOutput_forward_encoded (G : GateLibrary)
    (π : (g : Fin G.size) → Equiv.Perm (Label (G.arity g)))
    (i : Instance (nativeSignature G)) (v : Label i.width) :
    bitOutput G π false (circuitRequest (encodeInstance i) (tupleCode v)) =
      tupleCode (propagate π i.circuit v) := by
  simp only [bitOutput,circuitRequest,firstPayload_pack,secondPayload_pack,frameConfiguration_tupleCode]
  change flattenConfiguration (output G π false (circuitRequest (encodeInstance i) (arrayCode v))) = _
  rw [output_forward_encoded,flattenConfiguration_arrayCode]

theorem bitOutput_reverse_encoded (G : GateLibrary)
    (π : (g : Fin G.size) → Equiv.Perm (Label (G.arity g)))
    (i : Instance (nativeSignature G)) (v : Label i.width) :
    bitOutput G π true (circuitRequest (encodeInstance i) (tupleCode v)) =
      tupleCode (propagate (fun g => (π g).symm) i.circuit.reverse v) := by
  simp only [bitOutput,circuitRequest,firstPayload_pack,secondPayload_pack,frameConfiguration_tupleCode]
  change flattenConfiguration (output G π true (circuitRequest (encodeInstance i) (arrayCode v))) = _
  rw [output_reverse_encoded,flattenConfiguration_arrayCode]

end
end AdditiveDichotomyRebuild.BinaryFiniteLocalPauliCircuit
