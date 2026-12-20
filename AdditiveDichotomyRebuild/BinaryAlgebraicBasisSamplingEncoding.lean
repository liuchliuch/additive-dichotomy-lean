import AdditiveDichotomyRebuild.BinaryAlgebraicBasisSamplingTable

/-! Physical-bit preprocessing of the original input and output endpoint
words into the fixed table's escaped natural-index stream. -/
namespace AdditiveDichotomyRebuild.BinaryAlgebraicBasisSampling
open GateSemantics ComputationalBitModel Computability CommonUnaryFrame
open NativeFrameTowerTransport BinaryProductBernoulliSampler
open BinaryFiniteLocalPermutationCircuit
open BinaryBlockDecoderMachine BinarySecondBlockDecoder BinaryFramedListFold
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)
open BinaryNaturalDivision (bitPolyTime_const)
noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

def basisIndexStream (bits : Binary) : Binary :=
  BinaryFramedArray.accumulator (unaryIteration BinaryProductStateInitialization.mapStep
    (pack (BinaryFramedArray.state (encodeNat 0) (encodeNat 1) [] bits)
      (BinaryUnaryLengthMachine.lengthClock bits)))

theorem bitPolyTime_basisIndexStream : BitPolyTime basisIndexStream := by
  have hs := BinaryFramedArray.bitPolyTime_state
    (bitPolyTime_const (encodeNat 0)) (bitPolyTime_const (encodeNat 1))
    (bitPolyTime_const []) bitPolyTime_id
  have hi := hs.pair BinaryUnaryLengthMachine.bitPolyTime_lengthClock
  unfold basisIndexStream
  simpa only [Function.comp_def,pack,binaryCodec,id_eq] using
    BinaryFramedArray.bitPolyTime_accumulator.comp
      (BinaryProductStateInitialization.bitPolyTime_mapLoop.comp hi)

theorem basisIndexStream_formula (bits : Binary) :
    basisIndexStream bits = stream (bits.map (fun b => encodeNat (bitIndex b).val)) := by
  simp only [basisIndexStream,unaryIteration,firstPayload_pack,secondPayload_pack,
    BinaryUnaryLengthMachine.lengthClock_length,
    BinaryProductStateInitialization.mapLoop_done _ _ _ _ _ le_rfl,
    BinaryFramedArray.accumulator_state,List.nil_append,
    BinaryProductStateInitialization.mapped,stream,List.flatMap_map]
  congr 1
  funext b
  cases b <;> rfl

theorem basisIndexStream_tupleCode (V : UnaryFrame) (hV : AlgebraicFrame V)
    {n : ℕ} (x : Bits n) :
    basisIndexStream (tupleCode x) = indexStream (basisTable V hV) (basisIndices V hV x) := by
  simp only [basisIndexStream_formula,tupleCode,List.map_ofFn,Function.comp_def,
    bitIndex_symbol,indexStream,basisIndices]

theorem tupleCode_output {S : Signature} (i : Instance S) :
    tupleCode i.output = i.val.2.2.1 := by
  apply List.ext_getElem
  · simpa only [tupleCode,List.length_ofFn,Instance.width] using i.property.2.1.symm
  · intro j hj hj'
    simp only [tupleCode,List.getElem_ofFn,Instance.output]
    exact symbol_ofBoolean _

/-- Both endpoint selectors are compositions of the actual block decoders. -/
def endpointBits (outputSide : Bool) (bits : Binary) : Binary :=
  if outputSide then firstPayload (afterFirstBlock (afterFirstBlock bits))
  else secondPayload bits

theorem bitPolyTime_endpointBits (outputSide : Bool) : BitPolyTime (endpointBits outputSide) := by
  cases outputSide
  · exact bitPolyTime_secondPayload
  · exact bitPolyTime_firstPayload.comp
      (bitPolyTime_afterFirstBlock.comp bitPolyTime_afterFirstBlock)

theorem endpointBits_encoded {S : Signature} (outputSide : Bool) (i : Instance S) :
    endpointBits outputSide (encodeInstance i) =
      tupleCode (if outputSide then i.output else i.input) := by
  cases outputSide
  · simp only [Bool.false_eq_true,ite_false]
    rw [tupleCode_input]
    simp only [endpointBits,Bool.false_eq_true,ite_false,encodeInstance,rawCodec,
      Codec.pair,natCodec,binaryCodec,secondPayload,afterFirstBlock_block_append,
      firstPayload_block_append]
  · simp only [ite_true]
    rw [tupleCode_output]
    simp only [endpointBits,ite_true,encodeInstance,rawCodec,Codec.pair,natCodec,
      binaryCodec,afterFirstBlock_block_append,firstPayload_block_append]

def instanceIndexStream (outputSide : Bool) (bits : Binary) : Binary :=
  basisIndexStream (endpointBits outputSide bits)

theorem bitPolyTime_instanceIndexStream (outputSide : Bool) :
    BitPolyTime (instanceIndexStream outputSide) :=
  bitPolyTime_basisIndexStream.comp (bitPolyTime_endpointBits outputSide)

/-- The actual original-instance parser produces exactly the table indices
of its checked input or output basis configuration. -/
theorem instanceIndexStream_encoded (V : UnaryFrame) (hV : AlgebraicFrame V)
    {S : Signature} (outputSide : Bool) (i : Instance S) :
    instanceIndexStream outputSide (encodeInstance i) =
      indexStream (basisTable V hV)
        (basisIndices V hV (if outputSide then i.output else i.input)) := by
  rw [instanceIndexStream,endpointBits_encoded,basisIndexStream_tupleCode V hV]

end
end AdditiveDichotomyRebuild.BinaryAlgebraicBasisSampling
