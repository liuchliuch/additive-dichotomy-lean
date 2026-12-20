import AdditiveDichotomyRebuild.BinaryAlgebraicPauliSamplingProductLaw
import AdditiveDichotomyRebuild.BinaryAlgebraicBasisSamplingEncoding

/-! Actual physical expansion of each original endpoint bit into the three
fixed Bernoulli-parameter indices required for one Pauli label. -/
namespace AdditiveDichotomyRebuild.BinaryAlgebraicPauliSampling
open GateSemantics ComputationalBitModel CommonUnaryFrame NativeFrameTowerTransport Computability
open BinaryBlockDecoderMachine BinarySecondBlockDecoder BinaryFramedListFold
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)
open BinaryNaturalDivision (bitPolyTime_const)
open BinaryFiniteLocalPermutationCircuit (symbol frameConfiguration bitPolyTime_frameConfiguration
  frameConfiguration_formula tupleCode)
open BinaryAlgebraicBasisSampling (bitIndex bitIndex_symbol endpointBits
  bitPolyTime_endpointBits endpointBits_encoded)
open BinaryProductBernoulliSampler (indexStream)
noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

def indexWords (b : Bool) : Binary :=
  stream (List.ofFn (fun j : Fin 3 => encodeNat (tableIndex (bitIndex b) j).val))

theorem indexWords_length_le (b : Bool) : (indexWords b).length ≤ 64 := by
  cases b <;> decide

def indexUpdate (bits : Binary) : Binary :=
  firstPayload bits ++ indexWords ((secondPayload bits).headD false)

theorem bitPolyTime_indexUpdate : BitPolyTime indexUpdate := by
  have hg := (BinaryConditionalMachine.HeadTest.bitPolyTime_output (fun b => b.getD false)).comp
    bitPolyTime_secondPayload
  have hh := hg.cond (bitPolyTime_const (indexWords true)) (bitPolyTime_const (indexWords false))
  have he (bits : Binary) : indexWords ((secondPayload bits).head?.getD false) =
      (if (secondPayload bits).head?.getD false then indexWords true else indexWords false) := by
    cases (secondPayload bits).head?.getD false <;> rfl
  unfold indexUpdate
  have hhead (l : Binary) : l.headD false = l.head?.getD false := by cases l <;> rfl
  simpa only [Function.comp_def,hhead,he] using bitPolyTime_firstPayload.append hh

theorem indexUpdate_growth : LinearAccumulatorGrowth indexUpdate 64 := by
  intro acc item
  simp only [indexUpdate,firstPayload_pack,secondPayload_pack,List.length_append]
  have hh := indexWords_length_le (item.headD false)
  omega

def expandEndpoint (bits : Binary) : Binary :=
  foldStream indexUpdate (pack [] (frameConfiguration bits))

theorem bitPolyTime_expandEndpoint : BitPolyTime expandEndpoint := by
  unfold expandEndpoint
  simpa only [Function.comp_def,pack,binaryCodec,id_eq] using
    (bitPolyTime_foldStream_linear bitPolyTime_indexUpdate indexUpdate_growth (by decide)).comp
      ((bitPolyTime_const []).pair bitPolyTime_frameConfiguration)

theorem foldl_indexUpdate (bits : Binary) (acc : Binary) :
    (bits.map (fun b => [b])).foldl (fun acc item => indexUpdate (pack acc item)) acc =
      acc ++ (bits.map indexWords).flatten := by
  induction bits generalizing acc with
  | nil => simp
  | cons b bits ih =>
    rw [List.map_cons,List.foldl_cons]
    rw [show indexUpdate (pack acc [b]) = acc ++ indexWords b by simp [indexUpdate]]
    rw [ih]
    simp only [List.map_cons,List.flatten_cons,List.append_assoc]

theorem expandEndpoint_formula (bits : Binary) :
    expandEndpoint bits = (bits.map indexWords).flatten := by
  simp only [expandEndpoint,frameConfiguration_formula,foldStream_pack,foldl_indexUpdate,List.nil_append]

theorem stream_flatten (items : List (List Binary)) :
    stream items.flatten = (items.map stream).flatten := by
  induction items with
  | nil => rfl
  | cons item items ih =>
    simp only [List.flatten_cons,List.map_cons]
    have ha (a b : List Binary) : stream (a++b) = stream a ++ stream b := by
      simp only [stream,List.flatMap_append]
    rw [ha,ih]

theorem expandEndpoint_tupleCode (V : UnaryFrame) (hV : AlgebraicFrame V)
    {n : ℕ} (x : Bits n) :
    expandEndpoint (tupleCode x) = indexStream (probabilityTable V hV) (parameterIndices V hV x) := by
  rw [expandEndpoint_formula]
  simp only [tupleCode,List.map_ofFn,Function.comp_def,indexWords]
  unfold indexStream
  have he : List.ofFn (fun k : Fin (n*3) => encodeNat (parameterIndices V hV x k).val) =
      (List.ofFn (fun i : Fin n => List.ofFn (fun j : Fin 3 => encodeNat (tableIndex (x i) j).val))).flatten := by
    have hh := List.ofFn_mul (fun k : Fin (n*3) => encodeNat (parameterIndices V hV x k).val)
    convert hh using 1
    congr 1
    apply congrArg List.ofFn
    funext i
    apply congrArg List.ofFn
    funext j
    have hk (q : Fin (n*3)) (hq : q.val = i.val*3+j.val) : q = finProdFinEquiv (i,j) := by
      apply Fin.ext
      simp only [finProdFinEquiv,Equiv.coe_fn_mk]
      omega
    let q : Fin (n*3) := ⟨i.val*3+j.val,by
      have hi := i.isLt
      have hj := j.isLt
      omega⟩
    change encodeNat (tableIndex (x i) j).val = encodeNat (parameterIndices V hV x q).val
    rw [hk q rfl]
    simp only [parameterIndices,Equiv.symm_apply_apply]
  rw [he]
  simpa only [List.map_ofFn,Function.comp_def,bitIndex_symbol] using
    (stream_flatten (List.ofFn (fun i : Fin n =>
      List.ofFn (fun j : Fin 3 => encodeNat (tableIndex (x i) j).val)))).symm

def instanceIndexStream (side : Bool) (bits : Binary) : Binary := expandEndpoint (endpointBits side bits)

theorem bitPolyTime_instanceIndexStream (side : Bool) : BitPolyTime (instanceIndexStream side) :=
  by
    unfold instanceIndexStream
    simpa only [Function.comp_def] using bitPolyTime_expandEndpoint.comp (bitPolyTime_endpointBits side)

theorem instanceIndexStream_encoded (V : UnaryFrame) (hV : AlgebraicFrame V)
    {S : Signature} (side : Bool) (i : Instance S) :
    instanceIndexStream side (encodeInstance i) =
      indexStream (probabilityTable V hV) (parameterIndices V hV (if side then i.output else i.input)) := by
  rw [instanceIndexStream,endpointBits_encoded,expandEndpoint_tupleCode V hV]

end
end AdditiveDichotomyRebuild.BinaryAlgebraicPauliSampling
