import AdditiveDichotomyRebuild.BinaryTakeByLength

/-! Enumerate a physical endpoint word. Each output row contains a unary
index and the literal endpoint bit. The outer clock is just the source
word itself, so decoded widths never determine the runtime. -/
namespace AdditiveDichotomyRebuild.StandardEndpointCircuitMachine

open ComputationalBitModel BinaryBlockDecoderMachine BinarySecondBlockDecoder
open BinaryFramedListFold (stream stream_cons stream_nil)
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)
open BinaryNaturalDivision (bitPolyTime_const bitPolyTime_tail)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

private def rowState (index rest out : Binary) : Binary := pack index (pack rest out)
private def indexOf (b : Binary) : Binary := firstPayload b
private def restOf (b : Binary) : Binary := firstPayload (secondPayload b)
private def outOf (b : Binary) : Binary := secondPayload (secondPayload b)

@[simp] private theorem indexOf_state (i r a : Binary) : indexOf (rowState i r a) = i := by simp [indexOf,rowState]
@[simp] private theorem restOf_state (i r a : Binary) : restOf (rowState i r a) = r := by simp [restOf,rowState]
@[simp] private theorem outOf_state (i r a : Binary) : outOf (rowState i r a) = a := by simp [outOf,rowState]

theorem bitPolyTime_pack {f g : Binary → Binary} (hf : BitPolyTime f) (hg : BitPolyTime g) :
    BitPolyTime (fun b => pack (f b) (g b)) := by
  simpa only [pack,binaryCodec] using hf.pair hg

private theorem bitPolyTime_rowState {i r a : Binary → Binary} (hi : BitPolyTime i)
    (hr : BitPolyTime r) (ha : BitPolyTime a) :
    BitPolyTime (fun b => rowState (i b) (r b) (a b)) := bitPolyTime_pack hi (bitPolyTime_pack hr ha)

private theorem bitPolyTime_indexOf : BitPolyTime indexOf := bitPolyTime_firstPayload
private theorem bitPolyTime_restOf : BitPolyTime restOf := bitPolyTime_firstPayload.comp bitPolyTime_secondPayload
private theorem bitPolyTime_outOf : BitPolyTime outOf := bitPolyTime_secondPayload.comp bitPolyTime_secondPayload

private def indexStep (b : Binary) : Binary :=
  if restOf b = [] then rowState (indexOf b) [] (outOf b)
  else rowState (indexOf b ++ [true]) (restOf b).tail
    (outOf b ++ block (pack (indexOf b) (BinaryTakeByLength.headBit (restOf b))))

private theorem bitPolyTime_indexStep : BitPolyTime indexStep := by
  have hp := BinaryConditionalMachine.bitPolyTime_eq_nil.comp bitPolyTime_restOf
  have hnil := bitPolyTime_rowState bitPolyTime_indexOf (bitPolyTime_const []) bitPolyTime_outOf
  have hrow := BinaryCodecMachine.bitPolyTime_block.comp
    (bitPolyTime_pack bitPolyTime_indexOf (BinaryTakeByLength.bitPolyTime_headBit.comp bitPolyTime_restOf))
  have hcons := bitPolyTime_rowState (bitPolyTime_indexOf.append (bitPolyTime_const [true]))
    (bitPolyTime_tail.comp bitPolyTime_restOf) (bitPolyTime_outOf.append hrow)
  unfold indexStep
  simpa only [Function.comp_def] using hp.ite hnil hcons

private theorem rowState_length (i r a : Binary) :
    (rowState i r a).length = 2*i.length+4*r.length+4*a.length+6 := by
  simp only [rowState,pack,List.length_append,length_block]
  omega

private theorem indexStep_fields (b : Binary) :
    (indexOf (indexStep b)).length ≤ (indexOf b).length+1 ∧
      (restOf (indexStep b)).length ≤ (restOf b).length ∧
      (outOf (indexStep b)).length ≤ (outOf b).length+4*(indexOf b).length+9 := by
  unfold indexStep
  split_ifs <;> simp only [indexOf_state,restOf_state,outOf_state,List.length_nil,
    List.length_append,List.length_singleton,List.length_tail, length_block,
    pack,BinaryTakeByLength.headBit] <;> omega

private theorem indexStep_length (b : Binary) :
    (indexStep b).length =
      2*(indexOf (indexStep b)).length+4*(restOf (indexStep b)).length+
        4*(outOf (indexStep b)).length+6 := by
  unfold indexStep
  split_ifs <;> simp only [rowState_length,indexOf_state,restOf_state,outOf_state]

private theorem iterate_fields (b : Binary) (j : ℕ) :
    (indexOf (indexStep^[j] b)).length ≤ b.length+j ∧
      (restOf (indexStep^[j] b)).length ≤ b.length ∧
      (outOf (indexStep^[j] b)).length ≤ b.length+j*(4*(b.length+j)+9) := by
  induction j with
  | zero =>
    simp only [Function.iterate_zero_apply,Nat.add_zero,Nat.zero_mul]
    exact ⟨BinaryNaturalPower.firstPayload_length_le _,
      (BinaryNaturalPower.firstPayload_length_le _).trans (BinaryNaturalPower.secondPayload_length_le _),
      (BinaryNaturalPower.secondPayload_length_le _).trans (BinaryNaturalPower.secondPayload_length_le _)⟩
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    have h := indexStep_fields (indexStep^[j] b)
    exact ⟨by omega, h.2.1.trans ih.2.1, by nlinarith only [h.2.2,ih.2.2,ih.1]⟩

private theorem indexStep_size : PolynomialIntermediateSize indexStep (64*(Polynomial.X+1)^2) := by
  intro b count stage hs
  simp only [Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_pow,Polynomial.eval_ofNat,
    Polynomial.eval_X,Polynomial.eval_one]
  let L := b.length+count+1
  change (indexStep^[stage] b).length ≤ 64*L^2
  have hL : 1 ≤ L := by dsimp [L]; omega
  have hB : b.length ≤ L := by dsimp [L]; omega
  have hcharge : b.length+stage+1 ≤ L := by dsimp [L]; omega
  have hstage : stage ≤ L := by omega
  have hlsq : L ≤ L^2 := by nlinarith
  cases stage with
  | zero => simp; omega
  | succ stage =>
    have h := iterate_fields b (stage+1)
    have hmul : (stage+1)*(4*(b.length+(stage+1))+9) ≤ L*(4*L+5) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hlen := indexStep_length (indexStep^[stage] b)
    rw [← Function.iterate_succ_apply' (f := indexStep) stage b] at hlen
    rw [hlen]
    nlinarith only [h.1,h.2.1,h.2.2,hB,hcharge,hmul,hlsq,hL]

def indexedRows : ℕ → Binary → List Binary
  | _, [] => []
  | j, b::bits => pack (List.replicate j true) [b] :: indexedRows (j+1) bits

private theorem indexStep_state_cons (index out : Binary) (b : Bool) (bits : Binary) :
    indexStep (rowState index (b::bits) out) =
      rowState (index++[true]) bits (out++block (pack index [b])) := by
  simp [indexStep,BinaryTakeByLength.headBit]

private theorem iterate_indexStep (bits out : Binary) (j : ℕ) :
    (indexStep^[bits.length]) (rowState (List.replicate j true) bits out) =
      rowState (List.replicate (j+bits.length) true) [] (out++stream (indexedRows j bits)) := by
  induction bits generalizing j out with
  | nil => simp [indexedRows]
  | cons b bits ih =>
    rw [List.length_cons, Function.iterate_succ_apply,indexStep_state_cons]
    rw [show List.replicate j true ++ [true] = List.replicate (j+1) true by
      rw [List.replicate_add]; rfl]
    rw [ih]
    simp only [indexedRows,stream_cons,List.append_assoc]
    have h : j+1+bits.length = j+(bits.length+1) := by omega
    rw [h]

def indexedStream (bits : Binary) : Binary :=
  outOf (unaryIteration indexStep (pack (rowState [] bits []) bits))

theorem bitPolyTime_indexedStream : BitPolyTime indexedStream := by
  have hi := bitPolyTime_rowState (bitPolyTime_const []) bitPolyTime_id (bitPolyTime_const [])
  have h := bitPolyTime_outOf.comp
    ((bitPolyTime_indexStep.unaryIteration _ indexStep_size).comp (bitPolyTime_pack hi bitPolyTime_id))
  unfold indexedStream
  simpa only [Function.comp_def,id_eq] using h

theorem indexedStream_eq (bits : Binary) :
    indexedStream bits = stream (indexedRows 0 bits) := by
  simp only [indexedStream,unaryIteration,firstPayload_pack,secondPayload_pack]
  rw [show ([] : Binary) = List.replicate 0 true from rfl,iterate_indexStep]
  simp only [outOf_state,List.replicate_zero,List.nil_append]

theorem indexedRows_eq_ofFn (j : ℕ) (bits : Binary) :
    indexedRows j bits =
      List.ofFn (fun i : Fin bits.length =>
        pack (List.replicate (j+i.val) true) [bits[i.val]]) := by
  induction bits generalizing j with
  | nil => simp [indexedRows]
  | cons b bits ih =>
    rw [indexedRows,List.ofFn_succ]
    simp only [Fin.val_zero,Nat.add_zero,List.getElem_cons_zero]
    rw [ih]
    congr 1
    apply congrArg List.ofFn
    funext i
    simp only [Fin.val_succ,List.getElem_cons_succ]
    rw [show j+1+i.val = j+(i.val+1) by omega]

end
end AdditiveDichotomyRebuild.StandardEndpointCircuitMachine
