import AdditiveDichotomyRebuild.BinaryFramedListFold
import AdditiveDichotomyRebuild.BinaryNativeApplicationParserBlocks

/-! Actual framed mapping with a retained variable context. Every item
receives its own physical copy of that context. The loop is charged to the
input stream, and the polynomial size proof accounts for the copies rather
than treating a list-register map as an instruction. -/
namespace AdditiveDichotomyRebuild.BinaryProductEndpoint.ContextMap

open ComputationalBitModel BinaryBlockDecoderMachine BinarySecondBlockDecoder
open BitMachineComposition
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)
open BinaryNaturalDivision (bitPolyTime_const)
open BinaryFramedListFold (stream)
noncomputable section

def state (context accumulator remaining : Binary) : Binary := pack context (pack accumulator remaining)
def context (bits : Binary) : Binary := firstPayload bits
def accumulator (bits : Binary) : Binary := firstPayload (secondPayload bits)
def remaining (bits : Binary) : Binary := secondPayload (secondPayload bits)

@[simp] theorem context_state (c a r : Binary) : context (state c a r) = c := by simp [context,state]
@[simp] theorem accumulator_state (c a r : Binary) : accumulator (state c a r) = a := by simp [accumulator,state]
@[simp] theorem remaining_state (c a r : Binary) : remaining (state c a r) = r := by simp [remaining,state]

theorem state_length (c a r : Binary) :
    (state c a r).length = 2*c.length+4*a.length+4*r.length+6 := by
  simp only [state, pack, List.length_append, length_block]
  omega

theorem fields_length (bits : Binary) :
    (context bits).length ≤ bits.length ∧ (accumulator bits).length ≤ bits.length ∧
      (remaining bits).length ≤ bits.length :=
  ⟨BinaryNaturalPower.firstPayload_length_le bits,
    (BinaryNaturalPower.firstPayload_length_le _).trans (BinaryNaturalPower.secondPayload_length_le bits),
    (BinaryNaturalPower.secondPayload_length_le _).trans (BinaryNaturalPower.secondPayload_length_le bits)⟩

theorem bitPolyTime_context : BitPolyTime context := bitPolyTime_firstPayload
theorem bitPolyTime_accumulator : BitPolyTime accumulator := bitPolyTime_firstPayload.comp bitPolyTime_secondPayload
theorem bitPolyTime_remaining : BitPolyTime remaining := bitPolyTime_secondPayload.comp bitPolyTime_secondPayload

theorem bitPolyTime_state {c a r : Binary → Binary} (hc : BitPolyTime c) (ha : BitPolyTime a)
    (hr : BitPolyTime r) : BitPolyTime (fun bits => state (c bits) (a bits) (r bits)) := by
  simpa only [state,pack,binaryCodec] using hc.pair (ha.pair hr)

def step (f : Binary → Binary) (bits : Binary) : Binary :=
  if remaining bits = [] then state (context bits) (accumulator bits) [] else
    state (context bits)
      (accumulator bits ++ block (f (pack (context bits) (firstPayload (remaining bits)))))
      (afterFirstBlock (remaining bits))

theorem bitPolyTime_step {f : Binary → Binary} (hf : BitPolyTime f) : BitPolyTime (step f) := by
  have hp := BinaryConditionalMachine.bitPolyTime_eq_nil.comp bitPolyTime_remaining
  have hh := bitPolyTime_state bitPolyTime_context bitPolyTime_accumulator (bitPolyTime_const [])
  have hu := hf.comp (bitPolyTime_context.pair (bitPolyTime_firstPayload.comp bitPolyTime_remaining))
  have hn := bitPolyTime_state bitPolyTime_context
    (bitPolyTime_accumulator.append (BinaryCodecMachine.bitPolyTime_block.comp hu))
    (bitPolyTime_afterFirstBlock.comp bitPolyTime_remaining)
  unfold step
  simpa only [Function.comp_def,pack,binaryCodec] using hp.ite hh hn

theorem context_step (f : Binary → Binary) (bits : Binary) :
    context (step f bits) = context bits := by unfold step; split_ifs <;> simp only [context_state]

theorem remaining_step_length (f : Binary → Binary) (bits : Binary) :
    (remaining (step f bits)).length ≤ (remaining bits).length := by
  unfold step
  split_ifs <;> simp only [remaining_state, List.length_nil]
  · omega
  · exact BinaryNaturalPower.afterFirstBlock_length_le _

theorem accumulator_step_length (f : Binary → Binary) (p : Polynomial ℕ)
    (hf : ∀ bits, (f bits).length ≤ p.eval bits.length) (bits : Binary) (L : ℕ)
    (hc : (context bits).length ≤ L) (hr : (remaining bits).length ≤ L) :
    (accumulator (step f bits)).length ≤
      (accumulator bits).length + (2*p.eval (4*L+2)+1) := by
  unfold step
  split_ifs <;> simp only [accumulator_state]
  · omega
  · have hi := BinaryNaturalPower.firstPayload_length_le (remaining bits)
    have hlen : (pack (context bits) (firstPayload (remaining bits))).length ≤ 4*L+2 := by
      simp only [pack,List.length_append,length_block]
      omega
    have hbound := (hf (pack (context bits) (firstPayload (remaining bits)))).trans
      (natPolynomial_eval_mono p hlen)
    dsimp only at hbound
    simp only [List.length_append,length_block]
    omega

theorem iterate_fields (f : Binary → Binary) (p : Polynomial ℕ)
    (hf : ∀ bits, (f bits).length ≤ p.eval bits.length) (bits : Binary) (j : ℕ) :
    context ((step f)^[j] bits) = context bits ∧
      (remaining ((step f)^[j] bits)).length ≤ (remaining bits).length ∧
      (accumulator ((step f)^[j] bits)).length ≤
        (accumulator bits).length + j*(2*p.eval (4*bits.length+2)+1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hi := fields_length bits
    have hs := accumulator_step_length f p hf ((step f)^[j] bits) bits.length
      (by rw [ih.1]; exact hi.1) (ih.2.1.trans hi.2.2)
    rw [Function.iterate_succ_apply']
    refine ⟨(context_step f _).trans ih.1, (remaining_step_length f _).trans ih.2.1, ?_⟩
    nlinarith [ih.2.2]

theorem step_length (f : Binary → Binary) (bits : Binary) :
    (step f bits).length = 2*(context (step f bits)).length +
      4*(accumulator (step f bits)).length+4*(remaining (step f bits)).length+6 := by
  unfold step
  split_ifs <;> simp only [state_length,context_state,accumulator_state,remaining_state]

theorem iterate_length (f : Binary → Binary) (p : Polynomial ℕ)
    (hf : ∀ bits, (f bits).length ≤ p.eval bits.length) (bits : Binary) (j : ℕ) :
    ((step f)^[j] bits).length ≤
      10*bits.length+4*j*(2*p.eval (4*bits.length+2)+1)+6 := by
  cases j with
  | zero => simp; omega
  | succ j =>
    have h := iterate_fields f p hf bits (j+1)
    have hi := fields_length bits
    rw [Function.iterate_succ_apply',step_length]
    rw [Function.iterate_succ_apply'] at h
    rw [h.1]
    nlinarith [h.2.1,h.2.2,hi.1,hi.2.1,hi.2.2]

def sizePolynomial (p : Polynomial ℕ) : Polynomial ℕ :=
  10*Polynomial.X + 4*Polynomial.X*(2*p.comp (4*Polynomial.X+2)+1)+6

theorem intermediateSize (f : Binary → Binary) (p : Polynomial ℕ)
    (hf : ∀ bits, (f bits).length ≤ p.eval bits.length) :
    PolynomialIntermediateSize (step f) (sizePolynomial p) := by
  intro bits count j hj
  have h := iterate_length f p hf bits j
  have hp := natPolynomial_eval_mono p (show 4*bits.length+2 ≤ 4*(bits.length+count)+2 by omega)
  simp only [sizePolynomial,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_comp,
    Polynomial.eval_X,Polynomial.eval_ofNat,Polynomial.eval_one]
  nlinarith

theorem bitPolyTime_iterate {f : Binary → Binary} (hf : BitPolyTime f) :
    BitPolyTime (unaryIteration (step f)) := by
  obtain ⟨p,hp⟩ := hf.output_length_bound
  exact (bitPolyTime_step hf).unaryIteration (sizePolynomial p) (intermediateSize f p hp)

/-- Input `pack context stream`; output is the framed mapped stream. -/
def output (f : Binary → Binary) (bits : Binary) : Binary :=
  accumulator (unaryIteration (step f)
    (pack (state (firstPayload bits) [] (secondPayload bits))
      (BinaryUnaryLengthMachine.lengthClock (secondPayload bits))))

theorem bitPolyTime_output {f : Binary → Binary} (hf : BitPolyTime f) : BitPolyTime (output f) := by
  have hi := bitPolyTime_state bitPolyTime_firstPayload (bitPolyTime_const []) bitPolyTime_secondPayload
  have hc := BinaryUnaryLengthMachine.bitPolyTime_lengthClock.comp bitPolyTime_secondPayload
  unfold output
  simpa only [Function.comp_def,pack,binaryCodec] using
    bitPolyTime_accumulator.comp ((bitPolyTime_iterate hf).comp (hi.pair hc))

theorem step_state_nil (f : Binary → Binary) (c a : Binary) :
    step f (state c a []) = state c a [] := by simp [step]

theorem step_state_cons (f : Binary → Binary) (c a item : Binary) (items : List Binary) :
    step f (state c a (stream (item::items))) =
      state c (a ++ block (f (pack c item))) (stream items) := by
  have hn : block item ++ stream items ≠ [] := by
    intro h; have hl := congrArg List.length h
    simp only [List.length_append,length_block,List.length_nil] at hl; omega
  simp only [step,remaining_state,context_state,accumulator_state,
    BinaryFramedListFold.stream_cons,hn,ite_false,firstPayload_block_append,afterFirstBlock_block_append]

theorem iterate_done (f : Binary → Binary) (c a : Binary) (items : List Binary)
    (count : ℕ) (hcount : items.length ≤ count) :
    (step f)^[count] (state c a (stream items)) =
      state c (a ++ stream (items.map (fun item => f (pack c item)))) [] := by
  induction count generalizing items a with
  | zero =>
    have hi : items = [] := by cases items <;> simp_all
    subst items
    simp [stream]
  | succ count ih =>
    rw [Function.iterate_succ_apply]
    cases items with
    | nil =>
      rw [BinaryFramedListFold.stream_nil,step_state_nil]
      simpa using ih a [] (by simp)
    | cons item items =>
      rw [step_state_cons,ih _ items (by simpa using Nat.le_of_succ_le_succ hcount)]
      simp only [List.map_cons,BinaryFramedListFold.stream_cons,List.append_assoc]

theorem output_pack (f : Binary → Binary) (c : Binary) (items : List Binary) :
    output f (pack c (stream items)) = stream (items.map (fun item => f (pack c item))) := by
  simp only [output,firstPayload_pack,secondPayload_pack,unaryIteration,
    BinaryUnaryLengthMachine.lengthClock_length]
  rw [iterate_done f c [] items _ (BinaryFramedListFold.length_le_stream_length items)]
  simp only [accumulator_state,List.nil_append]

end
end AdditiveDichotomyRebuild.BinaryProductEndpoint.ContextMap
