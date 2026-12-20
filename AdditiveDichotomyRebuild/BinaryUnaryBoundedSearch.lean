import AdditiveDichotomyRebuild.BinaryConditionalMachine
import AdditiveDichotomyRebuild.BinaryUnaryLengthMachine

/-! A finite bit-machine bounded search. Each physically present clock bit
checks one positive unary candidate. The final answer is the last accepted
candidate, or the empty word if none was accepted. No natural decoded from
an input is used as an uncharged iteration count. -/
namespace AdditiveDichotomyRebuild.BinaryUnaryBoundedSearch

open ComputationalBitModel BinaryBlockDecoderMachine BinarySecondBlockDecoder
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)
open BinaryNaturalDivision (bitPolyTime_const)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

def state (parameters counter answer : Binary) : Binary := pack parameters (pack counter answer)
def parameters (bits : Binary) : Binary := firstPayload bits
def counter (bits : Binary) : Binary := firstPayload (secondPayload bits)
def answer (bits : Binary) : Binary := secondPayload (secondPayload bits)

@[simp] theorem parameters_state (p c a : Binary) : parameters (state p c a) = p := by simp [parameters,state]
@[simp] theorem counter_state (p c a : Binary) : counter (state p c a) = c := by simp [counter,state]
@[simp] theorem answer_state (p c a : Binary) : answer (state p c a) = a := by simp [answer,state]

def query (bits : Binary) : Binary := pack (parameters bits) (counter bits)
def step (accept : Binary → Bool) (bits : Binary) : Binary :=
  state (parameters bits) (counter bits ++ [true])
    (if accept (query bits) then counter bits else answer bits)

theorem bitPolyTime_parameters : BitPolyTime parameters := bitPolyTime_firstPayload
theorem bitPolyTime_counter : BitPolyTime counter := bitPolyTime_firstPayload.comp bitPolyTime_secondPayload
theorem bitPolyTime_answer : BitPolyTime answer := bitPolyTime_secondPayload.comp bitPolyTime_secondPayload
theorem bitPolyTime_query : BitPolyTime query := bitPolyTime_parameters.pair bitPolyTime_counter

theorem bitPolyTime_step (accept : Binary → Bool)
    (ha : BitPolyTime (fun bits => [accept bits])) : BitPolyTime (step accept) := by
  have hp : BitPolyTime (fun bits => [accept (query bits)]) := by
    simpa only [Function.comp_def] using ha.comp bitPolyTime_query
  have hc := bitPolyTime_counter.append (bitPolyTime_const [true])
  have hs := bitPolyTime_parameters.pair (hc.pair (hp.cond bitPolyTime_counter bitPolyTime_answer))
  unfold step state
  simpa only [pack,binaryCodec] using hs

def selected (accept : Binary → Bool) (p : Binary) : ℕ → Binary
  | 0 => []
  | k+1 => if accept (pack p (List.replicate (k+1) true)) then
      List.replicate (k+1) true else selected accept p k

theorem selected_length_le (accept : Binary → Bool) (p : Binary) (k : ℕ) :
    (selected accept p k).length ≤ k := by
  induction k with
  | zero => simp [selected]
  | succ k ih =>
    simp only [selected]
    split
    · simp
    · exact ih.trans (Nat.le_succ k)

theorem selected_nonempty_accepted (accept : Binary → Bool) (p : Binary) (k : ℕ) :
    selected accept p k ≠ [] → accept (pack p (selected accept p k)) = true := by
  induction k with
  | zero => simp [selected]
  | succ k ih =>
    simp only [selected]
    split
    · intro _; assumption
    · exact ih

theorem selected_empty_iff (accept : Binary → Bool) (p : Binary) (k : ℕ) :
    selected accept p k = [] ↔
      ∀ q : ℕ, 0 < q → q ≤ k → accept (pack p (List.replicate q true)) = false := by
  induction k with
  | zero =>
    constructor
    · intro _ q hq hq0; omega
    · intro _; rfl
  | succ k ih =>
    by_cases h : accept (pack p (List.replicate (k+1) true)) = true
    · simp only [selected,h,ite_true]
      constructor
      · intro he; have := congrArg List.length he; simp at this
      · intro hall; have hh := hall (k+1) (by omega) (by omega); simp [h] at hh
    · have hf : accept (pack p (List.replicate (k+1) true)) = false := by
        cases he : accept (pack p (List.replicate (k+1) true)) <;> simp_all
      simp only [selected,hf,Bool.false_eq_true,ite_false,ih]
      constructor
      · intro hall q hq hqk
        by_cases hq' : q ≤ k
        · exact hall q hq hq'
        · have he : q = k+1 := by omega
          simpa only [he] using hf
      · intro hall q hq hqk; exact hall q hq (by omega)

theorem step_state (accept : Binary → Bool) (p c a : Binary) :
    step accept (state p c a) = state p (c ++ [true])
      (if accept (pack p c) then c else a) := by
  simp only [step,query,parameters_state,counter_state,answer_state]

theorem iterate_initial (accept : Binary → Bool) (p : Binary) (k : ℕ) :
    (step accept)^[k] (state p [true] []) =
      state p (List.replicate (k+1) true) (selected accept p k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',ih,step_state]
    simp only [selected,List.replicate_succ',List.replicate_one]

theorem iterate_fields_bound (accept : Binary → Bool) (bits : Binary) (k : ℕ) :
    (parameters ((step accept)^[k] bits)).length ≤ bits.length ∧
    (counter ((step accept)^[k] bits)).length ≤ bits.length+k ∧
    (answer ((step accept)^[k] bits)).length ≤ bits.length+k := by
  induction k with
  | zero =>
    simp only [Function.iterate_zero_apply,Nat.add_zero]
    exact ⟨BinaryNaturalPower.firstPayload_length_le _,
      (BinaryNaturalPower.firstPayload_length_le _).trans (BinaryNaturalPower.secondPayload_length_le _),
      (BinaryNaturalPower.secondPayload_length_le _).trans (BinaryNaturalPower.secondPayload_length_le _)⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    simp only [step,parameters_state,counter_state,answer_state,List.length_append,List.length_singleton]
    refine ⟨ih.1,by omega,?_⟩
    split <;> omega

theorem state_length (p c a : Binary) :
    (state p c a).length = 2*p.length+4*c.length+4*a.length+6 := by
  simp only [state,pack,List.length_append,length_block]
  omega

noncomputable def sizePolynomial : Polynomial ℕ := Polynomial.C 24 * Polynomial.X

theorem intermediateSize (accept : Binary → Bool) :
    PolynomialIntermediateSize (step accept) sizePolynomial := by
  intro bits count stage hs
  simp only [sizePolynomial,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
  cases stage with
  | zero => simp; omega
  | succ k =>
    rw [Function.iterate_succ_apply']
    have hb := iterate_fields_bound accept bits k
    simp only [step,state_length,List.length_append,List.length_singleton]
    split <;> omega

/-- Input is `pack parameters physicalBoundClock`. The output is a positive
unary accepted index, or empty if no candidate among 1..clock.length passed. -/
def output (accept : Binary → Bool) (bits : Binary) : Binary :=
  answer (unaryIteration (step accept)
    (pack (state (firstPayload bits) [true] []) (secondPayload bits)))

theorem bitPolyTime_output (accept : Binary → Bool)
    (ha : BitPolyTime (fun bits => [accept bits])) : BitPolyTime (output accept) := by
  have hi : BitPolyTime (fun bits =>
      pack (state (firstPayload bits) [true] []) (secondPayload bits)) := by
    simpa only [state,pack,binaryCodec] using
      (bitPolyTime_firstPayload.pair ((bitPolyTime_const [true]).pair (bitPolyTime_const []))).pair
        bitPolyTime_secondPayload
  have hl := (bitPolyTime_step accept ha).unaryIteration sizePolynomial (intermediateSize accept)
  unfold output
  simpa only [Function.comp_def] using bitPolyTime_answer.comp (hl.comp hi)

theorem output_formula (accept : Binary → Bool) (p clock : Binary) :
    output accept (pack p clock) = selected accept p clock.length := by
  simp only [output,firstPayload_pack,secondPayload_pack,unaryIteration,iterate_initial,answer_state]

theorem output_correct (accept : Binary → Bool) (p clock : Binary)
    (hex : ∃ q : ℕ, 0 < q ∧ q ≤ clock.length ∧ accept (pack p (List.replicate q true)) = true) :
    0 < (output accept (pack p clock)).length ∧
    (output accept (pack p clock)).length ≤ clock.length ∧
    accept (pack p (output accept (pack p clock))) = true := by
  rw [output_formula]
  have hn : selected accept p clock.length ≠ [] := by
    intro he
    obtain ⟨q,hq,hqb,hqa⟩ := hex
    have hf := (selected_empty_iff accept p clock.length).mp he q hq hqb
    simp [hqa] at hf
  exact ⟨Nat.pos_of_ne_zero (fun h => hn (List.length_eq_zero_iff.mp h)),selected_length_le _ _ _,selected_nonempty_accepted _ _ _ hn⟩

end AdditiveDichotomyRebuild.BinaryUnaryBoundedSearch
