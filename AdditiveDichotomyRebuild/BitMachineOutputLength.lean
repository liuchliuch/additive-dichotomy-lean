import AdditiveDichotomyRebuild.ComputationalBitModel

/-!
# Output length from the actual finite stack-machine semantics

A fixed label contains finitely many push statements. Branches take the
maximum of their two budgets. The finite maximum over all labels gives a
constant bound on growth of every stack during one TM2 label step.
Iterating this estimate proves output length bounds from actual executions;
no length or complexity oracle is assumed.
-/
namespace AdditiveDichotomyRebuild.BitMachineOutputLength

open ComputationalBitModel Turing

local instance labelFintype (tm : FinTM2) : Fintype tm.Λ := tm.ΛFin

/-- Maximum number of pushes executed within one finite statement. -/
def pushCount {K : Type*} {Γ : K → Type*} {Λ σ : Type*} :
    TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ next => pushCount next + 1
  | .peek _ _ next => pushCount next
  | .pop _ _ next => pushCount next
  | .load _ next => pushCount next
  | .branch _ left right => max (pushCount left) (pushCount right)
  | .goto _ => 0
  | .halt => 0

/-- Every output stack is bounded, including tapes which differ from the
one just updated. There is no restriction on the contents or alphabet. -/
theorem stepAux_stack_length {K : Type*} [DecidableEq K] {Γ : K → Type*}
    {Λ σ : Type*} (q : TM2.Stmt Γ Λ σ) (state : σ) (tapes : ∀ k, List (Γ k))
    (bound : ℕ) (hs : ∀ k, (tapes k).length ≤ bound) :
    ∀ k, ((TM2.stepAux q state tapes).stk k).length ≤ bound + pushCount q := by
  induction q generalizing state tapes bound with
  | push j f next ih =>
    have hupdate : ∀ k, (Function.update tapes j (f state :: tapes j) k).length ≤ bound + 1 := by
      intro k
      by_cases hk : k = j
      · subst k
        simp only [Function.update_self, List.length_cons]
        exact Nat.add_le_add_right (hs j) 1
      · rw [Function.update_of_ne hk]
        exact (hs k).trans (Nat.le_succ bound)
    intro k
    have h := ih state _ (bound + 1) hupdate k
    simpa only [TM2.stepAux, pushCount, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
  | peek j f next ih => exact ih _ _ bound hs
  | pop j f next ih =>
    have hupdate : ∀ k, (Function.update tapes j (tapes j).tail k).length ≤ bound := by
      intro k
      by_cases hk : k = j
      · subst k
        simp only [Function.update_self]
        simpa only [List.length_tail] using (Nat.sub_le (tapes j).length 1).trans (hs j)
      · rw [Function.update_of_ne hk]
        exact hs k
    exact ih _ _ bound hupdate
  | load f next ih => exact ih _ _ bound hs
  | branch f left right ihl ihr =>
    intro k
    cases hf : f state
    · simpa only [TM2.stepAux, hf, Bool.false_eq_true, Bool.cond_false, pushCount] using
        (ihr state tapes bound hs k).trans
          (Nat.add_le_add_left (Nat.le_max_right (pushCount left) (pushCount right)) bound)
    · simpa only [TM2.stepAux, hf, Bool.cond_true, pushCount] using
        (ihl state tapes bound hs k).trans
          (Nat.add_le_add_left (Nat.le_max_left (pushCount left) (pushCount right)) bound)
  | goto f => simpa only [TM2.stepAux, pushCount, Nat.add_zero] using hs
  | halt => simpa only [TM2.stepAux, pushCount, Nat.add_zero] using hs

/-- Maximum finite statement budget over all labels of the fixed machine. -/
def labelBudget (tm : FinTM2) : ℕ :=
  Finset.univ.sup fun label => pushCount (tm.m label)

theorem pushCount_le_labelBudget (tm : FinTM2) (label : tm.Λ) :
    pushCount (tm.m label) ≤ labelBudget tm :=
  Finset.le_sup (f := fun label => pushCount (tm.m label)) (Finset.mem_univ label)

def bounded (tm : FinTM2) : Option tm.Cfg → ℕ → Prop
  | none, _ => True
  | some c, bound => ∀ k, (c.stk k).length ≤ bound

/-- Lifted stepping includes the terminated state, so the estimate iterates
without requiring a separate assumption that every intermediate state exists. -/
theorem one_step_bounded (tm : FinTM2) (c : Option tm.Cfg) (bound : ℕ)
    (h : bounded tm c bound) :
    bounded tm (c.bind tm.step) (bound + labelBudget tm) := by
  cases c with
  | none => trivial
  | some c =>
    rcases c with ⟨label, state, tapes⟩
    cases label with
    | none => trivial
    | some label =>
      intro k
      exact (stepAux_stack_length (tm.m label) state tapes bound h k).trans
        (Nat.add_le_add_left (pushCount_le_labelBudget tm label) bound)

theorem iterate_bounded (tm : FinTM2) (steps : ℕ) (c : Option tm.Cfg) (bound : ℕ)
    (h : bounded tm c bound) :
    bounded tm ((fun c : Option tm.Cfg => c.bind tm.step)^[steps] c)
      (bound + labelBudget tm * steps) := by
  induction steps with
  | zero => simpa using h
  | succ steps ih =>
    rw [Function.iterate_succ_apply']
    simpa only [Nat.mul_succ, Nat.add_assoc] using
      one_step_bounded tm _ (bound + labelBudget tm * steps) ih

theorem initList_bounded (tm : FinTM2) (input : List (tm.Γ tm.k₀)) :
    bounded tm (some (initList tm input)) input.length := by
  intro k
  by_cases hk : k = tm.k₀
  · subst k
    simp [initList]
  · simp [initList, hk]

/-- A machine producing its output in `time` actual steps can write at most
one input length plus a fixed number of symbols per label step. -/
theorem output_length_le (tm : FinTM2) (input : List (tm.Γ tm.k₀))
    (output : List (tm.Γ tm.k₁)) (time : ℕ)
    (run : TM2OutputsInTime tm input (some output) time) :
    output.length ≤ input.length + labelBudget tm * time := by
  have h := iterate_bounded tm run.steps (some (initList tm input)) input.length
    (initList_bounded tm input)
  have he : (fun c : Option tm.Cfg => c.bind tm.step)^[run.steps]
      (some (initList tm input)) = some (haltList tm output) := run.evals_in_steps
  rw [he] at h
  have houtput := h tm.k₁
  simp only [haltList] at houtput
  exact houtput.trans (Nat.add_le_add_left
    (Nat.mul_le_mul_left (labelBudget tm) run.steps_le_m) input.length)

end AdditiveDichotomyRebuild.BitMachineOutputLength

namespace AdditiveDichotomyRebuild.ComputationalBitModel.BitMachine

/-- A constant derived from the finite syntax of the actual machine. -/
def pushBudget (M : BitMachine) : ℕ :=
  BitMachineOutputLength.labelBudget M.machine.tm

theorem output_length_le (M : BitMachine) {input output : Binary} {time : ℕ}
    (run : M.OutputsWithin input output time) :
    output.length ≤ input.length + M.pushBudget * time := by
  have h := BitMachineOutputLength.output_length_le M.machine.tm
    (input.map M.machine.inputAlphabet.invFun)
    (output.map M.machine.outputAlphabet.invFun) time run
  simpa only [List.length_map, pushBudget] using h

/-- The same statement consumes the proof-irrelevant runtime certificate
used in `BitPolyTime`, with no executable choice of a trace required. -/
theorem output_length_le_of_nonempty (M : BitMachine) {input output : Binary} {time : ℕ}
    (run : Nonempty (M.OutputsWithin input output time)) :
    output.length ≤ input.length + M.pushBudget * time := by
  obtain ⟨run⟩ := run
  exact M.output_length_le run

end AdditiveDichotomyRebuild.ComputationalBitModel.BitMachine

namespace AdditiveDichotomyRebuild.ComputationalBitModel

/-- Polynomial output length is a consequence of certified bit runtime,
not an additional requirement in the definition of polynomial time. -/
theorem BitPolyTime.output_length_bound {f : Binary → Binary} (hf : BitPolyTime f) :
    ∃ p : Polynomial ℕ, ∀ input, (f input).length ≤ p.eval input.length := by
  obtain ⟨M, p, hrun⟩ := hf
  refine ⟨Polynomial.X + Polynomial.C M.pushBudget * p, ?_⟩
  intro input
  simpa using M.output_length_le_of_nonempty (hrun input)

end AdditiveDichotomyRebuild.ComputationalBitModel
