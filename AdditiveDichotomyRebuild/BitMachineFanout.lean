import AdditiveDichotomyRebuild.BitMachineFanoutMachine
import AdditiveDichotomyRebuild.BitMachineOutputLength

/-!
# Two-output polynomial-time closure by actual finite machines

The machine copies its input into disjoint source machines, simulates both
complete runs while retaining the other bank, and frames both outputs.
Every phase is a finite stack program, and its bound includes the actual
output lengths. Those lengths are bounded by the source machines' syntax.
-/
namespace AdditiveDichotomyRebuild.BitMachineFanout

open ComputationalBitModel Turing TM2
open BitMachineCompositionCore BitMachineFanoutRelabel BitMachineFanoutMachine
open BitMachineCompositionTransfer (firstTape secondTape firstTape_nil secondTape_nil
  haltList_stk_eq_firstTape initList_stk_eq_secondTape)
set_option backward.isDefEq.respectTransparency false

def firstEmbedding (M N : BitMachine) (c : M.machine.tm.Cfg)
    (other : N.machine.tm.σ × Option Bool) (scratch : Binary)
    (b : ∀ k, List (N.machine.tm.Γ k)) : (tm M N).Cfg :=
  relabelCfg (labels M N) none
    (embedFirst M.machine.tm N.machine.tm c other scratch b)

def secondEmbedding (M N : BitMachine) (firstState : M.machine.tm.σ)
    (a : ∀ k, List (M.machine.tm.Γ k)) (scratch : Binary) (flag : Option Bool)
    (c : N.machine.tm.Cfg) : (tm M N).Cfg :=
  relabelCfg (labels M N) (some (.inr (.inl .reverseSecond)))
    (embedSecond M.machine.tm N.machine.tm firstState a scratch flag c)

theorem step_firstEmbedding (M N : BitMachine) (c d : M.machine.tm.Cfg)
    (h : M.machine.tm.step c = some d) (other : N.machine.tm.σ × Option Bool)
    (scratch : Binary) (b : ∀ k, List (N.machine.tm.Γ k)) :
    (tm M N).step (firstEmbedding M N c other scratch b) =
      some (firstEmbedding M N d other scratch b) := by
  rcases c with ⟨l, v, a⟩
  cases l with
  | none => simp [FinTM2.step, TM2.step] at h
  | some l =>
      have hd : TM2.stepAux (M.machine.tm.m l) v a = d := Option.some.inj h
      subst d
      change some (TM2.stepAux (relabel (labels M N) none
        (liftFirst M.machine.tm N.machine.tm (M.machine.tm.m l)))
        (v, other) (tape M.machine.tm N.machine.tm a scratch b)) = _
      rw [stepAux_relabel, stepAux_liftFirst]
      rfl

theorem step_secondEmbedding (M N : BitMachine) (c d : N.machine.tm.Cfg)
    (h : N.machine.tm.step c = some d) (firstState : M.machine.tm.σ)
    (a : ∀ k, List (M.machine.tm.Γ k)) (scratch : Binary) (flag : Option Bool) :
    (tm M N).step (secondEmbedding M N firstState a scratch flag c) =
      some (secondEmbedding M N firstState a scratch flag d) := by
  rcases c with ⟨l, v, b⟩
  cases l with
  | none => simp [FinTM2.step, TM2.step] at h
  | some l =>
      have hd : TM2.stepAux (N.machine.tm.m l) v b = d := Option.some.inj h
      subst d
      change some (TM2.stepAux (relabel (labels M N) (some (.inr (.inl .reverseSecond)))
        (liftSecond M.machine.tm N.machine.tm (N.machine.tm.m l)))
        (firstState, v, flag) (tape M.machine.tm N.machine.tm a scratch b)) = _
      rw [stepAux_relabel, stepAux_liftSecond]
      rfl

theorem init_eq (M N : BitMachine) (input : Binary) :
    initList (tm M N) (input.map M.machine.inputAlphabet.invFun) =
      prepCfg M N .reverseInput input [] [] := by
  unfold initList prepCfg
  congr 1
  funext k
  rcases k with k | (_ | k)
  · by_cases hk : k = M.machine.tm.k₀
    · subst k; simp [tm, tape, secondTape, Function.update]
    · simp [tm, tape, secondTape, Function.update, hk]
  · simp [tm, tape]
  · by_cases hk : k = N.machine.tm.k₀
    · subst k; simp [tm, tape, secondTape, Function.update]
    · simp [tm, tape, secondTape, Function.update, hk]

theorem start_eq (M N : BitMachine) (input : Binary) :
    startCfg M N input input = firstEmbedding M N
      (initList M.machine.tm (input.map M.machine.inputAlphabet.invFun))
      (N.machine.tm.initialState, none) [] (secondTape N input) := by
  unfold startCfg firstEmbedding relabelCfg embedFirst
  simp only [initList, Option.elim_some, labels]
  congr 1
  exact congrArg (fun a => tape M.machine.tm N.machine.tm a [] (secondTape N input))
    (initList_stk_eq_secondTape M input).symm

theorem first_halt_eq (M N : BitMachine) (input output : Binary) :
    firstEmbedding M N (haltList M.machine.tm (output.map M.machine.outputAlphabet.invFun))
      (N.machine.tm.initialState, none) [] (secondTape N input) =
    secondEmbedding M N M.machine.tm.initialState (firstTape M output) [] none
      (initList N.machine.tm (input.map N.machine.inputAlphabet.invFun)) := by
  unfold firstEmbedding secondEmbedding relabelCfg embedFirst embedSecond
  simp only [haltList, initList, Option.elim_none, Option.elim_some, Option.map_some, labels]
  congr 1
  change tape M.machine.tm N.machine.tm
    (haltList M.machine.tm (output.map M.machine.outputAlphabet.invFun)).stk [] (secondTape N input) =
    tape M.machine.tm N.machine.tm (firstTape M output) []
    (initList N.machine.tm (input.map N.machine.inputAlphabet.invFun)).stk
  rw [haltList_stk_eq_firstTape, initList_stk_eq_secondTape]

theorem second_halt_eq (M N : BitMachine) (left right : Binary) :
    secondEmbedding M N M.machine.tm.initialState (firstTape M left) [] none
      (haltList N.machine.tm (right.map N.machine.outputAlphabet.invFun)) =
        outCfg M N .reverseSecond left [] right := by
  unfold secondEmbedding relabelCfg embedSecond outCfg
  simp only [haltList, Option.map_none, Option.elim_none]
  congr 1
  exact congrArg (tape M.machine.tm N.machine.tm (firstTape M left) [])
    (haltList_stk_eq_firstTape N right)

theorem done_eq (M N : BitMachine) (output : Binary) :
    doneCfg M N [] output = haltList (tm M N) (output.map N.machine.outputAlphabet.invFun) := by
  unfold doneCfg haltList
  congr 1
  funext k
  rcases k with k | (_ | k)
  · by_cases hk : k = M.machine.tm.k₁
    · subst k; simp [tm, tape, firstTape, Function.update]
    · simp [tm, tape, firstTape, Function.update, hk]
  · simp [tm, tape]
  · by_cases hk : k = N.machine.tm.k₁
    · subst k; simp [tm, tape, firstTape, Function.update]
    · simp [tm, tape, firstTape, Function.update, hk]

theorem first_run (M N : BitMachine) {input output : Binary} {time : ℕ}
    (run : M.OutputsWithin input output time) :
    (tick M N)^[run.steps] (some (startCfg M N input input)) =
      some (secondEmbedding M N M.machine.tm.initialState (firstTape M output) [] none
        (initList N.machine.tm (input.map N.machine.inputAlphabet.invFun))) := by
  rw [start_eq, ← first_halt_eq]
  apply iterate_simulation M.machine.tm.step (tm M N).step
    (fun c => firstEmbedding M N c (N.machine.tm.initialState, none) [] (secondTape N input))
  · intro c d h
    exact step_firstEmbedding M N c d h (N.machine.tm.initialState, none) [] (secondTape N input)
  · exact run.evals_in_steps

theorem second_run (M N : BitMachine) {input left right : Binary} {time : ℕ}
    (run : N.OutputsWithin input right time) :
    (tick M N)^[run.steps]
      (some (secondEmbedding M N M.machine.tm.initialState (firstTape M left) [] none
        (initList N.machine.tm (input.map N.machine.inputAlphabet.invFun)))) =
      some (outCfg M N .reverseSecond left [] right) := by
  rw [← second_halt_eq]
  apply iterate_simulation N.machine.tm.step (tm M N).step
    (secondEmbedding M N M.machine.tm.initialState (firstTape M left) [] none)
  · intro c d h
    exact step_secondEmbedding M N c d h M.machine.tm.initialState (firstTape M left) [] none
  · exact run.evals_in_steps

/-- The machine uses two input-copy passes and four output-framing passes,
in addition to the two certified source executions. -/
def outputsWithin (M N : BitMachine) {input left right : Binary} {s t : ℕ}
    (first : M.OutputsWithin input left s) (second : N.OutputsWithin input right t) :
    (machine M N).OutputsWithin input (block left ++ block right)
      (s + t + 2 * input.length + 2 * left.length + 2 * right.length + 6) where
  steps := ((2 * left.length + 2) + (2 * right.length + 2)) +
    (second.steps + (first.steps + (2 * input.length + 2)))
  evals_in_steps := by
    change (tick M N)^[((2 * left.length + 2) + (2 * right.length + 2)) +
      (second.steps + (first.steps + (2 * input.length + 2)))]
      (some (initList (tm M N) (input.map M.machine.inputAlphabet.invFun))) =
        some (haltList (tm M N) ((block left ++ block right).map N.machine.outputAlphabet.invFun))
    rw [Function.iterate_add_apply (tick M N)
      ((2 * left.length + 2) + (2 * right.length + 2)),
      Function.iterate_add_apply (tick M N) second.steps,
      Function.iterate_add_apply (tick M N) first.steps,
      init_eq, prepare_exact, first_run M N first, second_run M N second,
      frame_exact, done_eq]
  steps_le_m := by
    have hfirst := first.steps_le_m
    have hsecond := second.steps_le_m
    omega

end AdditiveDichotomyRebuild.BitMachineFanout

namespace AdditiveDichotomyRebuild.ComputationalBitModel

open BitMachineFanout BitMachineFanoutMachine

/-- Binary codec pairing is closed under arbitrary polynomial-time source
functions, witnessed by a concrete finite machine and a derived runtime. -/
theorem BitPolyTime.pair {f g : Binary → Binary} (hf : BitPolyTime f) (hg : BitPolyTime g) :
    BitPolyTime (fun input => binaryCodec.put (f input) ++ binaryCodec.put (g input)) := by
  obtain ⟨M, p, hM⟩ := hf
  obtain ⟨N, q, hN⟩ := hg
  let leftSize : Polynomial ℕ := Polynomial.X + Polynomial.C M.pushBudget * p
  let rightSize : Polynomial ℕ := Polynomial.X + Polynomial.C N.pushBudget * q
  refine ⟨machine M N, p + q + 2 * Polynomial.X + 2 * leftSize + 2 * rightSize + 6, ?_⟩
  intro input
  obtain ⟨first⟩ := hM input
  obtain ⟨second⟩ := hN input
  have hleft : (f input).length ≤ leftSize.eval input.length := by
    simpa [leftSize] using M.output_length_le first
  have hright : (g input).length ≤ rightSize.eval input.length := by
    simpa [rightSize] using N.output_length_le second
  let run := outputsWithin M N first second
  refine ⟨{ run with steps_le_m := ?_ }⟩
  have hsteps := run.steps_le_m
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
  change run.steps ≤ p.eval input.length + q.eval input.length + 2 * input.length +
    2 * leftSize.eval input.length + 2 * rightSize.eval input.length + 6
  omega

end AdditiveDichotomyRebuild.ComputationalBitModel
