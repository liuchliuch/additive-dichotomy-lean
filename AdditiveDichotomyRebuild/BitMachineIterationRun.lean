import AdditiveDichotomyRebuild.BitMachineIterationCore

/-! Exact source simulation and induction on the physical clock stack.
Both transfer passes are charged on every iteration. -/
namespace AdditiveDichotomyRebuild.BitMachineIterationRun

open ComputationalBitModel Turing TM2
open BitMachineCompositionCore BitMachineFanoutRelabel BitMachineIterationCore
open BitMachineCompositionTransfer (firstTape secondTape firstTape_nil secondTape_nil
  haltList_stk_eq_firstTape initList_stk_eq_secondTape)
set_option backward.isDefEq.respectTransparency false

def embedding (M : BitMachine) (clock : Binary) (c : M.machine.tm.Cfg) : (tm M).Cfg :=
  relabelCfg (labels M) none (embedFirst M.machine.tm auxiliary c ((), none) []
    (BinaryCodecMachine.tape [] clock))

theorem step_embedding (M : BitMachine) (clock : Binary) (c d : M.machine.tm.Cfg)
    (h : M.machine.tm.step c = some d) :
    (tm M).step (embedding M clock c) = some (embedding M clock d) := by
  rcases c with ⟨l, v, a⟩
  cases l with
  | none => simp [FinTM2.step, TM2.step] at h
  | some l =>
      have hd : TM2.stepAux (M.machine.tm.m l) v a = d := Option.some.inj h
      subst d
      change some (TM2.stepAux (relabel (labels M) none
        (liftFirst M.machine.tm auxiliary (M.machine.tm.m l))) (v, (), none)
        (tape M.machine.tm auxiliary a [] (BinaryCodecMachine.tape [] clock))) = _
      rw [stepAux_relabel, stepAux_liftFirst]
      rfl

theorem start_embedding (M : BitMachine) (input clock : Binary) :
    startCfg M input clock = embedding M clock
      (initList M.machine.tm (input.map M.machine.inputAlphabet.invFun)) := by
  unfold startCfg cfg embedding relabelCfg embedFirst
  simp only [initList, Option.elim_some, labels]
  congr 1
  exact congrArg (fun a => tape M.machine.tm auxiliary a [] (BinaryCodecMachine.tape [] clock))
    (initList_stk_eq_secondTape M input).symm

theorem halt_embedding (M : BitMachine) (output clock : Binary) :
    embedding M clock (haltList M.machine.tm (output.map M.machine.outputAlphabet.invFun)) =
      outCfg M .dispatch output [] [] clock := by
  unfold embedding relabelCfg embedFirst outCfg cfg
  simp only [haltList, Option.elim_none, Option.elim_some, labels]
  congr 1
  exact congrArg (fun a => tape M.machine.tm auxiliary a [] (BinaryCodecMachine.tape [] clock))
    (haltList_stk_eq_firstTape M output)

theorem source_run (M : BitMachine) (clock : Binary) {input output : Binary} {time : ℕ}
    (run : M.OutputsWithin input output time) :
    (tick M)^[run.steps] (some (startCfg M input clock)) =
      some (outCfg M .dispatch output [] [] clock) := by
  rw [start_embedding, ← halt_embedding]
  apply iterate_simulation M.machine.tm.step (tm M).step (embedding M clock)
  · intro c d h
    exact step_embedding M clock c d h
  · exact run.evals_in_steps

theorem init_eq (M : BitMachine) (bits : Binary) :
    initList (tm M) bits = outCfg M .first [] [] bits [] := by
  unfold initList outCfg cfg
  congr 1
  funext k
  rcases k with k | (_ | k)
  · simp [tm, tape, firstTape]
  · simp [tm, tape]
  · cases k <;> simp [tm, tape, BinaryCodecMachine.tape, auxiliary]

theorem done_eq (M : BitMachine) (output : Binary) :
    doneCfg M output = haltList (tm M) (output.map M.machine.outputAlphabet.invFun) := by
  unfold doneCfg cfg haltList
  congr 1
  funext k
  rcases k with k | (_ | k)
  · by_cases hk : k = M.machine.tm.k₁
    · subst k; simp [tm, tape, firstTape, Function.update]
    · simp [tm, tape, firstTape, Function.update, hk]
  · simp [tm, tape]
  · cases k <;> simp [tm, tape, BinaryCodecMachine.tape, auxiliary]

/-- A numeric bound on each intermediate word and each source call gives
an actual trace. The clock is consumed exactly once per source call. -/
theorem loop_run (M : BitMachine) (f : Binary → Binary) (clock input : Binary)
    (size time : ℕ)
    (hlen : ∀ j, j < clock.length → (f^[j] input).length ≤ size)
    (hrun : ∀ j, j < clock.length →
      Nonempty (M.OutputsWithin (f^[j] input) (f^[j + 1] input) time)) :
    ∃ steps, steps ≤ clock.length * (time + 2 * size + 3) + 1 ∧
      (tick M)^[steps] (some (outCfg M .dispatch input [] [] clock)) =
        some (doneCfg M (f^[clock.length] input)) := by
  induction clock generalizing input with
  | nil => exact ⟨1, by simp, by simp⟩
  | cons b clock ih =>
      have hlen0 : input.length ≤ size := by simpa using hlen 0 (by simp)
      obtain ⟨first⟩ : Nonempty (M.OutputsWithin input (f input) time) := by
        simpa using hrun 0 (by simp)
      have hlen' : ∀ j, j < clock.length → (f^[j] (f input)).length ≤ size := by
        intro j hj
        simpa only [Function.iterate_succ_apply] using hlen (j + 1) (by simpa using Nat.succ_lt_succ hj)
      have hrun' : ∀ j, j < clock.length →
          Nonempty (M.OutputsWithin (f^[j] (f input)) (f^[j + 1] (f input)) time) := by
        intro j hj
        simpa only [Function.iterate_succ_apply] using hrun (j + 1) (by simpa using Nat.succ_lt_succ hj)
      obtain ⟨rest, hrest, htrace⟩ := ih (f input) hlen' hrun'
      refine ⟨rest + (first.steps + ((2 * input.length + 2) + 1)), ?_, ?_⟩
      · have hs := first.steps_le_m
        simp only [List.length_cons]
        nlinarith
      · rw [Function.iterate_add_apply (tick M) rest,
          Function.iterate_add_apply (tick M) first.steps,
          Function.iterate_add_apply (tick M) (2 * input.length + 2)]
        simp only [Function.iterate_one, dispatch_cons]
        rw [transfer_exact, source_run M clock first, htrace]
        simp only [List.length_cons, Function.iterate_succ_apply]

/-- A full canonical pair-input execution, including the actual parser,
initial output restoration, all source calls, and the final clean halt. -/
theorem canonical_outputsWithin (M : BitMachine) (f : Binary → Binary)
    (input clock : Binary) (size time : ℕ)
    (hlen : ∀ j, j < clock.length → (f^[j] input).length ≤ size)
    (hrun : ∀ j, j < clock.length →
      Nonempty (M.OutputsWithin (f^[j] input) (f^[j + 1] input) time)) :
    Nonempty ((machine M).OutputsWithin (block input ++ block clock)
      (f^[clock.length] input)
      (2 * input.length + clock.length + 3 + clock.length * (time + 2 * size + 3) + 1)) := by
  obtain ⟨steps, hsteps, htrace⟩ := loop_run M f clock.reverse input size time
    (by simpa using hlen) (by simpa using hrun)
  refine ⟨{ steps := steps + (2 * input.length + clock.length + 3)
            evals_in_steps := ?_
            steps_le_m := ?_ }⟩
  · change (tick M)^[steps + (2 * input.length + clock.length + 3)]
      (some (initList (tm M) ((block input ++ block clock).map id))) =
        some (haltList (tm M) ((f^[clock.length] input).map M.machine.outputAlphabet.invFun))
    simp only [List.map_id_fun, id_eq, init_eq]
    rw [Function.iterate_add_apply, prepare_exact, htrace, done_eq]
    simp
  · simp only [List.length_reverse] at hsteps
    omega

end AdditiveDichotomyRebuild.BitMachineIterationRun
