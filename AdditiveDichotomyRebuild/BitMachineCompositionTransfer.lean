import AdditiveDichotomyRebuild.BitMachineCompositionCore

/-!
# Finite output transfer for sequential bit-machine composition

Two reversals transfer the first output to the second input, translating
through their Boolean alphabet equivalences. The exact number of label
steps is twice the intermediate bit length plus two. Both work tapes and
the temporary Boolean register are emptied at the handoff.
-/
namespace AdditiveDichotomyRebuild.BitMachineCompositionTransfer

open ComputationalBitModel Turing TM2 TM2.Stmt BitMachineCompositionCore
set_option backward.isDefEq.respectTransparency false

local instance machineStacks (M : BitMachine) : Fintype M.machine.tm.K := M.machine.tm.kFin
local instance machineLabels (M : BitMachine) : Fintype M.machine.tm.Λ := M.machine.tm.ΛFin
local instance machineStates (M : BitMachine) : Fintype M.machine.tm.σ := M.machine.tm.σFin

/-- The only transfer register is an optional Boolean. Alphabet conversions
are maps between fixed finite sets, never operations on an unbounded tape. -/
def copyProgram (M N : BitMachine) : Bool → Statement M.machine.tm N.machine.tm
  | false =>
      pop (.inl M.machine.tm.k₁)
        (fun state head => (state.1, state.2.1, head.map M.machine.outputAlphabet))
        (branch (fun state => state.2.2.isSome)
          (push (.inr (.inl ())) (fun state => state.2.2.getD false)
            (load (fun state => (state.1, state.2.1, none))
              (goto (fun _ => .inr (.inl false)))))
          (goto (fun _ => .inr (.inl true))))
  | true =>
      pop (.inr (.inl ())) (fun state head => (state.1, state.2.1, head))
        (branch (fun state => state.2.2.isSome)
          (push (.inr (.inr N.machine.tm.k₀))
            (fun state => N.machine.inputAlphabet.invFun (state.2.2.getD false))
            (load (fun state => (state.1, state.2.1, none))
              (goto (fun _ => .inr (.inl true)))))
          (goto (fun _ => .inr (.inr N.machine.tm.main))))

def combinedTM (M N : BitMachine) : FinTM2 where
  K := Stack M.machine.tm N.machine.tm
  k₀ := .inl M.machine.tm.k₀
  k₁ := .inr (.inr N.machine.tm.k₁)
  Γ := Alphabet M.machine.tm N.machine.tm
  Γk₀Fin := M.machine.tm.Γk₀Fin
  Λ := Label M.machine.tm N.machine.tm
  main := .inl M.machine.tm.main
  σ := State M.machine.tm N.machine.tm
  initialState := (M.machine.tm.initialState, N.machine.tm.initialState, none)
  m := BitMachineCompositionCore.program M.machine.tm N.machine.tm (copyProgram M N)

def combinedMachine (M N : BitMachine) : BitMachine where
  machine :=
    { tm := combinedTM M N
      inputAlphabet := M.machine.inputAlphabet
      outputAlphabet := N.machine.outputAlphabet }
  finiteAlphabet k := by
    rcases k with k | (_ | k)
    · exact M.finiteAlphabet k
    · exact inferInstanceAs (Finite Bool)
    · exact N.finiteAlphabet k

def firstTape (M : BitMachine) (bits : Binary) : ∀ k, List (M.machine.tm.Γ k) :=
  Function.update (fun _ => []) M.machine.tm.k₁ (bits.map M.machine.outputAlphabet.invFun)

def secondTape (N : BitMachine) (bits : Binary) : ∀ k, List (N.machine.tm.Γ k) :=
  Function.update (fun _ => []) N.machine.tm.k₀ (bits.map N.machine.inputAlphabet.invFun)

@[simp] theorem firstTape_at (M : BitMachine) (bits : Binary) :
    firstTape M bits M.machine.tm.k₁ = bits.map M.machine.outputAlphabet.invFun := by
  simp [firstTape]

@[simp] theorem secondTape_at (N : BitMachine) (bits : Binary) :
    secondTape N bits N.machine.tm.k₀ = bits.map N.machine.inputAlphabet.invFun := by
  simp [secondTape]

@[simp] theorem firstTape_nil (M : BitMachine) : firstTape M [] = fun _ => [] := by
  simp [firstTape]

@[simp] theorem secondTape_nil (N : BitMachine) : secondTape N [] = fun _ => [] := by
  simp [secondTape]

@[simp] theorem update_firstTape (M : BitMachine) (xs ys : Binary) :
    Function.update (firstTape M xs) M.machine.tm.k₁
      (ys.map M.machine.outputAlphabet.invFun) = firstTape M ys := by
  simp [firstTape, Function.update_idem]

@[simp] theorem update_secondTape (N : BitMachine) (xs ys : Binary) :
    Function.update (secondTape N xs) N.machine.tm.k₀
      (ys.map N.machine.inputAlphabet.invFun) = secondTape N ys := by
  simp [secondTape, Function.update_idem]

def transferConfig (M N : BitMachine) (phase : Bool) (xs scratch ys : Binary) :
    (combinedTM M N).Cfg :=
  ⟨some (.inr (.inl phase)), (M.machine.tm.initialState, N.machine.tm.initialState, none),
    tape M.machine.tm N.machine.tm (firstTape M xs) scratch (secondTape N ys)⟩

def resumeConfig (M N : BitMachine) (xs ys : Binary) : (combinedTM M N).Cfg :=
  ⟨some (.inr (.inr N.machine.tm.main)),
    (M.machine.tm.initialState, N.machine.tm.initialState, none),
    tape M.machine.tm N.machine.tm (firstTape M xs) [] (secondTape N ys)⟩

def tick (M N : BitMachine) (c : Option (combinedTM M N).Cfg) :
    Option (combinedTM M N).Cfg := c.bind (combinedTM M N).step

@[simp] theorem tick_first_cons (M N : BitMachine) (b : Bool) (xs scratch ys : Binary) :
    tick M N (some (transferConfig M N false (b :: xs) scratch ys)) =
      some (transferConfig M N false xs (b :: scratch) ys) := by
  change some (TM2.stepAux (copyProgram M N false)
    (M.machine.tm.initialState, N.machine.tm.initialState, none)
    (tape M.machine.tm N.machine.tm (firstTape M (b :: xs)) scratch (secondTape N ys))) = _
  simp [copyProgram, TM2.stepAux, transferConfig]
  simp [firstTape]

@[simp] theorem tick_first_nil (M N : BitMachine) (scratch ys : Binary) :
    tick M N (some (transferConfig M N false [] scratch ys)) =
      some (transferConfig M N true [] scratch ys) := by
  change some (TM2.stepAux (copyProgram M N false)
    (M.machine.tm.initialState, N.machine.tm.initialState, none)
    (tape M.machine.tm N.machine.tm (firstTape M []) scratch (secondTape N ys))) = _
  simp [copyProgram, TM2.stepAux, transferConfig]

@[simp] theorem tick_second_cons (M N : BitMachine) (b : Bool) (xs scratch ys : Binary) :
    tick M N (some (transferConfig M N true xs (b :: scratch) ys)) =
      some (transferConfig M N true xs scratch (b :: ys)) := by
  change some (TM2.stepAux (copyProgram M N true)
    (M.machine.tm.initialState, N.machine.tm.initialState, none)
    (tape M.machine.tm N.machine.tm (firstTape M xs) (b :: scratch) (secondTape N ys))) = _
  simp [copyProgram, TM2.stepAux, transferConfig]
  simp [secondTape]

@[simp] theorem tick_second_nil (M N : BitMachine) (xs ys : Binary) :
    tick M N (some (transferConfig M N true xs [] ys)) =
      some (resumeConfig M N xs ys) := by
  change some (TM2.stepAux (copyProgram M N true)
    (M.machine.tm.initialState, N.machine.tm.initialState, none)
    (tape M.machine.tm N.machine.tm (firstTape M xs) [] (secondTape N ys))) = _
  simp [copyProgram, TM2.stepAux, resumeConfig]

theorem reverse_pass (M N : BitMachine) (xs scratch ys : Binary) :
    (tick M N)^[xs.length + 1] (some (transferConfig M N false xs scratch ys)) =
      some (transferConfig M N true [] (xs.reverse ++ scratch) ys) := by
  induction xs generalizing scratch with
  | nil => simp
  | cons b xs ih =>
    rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply,
      tick_first_cons, ih]
    simp

theorem restore_pass (M N : BitMachine) (xs scratch ys : Binary) :
    (tick M N)^[scratch.length + 1] (some (transferConfig M N true xs scratch ys)) =
      some (resumeConfig M N xs (scratch.reverse ++ ys)) := by
  induction scratch generalizing ys with
  | nil => simp
  | cons b scratch ih =>
    rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply,
      tick_second_cons, ih]
    simp [List.append_assoc]

theorem transfer_exact_steps (M N : BitMachine) (output : Binary) :
    (tick M N)^[2 * output.length + 2]
      (some (transferConfig M N false output [] [])) =
        some (resumeConfig M N [] output) := by
  have ht : 2 * output.length + 2 = (output.length + 1) + (output.length + 1) := by omega
  rw [ht, Function.iterate_add_apply, reverse_pass]
  simpa using restore_pass M N [] output.reverse []

/-- The halt stack convention is precisely the first transfer tape. -/
theorem haltList_stk_eq_firstTape (M : BitMachine) (output : Binary) :
    (haltList M.machine.tm (output.map M.machine.outputAlphabet.invFun)).stk =
      firstTape M output := by
  funext k
  by_cases hk : k = M.machine.tm.k₁
  · subst k
    simp [haltList]
  · simp [haltList, firstTape, Function.update_of_ne hk, hk]

theorem initList_stk_eq_secondTape (N : BitMachine) (input : Binary) :
    (initList N.machine.tm (input.map N.machine.inputAlphabet.invFun)).stk =
      secondTape N input := by
  funext k
  by_cases hk : k = N.machine.tm.k₀
  · subst k
    simp [initList]
  · simp [initList, secondTape, Function.update_of_ne hk, hk]

theorem embedFirst_halt_eq_transfer (M N : BitMachine) (output : Binary) :
    embedFirst M.machine.tm N.machine.tm
      (haltList M.machine.tm (output.map M.machine.outputAlphabet.invFun))
      (N.machine.tm.initialState, none) [] (fun _ => []) =
        transferConfig M N false output [] [] := by
  simp only [embedFirst, haltList, Option.elim_none, transferConfig, secondTape_nil]
  congr 2
  exact haltList_stk_eq_firstTape M output

theorem resume_eq_embedSecond_init (M N : BitMachine) (output : Binary) :
    resumeConfig M N [] output =
      embedSecond M.machine.tm N.machine.tm M.machine.tm.initialState (fun _ => []) [] none
        (initList N.machine.tm (output.map N.machine.inputAlphabet.invFun)) := by
  simp only [resumeConfig, embedSecond, initList, Option.map_some, firstTape_nil]
  congr 2
  exact (initList_stk_eq_secondTape N output).symm

/-- Exact handoff between the source-machine embeddings used in simulation.
Both machines' registers retain their initial values and the flag is cleared. -/
theorem transfer_between_embeddings (M N : BitMachine) (output : Binary) :
    (fun c : Option (combinedTM M N).Cfg => c.bind (combinedTM M N).step)^[2 * output.length + 2]
      (some (embedFirst M.machine.tm N.machine.tm
        (haltList M.machine.tm (output.map M.machine.outputAlphabet.invFun))
        (N.machine.tm.initialState, none) [] (fun _ => []))) =
      some (embedSecond M.machine.tm N.machine.tm M.machine.tm.initialState
        (fun _ => []) [] none
        (initList N.machine.tm (output.map N.machine.inputAlphabet.invFun))) := by
  rw [embedFirst_halt_eq_transfer, ← resume_eq_embedSecond_init]
  exact transfer_exact_steps M N output

end AdditiveDichotomyRebuild.BitMachineCompositionTransfer
