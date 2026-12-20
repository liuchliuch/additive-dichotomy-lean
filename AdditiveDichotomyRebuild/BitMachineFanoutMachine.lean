import AdditiveDichotomyRebuild.BitMachineFanoutRelabel
import AdditiveDichotomyRebuild.BitMachineCompositionTransfer
import AdditiveDichotomyRebuild.BinaryCodecMachine

/-!
# A finite machine retaining both outputs on one input

Two preparation passes copy the input into the disjoint source machines.
The first source halts into the second source, retaining its output. Four
final passes reverse and frame both outputs on the designated output stack.
Only individual finite-alphabet push/pop operations are used.
-/
namespace AdditiveDichotomyRebuild.BitMachineFanoutMachine

open ComputationalBitModel Turing TM2 TM2.Stmt
open BitMachineCompositionCore BitMachineFanoutRelabel
open BitMachineCompositionTransfer (firstTape secondTape firstTape_at secondTape_at
  firstTape_nil secondTape_nil update_firstTape update_secondTape
  haltList_stk_eq_firstTape initList_stk_eq_secondTape)
open BinaryCodecMachine (payload payload_terminator)
set_option backward.isDefEq.respectTransparency false

inductive Phase where
  | reverseInput | copyInput | reverseSecond | emitSecond | reverseFirst | emitFirst
  deriving DecidableEq

instance : Fintype Phase where
  elems := {.reverseInput, .copyInput, .reverseSecond, .emitSecond, .reverseFirst, .emitFirst}
  complete p := by cases p <;> simp

abbrev Control (M N : BitMachine) := M.machine.tm.Λ ⊕ (Phase ⊕ N.machine.tm.Λ)
abbrev Command (M N : BitMachine) :=
  TM2.Stmt (Alphabet M.machine.tm N.machine.tm) (Control M N) (State M.machine.tm N.machine.tm)

local instance machineStacks (M : BitMachine) : Fintype M.machine.tm.K := M.machine.tm.kFin
local instance machineLabels (M : BitMachine) : Fintype M.machine.tm.Λ := M.machine.tm.ΛFin
local instance machineStates (M : BitMachine) : Fintype M.machine.tm.σ := M.machine.tm.σFin

/-- The old first-source continuation is now the second source's entry. -/
def labels (M N : BitMachine) : Label M.machine.tm N.machine.tm → Control M N
  | .inl l => .inl l
  | .inr (.inl _) => .inr (.inr N.machine.tm.main)
  | .inr (.inr l) => .inr (.inr l)

def phaseProgram (M N : BitMachine) : Phase → Command M N
  | .reverseInput =>
      pop (.inl M.machine.tm.k₀)
        (fun st b => (st.1, st.2.1, b.map M.machine.inputAlphabet))
        (branch (fun st => st.2.2.isSome)
          (push (.inr (.inl ())) (fun st => st.2.2.getD false)
            (load (fun st => (st.1, st.2.1, none))
              (goto (fun _ => .inr (.inl .reverseInput)))))
          (goto (fun _ => .inr (.inl .copyInput))))
  | .copyInput =>
      pop (.inr (.inl ())) (fun st b => (st.1, st.2.1, b))
        (branch (fun st => st.2.2.isSome)
          (push (.inl M.machine.tm.k₀) (fun st => M.machine.inputAlphabet.invFun (st.2.2.getD false))
            (push (.inr (.inr N.machine.tm.k₀))
              (fun st => N.machine.inputAlphabet.invFun (st.2.2.getD false))
              (load (fun st => (st.1, st.2.1, none))
                (goto (fun _ => .inr (.inl .copyInput))))))
          (goto (fun _ => .inl M.machine.tm.main)))
  | .reverseSecond =>
      pop (.inr (.inr N.machine.tm.k₁))
        (fun st b => (st.1, st.2.1, b.map N.machine.outputAlphabet))
        (branch (fun st => st.2.2.isSome)
          (push (.inr (.inl ())) (fun st => st.2.2.getD false)
            (load (fun st => (st.1, st.2.1, none))
              (goto (fun _ => .inr (.inl .reverseSecond)))))
          (push (.inr (.inr N.machine.tm.k₁)) (fun _ => N.machine.outputAlphabet.invFun true)
            (goto (fun _ => .inr (.inl .emitSecond)))))
  | .emitSecond =>
      pop (.inr (.inl ())) (fun st b => (st.1, st.2.1, b))
        (branch (fun st => st.2.2.isSome)
          (push (.inr (.inr N.machine.tm.k₁))
            (fun st => N.machine.outputAlphabet.invFun (st.2.2.getD false))
            (push (.inr (.inr N.machine.tm.k₁)) (fun _ => N.machine.outputAlphabet.invFun false)
              (load (fun st => (st.1, st.2.1, none))
                (goto (fun _ => .inr (.inl .emitSecond))))))
          (goto (fun _ => .inr (.inl .reverseFirst))))
  | .reverseFirst =>
      pop (.inl M.machine.tm.k₁)
        (fun st b => (st.1, st.2.1, b.map M.machine.outputAlphabet))
        (branch (fun st => st.2.2.isSome)
          (push (.inr (.inl ())) (fun st => st.2.2.getD false)
            (load (fun st => (st.1, st.2.1, none))
              (goto (fun _ => .inr (.inl .reverseFirst)))))
          (push (.inr (.inr N.machine.tm.k₁)) (fun _ => N.machine.outputAlphabet.invFun true)
            (goto (fun _ => .inr (.inl .emitFirst)))))
  | .emitFirst =>
      pop (.inr (.inl ())) (fun st b => (st.1, st.2.1, b))
        (branch (fun st => st.2.2.isSome)
          (push (.inr (.inr N.machine.tm.k₁))
            (fun st => N.machine.outputAlphabet.invFun (st.2.2.getD false))
            (push (.inr (.inr N.machine.tm.k₁)) (fun _ => N.machine.outputAlphabet.invFun false)
              (load (fun st => (st.1, st.2.1, none))
                (goto (fun _ => .inr (.inl .emitFirst))))))
          halt)

def program (M N : BitMachine) : Control M N → Command M N
  | .inl l => relabel (labels M N) none
      (liftFirst M.machine.tm N.machine.tm (M.machine.tm.m l))
  | .inr (.inl p) => phaseProgram M N p
  | .inr (.inr l) => relabel (labels M N) (some (.inr (.inl .reverseSecond)))
      (liftSecond M.machine.tm N.machine.tm (N.machine.tm.m l))

def tm (M N : BitMachine) : FinTM2 where
  K := Stack M.machine.tm N.machine.tm
  k₀ := .inl M.machine.tm.k₀
  k₁ := .inr (.inr N.machine.tm.k₁)
  Γ := Alphabet M.machine.tm N.machine.tm
  Γk₀Fin := M.machine.tm.Γk₀Fin
  Λ := Control M N
  main := .inr (.inl .reverseInput)
  σ := State M.machine.tm N.machine.tm
  initialState := (M.machine.tm.initialState, N.machine.tm.initialState, none)
  m := program M N

def machine (M N : BitMachine) : BitMachine where
  machine :=
    { tm := tm M N
      inputAlphabet := M.machine.inputAlphabet
      outputAlphabet := N.machine.outputAlphabet }
  finiteAlphabet k := by
    rcases k with k | (_ | k)
    · exact M.finiteAlphabet k
    · exact inferInstanceAs (Finite Bool)
    · exact N.finiteAlphabet k

def tick (M N : BitMachine) (c : Option (tm M N).Cfg) : Option (tm M N).Cfg :=
  c.bind (tm M N).step

def prepCfg (M N : BitMachine) (p : Phase) (xs scratch ys : Binary) : (tm M N).Cfg :=
  ⟨some (.inr (.inl p)), (M.machine.tm.initialState, N.machine.tm.initialState, none),
    tape M.machine.tm N.machine.tm (secondTape M xs) scratch (secondTape N ys)⟩

def startCfg (M N : BitMachine) (xs ys : Binary) : (tm M N).Cfg :=
  ⟨some (.inl M.machine.tm.main), (M.machine.tm.initialState, N.machine.tm.initialState, none),
    tape M.machine.tm N.machine.tm (secondTape M xs) [] (secondTape N ys)⟩

def outCfg (M N : BitMachine) (p : Phase) (xs scratch ys : Binary) : (tm M N).Cfg :=
  ⟨some (.inr (.inl p)), (M.machine.tm.initialState, N.machine.tm.initialState, none),
    tape M.machine.tm N.machine.tm (firstTape M xs) scratch (firstTape N ys)⟩

def doneCfg (M N : BitMachine) (xs ys : Binary) : (tm M N).Cfg :=
  ⟨none, (M.machine.tm.initialState, N.machine.tm.initialState, none),
    tape M.machine.tm N.machine.tm (firstTape M xs) [] (firstTape N ys)⟩

@[simp] theorem reverseInput_cons (M N : BitMachine) (b : Bool) (xs s ys : Binary) :
    tick M N (some (prepCfg M N .reverseInput (b :: xs) s ys)) =
      some (prepCfg M N .reverseInput xs (b :: s) ys) := by
  change some (TM2.stepAux (phaseProgram M N .reverseInput) _ _) = _
  simp [phaseProgram, TM2.stepAux, prepCfg]
  simp [secondTape]

@[simp] theorem reverseInput_nil (M N : BitMachine) (s ys : Binary) :
    tick M N (some (prepCfg M N .reverseInput [] s ys)) =
      some (prepCfg M N .copyInput [] s ys) := by
  change some (TM2.stepAux (phaseProgram M N .reverseInput) _ _) = _
  simp [phaseProgram, TM2.stepAux, prepCfg]

@[simp] theorem copyInput_cons (M N : BitMachine) (b : Bool) (xs s ys : Binary) :
    tick M N (some (prepCfg M N .copyInput xs (b :: s) ys)) =
      some (prepCfg M N .copyInput (b :: xs) s (b :: ys)) := by
  change some (TM2.stepAux (phaseProgram M N .copyInput) _ _) = _
  simp [phaseProgram, TM2.stepAux, prepCfg]
  simp [secondTape]

@[simp] theorem copyInput_nil (M N : BitMachine) (xs ys : Binary) :
    tick M N (some (prepCfg M N .copyInput xs [] ys)) = some (startCfg M N xs ys) := by
  change some (TM2.stepAux (phaseProgram M N .copyInput) _ _) = _
  simp [phaseProgram, TM2.stepAux, startCfg]

@[simp] theorem reverseSecond_cons (M N : BitMachine) (b : Bool) (xs s ys : Binary) :
    tick M N (some (outCfg M N .reverseSecond xs s (b :: ys))) =
      some (outCfg M N .reverseSecond xs (b :: s) ys) := by
  change some (TM2.stepAux (phaseProgram M N .reverseSecond) _ _) = _
  simp [phaseProgram, TM2.stepAux, outCfg]
  simp [firstTape]

@[simp] theorem reverseSecond_nil (M N : BitMachine) (xs s : Binary) :
    tick M N (some (outCfg M N .reverseSecond xs s [])) =
      some (outCfg M N .emitSecond xs s [true]) := by
  change some (TM2.stepAux (phaseProgram M N .reverseSecond) _ _) = _
  simp [phaseProgram, TM2.stepAux, outCfg]
  simp [firstTape]

@[simp] theorem emitSecond_cons (M N : BitMachine) (b : Bool) (xs s ys : Binary) :
    tick M N (some (outCfg M N .emitSecond xs (b :: s) ys)) =
      some (outCfg M N .emitSecond xs s (false :: b :: ys)) := by
  change some (TM2.stepAux (phaseProgram M N .emitSecond) _ _) = _
  simp [phaseProgram, TM2.stepAux, outCfg]
  simp [firstTape]

@[simp] theorem emitSecond_nil (M N : BitMachine) (xs ys : Binary) :
    tick M N (some (outCfg M N .emitSecond xs [] ys)) =
      some (outCfg M N .reverseFirst xs [] ys) := by
  change some (TM2.stepAux (phaseProgram M N .emitSecond) _ _) = _
  simp [phaseProgram, TM2.stepAux, outCfg]

@[simp] theorem reverseFirst_cons (M N : BitMachine) (b : Bool) (xs s ys : Binary) :
    tick M N (some (outCfg M N .reverseFirst (b :: xs) s ys)) =
      some (outCfg M N .reverseFirst xs (b :: s) ys) := by
  change some (TM2.stepAux (phaseProgram M N .reverseFirst) _ _) = _
  simp [phaseProgram, TM2.stepAux, outCfg]
  simp [firstTape]

@[simp] theorem reverseFirst_nil (M N : BitMachine) (s ys : Binary) :
    tick M N (some (outCfg M N .reverseFirst [] s ys)) =
      some (outCfg M N .emitFirst [] s (true :: ys)) := by
  change some (TM2.stepAux (phaseProgram M N .reverseFirst) _ _) = _
  simp [phaseProgram, TM2.stepAux, outCfg]
  simp [firstTape]

@[simp] theorem emitFirst_cons (M N : BitMachine) (b : Bool) (xs s ys : Binary) :
    tick M N (some (outCfg M N .emitFirst xs (b :: s) ys)) =
      some (outCfg M N .emitFirst xs s (false :: b :: ys)) := by
  change some (TM2.stepAux (phaseProgram M N .emitFirst) _ _) = _
  simp [phaseProgram, TM2.stepAux, outCfg]
  simp [firstTape]

@[simp] theorem emitFirst_nil (M N : BitMachine) (xs ys : Binary) :
    tick M N (some (outCfg M N .emitFirst xs [] ys)) = some (doneCfg M N xs ys) := by
  change some (TM2.stepAux (phaseProgram M N .emitFirst) _ _) = _
  simp [phaseProgram, TM2.stepAux, doneCfg]

theorem prepare_reverse (M N : BitMachine) (xs s ys : Binary) :
    (tick M N)^[xs.length + 1] (some (prepCfg M N .reverseInput xs s ys)) =
      some (prepCfg M N .copyInput [] (xs.reverse ++ s) ys) := by
  induction xs generalizing s with
  | nil => simp
  | cons b xs ih =>
      rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply, reverseInput_cons, ih]
      simp

theorem prepare_copy (M N : BitMachine) (xs s ys : Binary) :
    (tick M N)^[s.length + 1] (some (prepCfg M N .copyInput xs s ys)) =
      some (startCfg M N (s.reverse ++ xs) (s.reverse ++ ys)) := by
  induction s generalizing xs ys with
  | nil => simp
  | cons b s ih =>
      rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply, copyInput_cons, ih]
      simp [List.append_assoc]

theorem prepare_exact (M N : BitMachine) (input : Binary) :
    (tick M N)^[2 * input.length + 2] (some (prepCfg M N .reverseInput input [] [])) =
      some (startCfg M N input input) := by
  rw [show 2 * input.length + 2 = (input.length + 1) + (input.length + 1) by omega,
    Function.iterate_add_apply, prepare_reverse]
  simpa using prepare_copy M N [] input.reverse []

theorem reverse_second_pass (M N : BitMachine) (xs s ys : Binary) :
    (tick M N)^[ys.length + 1] (some (outCfg M N .reverseSecond xs s ys)) =
      some (outCfg M N .emitSecond xs (ys.reverse ++ s) [true]) := by
  induction ys generalizing s with
  | nil => simp
  | cons b ys ih =>
      rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply, reverseSecond_cons, ih]
      simp

theorem emit_second_pass (M N : BitMachine) (xs s ys : Binary) :
    (tick M N)^[s.length + 1] (some (outCfg M N .emitSecond xs s ys)) =
      some (outCfg M N .reverseFirst xs [] (payload s.reverse ++ ys)) := by
  induction s generalizing ys with
  | nil => simp [payload]
  | cons b s ih =>
      rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply, emitSecond_cons, ih]
      simp [payload, List.append_assoc]

theorem reverse_first_pass (M N : BitMachine) (xs s ys : Binary) :
    (tick M N)^[xs.length + 1] (some (outCfg M N .reverseFirst xs s ys)) =
      some (outCfg M N .emitFirst [] (xs.reverse ++ s) (true :: ys)) := by
  induction xs generalizing s with
  | nil => simp
  | cons b xs ih =>
      rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply, reverseFirst_cons, ih]
      simp

theorem emit_first_pass (M N : BitMachine) (xs s ys : Binary) :
    (tick M N)^[s.length + 1] (some (outCfg M N .emitFirst xs s ys)) =
      some (doneCfg M N xs (payload s.reverse ++ ys)) := by
  induction s generalizing ys with
  | nil => simp [payload]
  | cons b s ih =>
      rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply, emitFirst_cons, ih]
      simp [payload, List.append_assoc]

theorem frame_second (M N : BitMachine) (xs ys : Binary) :
    (tick M N)^[2 * ys.length + 2] (some (outCfg M N .reverseSecond xs [] ys)) =
      some (outCfg M N .reverseFirst xs [] (block ys)) := by
  rw [show 2 * ys.length + 2 = (ys.length + 1) + (ys.length + 1) by omega,
    Function.iterate_add_apply, reverse_second_pass]
  simpa using emit_second_pass M N xs ys.reverse [true]

theorem frame_first (M N : BitMachine) (xs ys : Binary) :
    (tick M N)^[2 * xs.length + 2] (some (outCfg M N .reverseFirst xs [] ys)) =
      some (doneCfg M N [] (block xs ++ ys)) := by
  rw [show 2 * xs.length + 2 = (xs.length + 1) + (xs.length + 1) by omega,
    Function.iterate_add_apply, reverse_first_pass]
  have h := emit_first_pass M N [] xs.reverse (true :: ys)
  simp only [List.append_nil, List.length_reverse, List.reverse_reverse] at h ⊢
  rw [h]
  have he : payload xs ++ true :: ys = block xs ++ ys := by
    calc
      _ = (payload xs ++ [true]) ++ ys := (List.append_assoc _ _ _).symm
      _ = _ := by rw [payload_terminator]
  rw [he]

theorem frame_exact (M N : BitMachine) (xs ys : Binary) :
    (tick M N)^[(2 * xs.length + 2) + (2 * ys.length + 2)]
      (some (outCfg M N .reverseSecond xs [] ys)) =
        some (doneCfg M N [] (block xs ++ block ys)) := by
  rw [Function.iterate_add_apply, frame_second, frame_first]

end AdditiveDichotomyRebuild.BitMachineFanoutMachine
