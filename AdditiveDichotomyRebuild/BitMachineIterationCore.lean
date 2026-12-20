import AdditiveDichotomyRebuild.BitMachineFanoutRelabel
import AdditiveDichotomyRebuild.BitMachineCompositionTransfer
import AdditiveDichotomyRebuild.BinaryCodecMachine

/-! A concrete finite clocked loop. The extra Boolean stacks hold raw
encoded input, one reversal buffer, and the remaining unary clock tokens.
A source halt resumes the clock dispatcher; each next call transfers the
clean source output back to its input by two physical stack passes. -/
namespace AdditiveDichotomyRebuild.BitMachineIterationCore

open ComputationalBitModel Turing TM2 TM2.Stmt
open BitMachineCompositionCore BitMachineFanoutRelabel
open BitMachineCompositionTransfer (firstTape secondTape firstTape_at secondTape_at
  firstTape_nil secondTape_nil update_firstTape update_secondTape
  haltList_stk_eq_firstTape initList_stk_eq_secondTape)
set_option backward.isDefEq.respectTransparency false

/-- This finite bank supplies two Boolean auxiliary tapes. It is never run. -/
def auxiliary : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := true
  Γ _ := Bool
  Λ := Unit
  main := ()
  σ := Unit
  initialState := ()
  m _ := halt

@[simp] theorem update_aux_raw (raw clock next : Binary) :
    Function.update (BinaryCodecMachine.tape raw clock : ∀ k : auxiliary.K, List (auxiliary.Γ k))
      false next = BinaryCodecMachine.tape next clock := by
  funext k
  cases k <;> rfl

@[simp] theorem update_aux_clock (raw clock next : Binary) :
    Function.update (BinaryCodecMachine.tape raw clock : ∀ k : auxiliary.K, List (auxiliary.Γ k))
      true next = BinaryCodecMachine.tape raw next := by
  funext k
  cases k <;> rfl

inductive Phase where
  | first | second | initial | dispatch | reverse | copy
  deriving DecidableEq

instance : Fintype Phase where
  elems := {.first, .second, .initial, .dispatch, .reverse, .copy}
  complete p := by cases p <;> simp

abbrev Control (M : BitMachine) := M.machine.tm.Λ ⊕ Phase
abbrev Command (M : BitMachine) :=
  TM2.Stmt (Alphabet M.machine.tm auxiliary) (Control M) (State M.machine.tm auxiliary)

local instance : Fintype auxiliary.K := auxiliary.kFin
local instance : Fintype auxiliary.Λ := auxiliary.ΛFin
local instance : Fintype auxiliary.σ := auxiliary.σFin

local instance machineStacks (M : BitMachine) : Fintype M.machine.tm.K := M.machine.tm.kFin
local instance machineLabels (M : BitMachine) : Fintype M.machine.tm.Λ := M.machine.tm.ΛFin
local instance machineStates (M : BitMachine) : Fintype M.machine.tm.σ := M.machine.tm.σFin

abbrev rawStack (M : BitMachine) : Stack M.machine.tm auxiliary := .inr (.inr false)
abbrev clockStack (M : BitMachine) : Stack M.machine.tm auxiliary := .inr (.inr true)
abbrev scratchStack (M : BitMachine) : Stack M.machine.tm auxiliary := .inr (.inl ())

def labels (M : BitMachine) : Label M.machine.tm auxiliary → Control M
  | .inl l => .inl l
  | .inr _ => .inr .dispatch

def phaseProgram (M : BitMachine) : Phase → Command M
  | .first =>
      pop (rawStack M) (fun st b => (st.1, (), b))
        (branch (fun st => st.2.2.isSome)
          (branch (fun st => st.2.2.getD false)
            (load (fun st => (st.1, (), none)) (goto (fun _ => .inr .second)))
            (pop (rawStack M) (fun st b => (st.1, (), b))
              (branch (fun st => st.2.2.isSome)
                (push (scratchStack M) (fun st => st.2.2.getD false)
                  (load (fun st => (st.1, (), none)) (goto (fun _ => .inr .first))))
                halt)))
          halt)
  | .second =>
      pop (rawStack M) (fun st b => (st.1, (), b))
        (branch (fun st => st.2.2.isSome)
          (branch (fun st => st.2.2.getD false)
            (load (fun st => (st.1, (), none)) (goto (fun _ => .inr .initial)))
            (pop (rawStack M) (fun st b => (st.1, (), b))
              (branch (fun st => st.2.2.isSome)
                (push (clockStack M) (fun st => st.2.2.getD false)
                  (load (fun st => (st.1, (), none)) (goto (fun _ => .inr .second))))
                halt)))
          halt)
  | .initial =>
      pop (scratchStack M) (fun st b => (st.1, (), b))
        (branch (fun st => st.2.2.isSome)
          (push (.inl M.machine.tm.k₁) (fun st => M.machine.outputAlphabet.invFun (st.2.2.getD false))
            (load (fun st => (st.1, (), none)) (goto (fun _ => .inr .initial))))
          (goto (fun _ => .inr .dispatch)))
  | .dispatch =>
      pop (clockStack M) (fun st b => (st.1, (), b))
        (branch (fun st => st.2.2.isSome)
          (load (fun st => (st.1, (), none)) (goto (fun _ => .inr .reverse)))
          halt)
  | .reverse =>
      pop (.inl M.machine.tm.k₁)
        (fun st b => (st.1, (), b.map M.machine.outputAlphabet))
        (branch (fun st => st.2.2.isSome)
          (push (scratchStack M) (fun st => st.2.2.getD false)
            (load (fun st => (st.1, (), none)) (goto (fun _ => .inr .reverse))))
          (goto (fun _ => .inr .copy)))
  | .copy =>
      pop (scratchStack M) (fun st b => (st.1, (), b))
        (branch (fun st => st.2.2.isSome)
          (push (.inl M.machine.tm.k₀) (fun st => M.machine.inputAlphabet.invFun (st.2.2.getD false))
            (load (fun st => (st.1, (), none)) (goto (fun _ => .inr .copy))))
          (goto (fun _ => .inl M.machine.tm.main)))

def program (M : BitMachine) : Control M → Command M
  | .inl l => relabel (labels M) none
      (liftFirst M.machine.tm auxiliary (M.machine.tm.m l))
  | .inr p => phaseProgram M p

def tm (M : BitMachine) : FinTM2 where
  K := Stack M.machine.tm auxiliary
  k₀ := rawStack M
  k₁ := .inl M.machine.tm.k₁
  Γ := Alphabet M.machine.tm auxiliary
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  Λ := Control M
  main := .inr .first
  σ := State M.machine.tm auxiliary
  initialState := (M.machine.tm.initialState, (), none)
  m := program M

def machine (M : BitMachine) : BitMachine where
  machine :=
    { tm := tm M
      inputAlphabet := Equiv.refl Bool
      outputAlphabet := M.machine.outputAlphabet }
  finiteAlphabet k := by
    rcases k with k | (_ | k)
    · exact M.finiteAlphabet k
    · exact inferInstanceAs (Finite Bool)
    · exact inferInstanceAs (Finite Bool)

def tick (M : BitMachine) (c : Option (tm M).Cfg) : Option (tm M).Cfg :=
  c.bind (tm M).step

def cfg (M : BitMachine) (label : Option (Control M))
    (a : ∀ k, List (M.machine.tm.Γ k)) (scratch raw clock : Binary) : (tm M).Cfg :=
  ⟨label, (M.machine.tm.initialState, (), none),
    tape M.machine.tm auxiliary a scratch (BinaryCodecMachine.tape raw clock)⟩

def outCfg (M : BitMachine) (p : Phase) (out scratch raw clock : Binary) : (tm M).Cfg :=
  cfg M (some (.inr p)) (firstTape M out) scratch raw clock

def inCfg (M : BitMachine) (p : Phase) (input scratch clock : Binary) : (tm M).Cfg :=
  cfg M (some (.inr p)) (secondTape M input) scratch [] clock

def startCfg (M : BitMachine) (input clock : Binary) : (tm M).Cfg :=
  cfg M (some (.inl M.machine.tm.main)) (secondTape M input) [] [] clock

def doneCfg (M : BitMachine) (out : Binary) : (tm M).Cfg :=
  cfg M none (firstTape M out) [] [] []

@[simp] theorem first_pair (M : BitMachine) (b : Bool) (xs out s c : Binary) :
    tick M (some (outCfg M .first out s (false :: b :: xs) c)) =
      some (outCfg M .first out (b :: s) xs c) := by
  change some (TM2.stepAux (phaseProgram M .first) _ _) = _
  simp [phaseProgram, TM2.stepAux, outCfg, cfg]
  congr 1
  funext k
  cases k <;> rfl

@[simp] theorem first_end (M : BitMachine) (xs out s c : Binary) :
    tick M (some (outCfg M .first out s (true :: xs) c)) =
      some (outCfg M .second out s xs c) := by
  change some (TM2.stepAux (phaseProgram M .first) _ _) = _
  simp [phaseProgram, TM2.stepAux, outCfg, cfg]
  congr 1
  funext k
  cases k <;> rfl

@[simp] theorem second_pair (M : BitMachine) (b : Bool) (xs out s c : Binary) :
    tick M (some (outCfg M .second out s (false :: b :: xs) c)) =
      some (outCfg M .second out s xs (b :: c)) := by
  change some (TM2.stepAux (phaseProgram M .second) _ _) = _
  simp [phaseProgram, TM2.stepAux, outCfg, cfg]
  congr 1
  funext k
  cases k <;> rfl

@[simp] theorem second_end (M : BitMachine) (xs out s c : Binary) :
    tick M (some (outCfg M .second out s (true :: xs) c)) =
      some (outCfg M .initial out s xs c) := by
  change some (TM2.stepAux (phaseProgram M .second) _ _) = _
  simp [phaseProgram, TM2.stepAux, outCfg, cfg]
  congr 1
  funext k
  cases k <;> rfl

@[simp] theorem initial_cons (M : BitMachine) (b : Bool) (out s c : Binary) :
    tick M (some (outCfg M .initial out (b :: s) [] c)) =
      some (outCfg M .initial (b :: out) s [] c) := by
  change some (TM2.stepAux (phaseProgram M .initial) _ _) = _
  simp [phaseProgram, TM2.stepAux, outCfg, cfg]
  simp [firstTape]

@[simp] theorem initial_nil (M : BitMachine) (out c : Binary) :
    tick M (some (outCfg M .initial out [] [] c)) =
      some (outCfg M .dispatch out [] [] c) := by
  change some (TM2.stepAux (phaseProgram M .initial) _ _) = _
  simp [phaseProgram, TM2.stepAux, outCfg, cfg]

@[simp] theorem dispatch_cons (M : BitMachine) (b : Bool) (out c : Binary) :
    tick M (some (outCfg M .dispatch out [] [] (b :: c))) =
      some (outCfg M .reverse out [] [] c) := by
  change some (TM2.stepAux (phaseProgram M .dispatch) _ _) = _
  simp [phaseProgram, TM2.stepAux, outCfg, cfg]
  congr 1
  funext k
  cases k <;> rfl

@[simp] theorem dispatch_nil (M : BitMachine) (out : Binary) :
    tick M (some (outCfg M .dispatch out [] [] [])) = some (doneCfg M out) := by
  change some (TM2.stepAux (phaseProgram M .dispatch) _ _) = _
  simp [phaseProgram, TM2.stepAux, cfg, doneCfg]
  congr 1
  funext k
  cases k <;> rfl

@[simp] theorem reverse_cons (M : BitMachine) (b : Bool) (out s c : Binary) :
    tick M (some (outCfg M .reverse (b :: out) s [] c)) =
      some (outCfg M .reverse out (b :: s) [] c) := by
  change some (TM2.stepAux (phaseProgram M .reverse) _ _) = _
  simp [phaseProgram, TM2.stepAux, outCfg, cfg]
  simp [firstTape]

@[simp] theorem reverse_nil (M : BitMachine) (s c : Binary) :
    tick M (some (outCfg M .reverse [] s [] c)) = some (inCfg M .copy [] s c) := by
  change some (TM2.stepAux (phaseProgram M .reverse) _ _) = _
  simp [phaseProgram, TM2.stepAux, inCfg, cfg]

@[simp] theorem copy_cons (M : BitMachine) (b : Bool) (input s c : Binary) :
    tick M (some (inCfg M .copy input (b :: s) c)) =
      some (inCfg M .copy (b :: input) s c) := by
  change some (TM2.stepAux (phaseProgram M .copy) _ _) = _
  simp [phaseProgram, TM2.stepAux, inCfg, cfg]
  simp [secondTape]

@[simp] theorem copy_nil (M : BitMachine) (input c : Binary) :
    tick M (some (inCfg M .copy input [] c)) = some (startCfg M input c) := by
  change some (TM2.stepAux (phaseProgram M .copy) _ _) = _
  simp [phaseProgram, TM2.stepAux, cfg, startCfg]

theorem parse_first (M : BitMachine) (xs out s rest c : Binary) :
    (tick M)^[xs.length + 1] (some (outCfg M .first out s (block xs ++ rest) c)) =
      some (outCfg M .second out (xs.reverse ++ s) rest c) := by
  induction xs generalizing s with
  | nil => simp [block]
  | cons b xs ih =>
      rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
      simpa [block] using ih (b :: s)

theorem parse_second (M : BitMachine) (xs out s rest c : Binary) :
    (tick M)^[xs.length + 1] (some (outCfg M .second out s (block xs ++ rest) c)) =
      some (outCfg M .initial out s rest (xs.reverse ++ c)) := by
  induction xs generalizing c with
  | nil => simp [block]
  | cons b xs ih =>
      rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
      simpa [block] using ih (b :: c)

theorem initial_pass (M : BitMachine) (out s c : Binary) :
    (tick M)^[s.length + 1] (some (outCfg M .initial out s [] c)) =
      some (outCfg M .dispatch (s.reverse ++ out) [] [] c) := by
  induction s generalizing out with
  | nil => simp
  | cons b s ih =>
      rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply, initial_cons, ih]
      simp

theorem prepare_exact (M : BitMachine) (input clock : Binary) :
    (tick M)^[2 * input.length + clock.length + 3]
      (some (outCfg M .first [] [] (block input ++ block clock) [])) =
      some (outCfg M .dispatch input [] [] clock.reverse) := by
  rw [show 2 * input.length + clock.length + 3 =
    (input.length + 1) + ((clock.length + 1) + (input.length + 1)) by omega,
    Function.iterate_add_apply (tick M) (input.length + 1),
    Function.iterate_add_apply (tick M) (clock.length + 1), parse_first]
  have h := parse_second M clock [] input.reverse [] []
  simp only [List.append_nil] at h ⊢
  rw [h]
  simpa using initial_pass M [] input.reverse clock.reverse

theorem reverse_pass (M : BitMachine) (out s c : Binary) :
    (tick M)^[out.length + 1] (some (outCfg M .reverse out s [] c)) =
      some (inCfg M .copy [] (out.reverse ++ s) c) := by
  induction out generalizing s with
  | nil => simp
  | cons b out ih =>
      rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply, reverse_cons, ih]
      simp

theorem copy_pass (M : BitMachine) (input s c : Binary) :
    (tick M)^[s.length + 1] (some (inCfg M .copy input s c)) =
      some (startCfg M (s.reverse ++ input) c) := by
  induction s generalizing input with
  | nil => simp
  | cons b s ih =>
      rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply, copy_cons, ih]
      simp

theorem transfer_exact (M : BitMachine) (input clock : Binary) :
    (tick M)^[2 * input.length + 2] (some (outCfg M .reverse input [] [] clock)) =
      some (startCfg M input clock) := by
  rw [show 2 * input.length + 2 = (input.length + 1) + (input.length + 1) by omega,
    Function.iterate_add_apply, reverse_pass]
  simpa using copy_pass M [] input.reverse clock

end AdditiveDichotomyRebuild.BitMachineIterationCore
