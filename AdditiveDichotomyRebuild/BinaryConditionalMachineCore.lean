import AdditiveDichotomyRebuild.RationalToDyadicFlatten
import AdditiveDichotomyRebuild.BinaryNaturalDivisionPrimitives

/-! Two literal finite machines for conditional output and finite head
tests. Every discarded input bit is physically popped. Both machines
return to the initial register value on halt, including malformed inputs. -/
namespace AdditiveDichotomyRebuild.BinaryConditionalMachine

open ComputationalBitModel Turing TM2 TM2.Stmt
set_option backward.isDefEq.respectTransparency false

namespace Guard

abbrev Statement := TM2.Stmt (fun _ : Unit => Bool) Bool (Option Bool)

def program (keep : Bool) : Bool → Statement
  | true => pop () (fun _ b => b)
      (branch (fun b => decide (b = some keep))
        (load (fun _ => none) halt)
        (load (fun _ => none) (goto (fun _ => false))))
  | false => pop () (fun _ b => b)
      (branch Option.isSome
        (load (fun _ => none) (goto (fun _ => false)))
        (load (fun _ => none) halt))

def tm (keep : Bool) : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ _ := Bool
  Λ := Bool
  main := true
  σ := Option Bool
  initialState := none
  m := program keep

def machine (keep : Bool) : BitMachine where
  machine := { tm := tm keep, inputAlphabet := Equiv.refl Bool, outputAlphabet := Equiv.refl Bool }
  finiteAlphabet _ := inferInstanceAs (Finite Bool)

def cfg (keep : Bool) (label : Option Bool) (bits : Binary) : (tm keep).Cfg :=
  ⟨label, none, fun _ => bits⟩

def tick (keep : Bool) (c : Option (tm keep).Cfg) : Option (tm keep).Cfg := c.bind (tm keep).step

@[simp] theorem tick_start_nil (keep : Bool) :
    tick keep (some (cfg keep (some true) [])) = some (cfg keep (some false) []) := by
  simp [tick, cfg, tm, program, FinTM2.step, TM2.step, TM2.stepAux]

@[simp] theorem tick_start_cons (keep b : Bool) (bits : Binary) :
    tick keep (some (cfg keep (some true) (b :: bits))) =
      some (cfg keep (if b = keep then none else some false) bits) := by
  by_cases h : b = keep <;>
    simp [tick, cfg, tm, program, FinTM2.step, TM2.step, TM2.stepAux, h]

@[simp] theorem tick_clear_cons (keep b : Bool) (bits : Binary) :
    tick keep (some (cfg keep (some false) (b :: bits))) =
      some (cfg keep (some false) bits) := by
  simp [tick, cfg, tm, program, FinTM2.step, TM2.step, TM2.stepAux]

@[simp] theorem tick_clear_nil (keep : Bool) :
    tick keep (some (cfg keep (some false) [])) = some (cfg keep none []) := by
  simp [tick, cfg, tm, program, FinTM2.step, TM2.step, TM2.stepAux]

theorem clear_pass (keep : Bool) (bits : Binary) :
    (tick keep)^[bits.length + 1] (some (cfg keep (some false) bits)) = some (cfg keep none []) := by
  induction bits with
  | nil => simp
  | cons b bits ih =>
      rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply, tick_clear_cons, ih]

def output (keep : Bool) (bits : Binary) : Binary :=
  if bits.head? = some keep then bits.tail else []

theorem run_total (keep : Bool) (bits : Binary) :
    ∃ steps ≤ bits.length + 2,
      (tick keep)^[steps] (some (cfg keep (some true) bits)) = some (cfg keep none (output keep bits)) := by
  cases bits with
  | nil =>
      refine ⟨2, by simp, ?_⟩
      simp [Function.iterate_succ_apply, output]
  | cons b bits =>
      by_cases h : b = keep
      · refine ⟨1, by simp, ?_⟩
        simp [output, h]
      · refine ⟨bits.length + 2, by simp, ?_⟩
        rw [show bits.length + 2 = (bits.length + 1) + 1 by omega,
          Function.iterate_succ_apply, tick_start_cons, ite_eq_right h, clear_pass]
        simp [output, h]

@[simp] theorem init_eq (keep : Bool) (bits : Binary) :
    initList (tm keep) bits = cfg keep (some true) bits := by
  unfold initList cfg
  congr 1

@[simp] theorem halt_eq (keep : Bool) (bits : Binary) :
    haltList (tm keep) bits = cfg keep none bits := by
  unfold haltList cfg
  congr 1

theorem bitPolyTime_output (keep : Bool) : BitPolyTime (output keep) := by
  refine ⟨machine keep, Polynomial.X + 2, ?_⟩
  intro bits
  obtain ⟨steps, hs, hr⟩ := run_total keep bits
  refine ⟨{ steps := steps, steps_le_m := by simpa using hs, evals_in_steps := ?_ }⟩
  change (tick keep)^[steps] (some (initList (tm keep) (bits.map id))) =
    some (haltList (tm keep) ((output keep bits).map id))
  simpa only [List.map_id_fun, id_eq, init_eq, halt_eq] using hr

@[simp] theorem output_cons (keep b : Bool) (bits : Binary) :
    output keep (b :: bits) = if b = keep then bits else [] := by simp [output]

end Guard

namespace HeadTest

abbrev Statement := TM2.Stmt (fun _ : Unit => Bool) Bool (Bool × Bool)

def program (test : Option Bool → Bool) : Bool → Statement
  | true => pop () (fun _ b => (test b, false)) (goto (fun _ => false))
  | false => pop () (fun s b => (s.1, b.isSome))
      (branch Prod.snd
        (load (fun s => (s.1, false)) (goto (fun _ => false)))
        (push () Prod.fst (load (fun _ => (false, false)) halt)))

def tm (test : Option Bool → Bool) : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ _ := Bool
  Λ := Bool
  main := true
  σ := Bool × Bool
  initialState := (false, false)
  m := program test

def machine (test : Option Bool → Bool) : BitMachine where
  machine := { tm := tm test, inputAlphabet := Equiv.refl Bool, outputAlphabet := Equiv.refl Bool }
  finiteAlphabet _ := inferInstanceAs (Finite Bool)

def cfg (test : Option Bool → Bool) (label : Option Bool) (flag : Bool) (bits : Binary) : (tm test).Cfg :=
  ⟨label, (flag, false), fun _ => bits⟩

def tick (test : Option Bool → Bool) (c : Option (tm test).Cfg) : Option (tm test).Cfg :=
  c.bind (tm test).step

@[simp] theorem tick_start (test : Option Bool → Bool) (bits : Binary) :
    tick test (some (cfg test (some true) false bits)) =
      some (cfg test (some false) (test bits.head?) bits.tail) := by
  simp [tick, cfg, tm, program, FinTM2.step, TM2.step, TM2.stepAux]

@[simp] theorem tick_clear_cons (test : Option Bool → Bool) (flag b : Bool) (bits : Binary) :
    tick test (some (cfg test (some false) flag (b :: bits))) =
      some (cfg test (some false) flag bits) := by
  simp [tick, cfg, tm, program, FinTM2.step, TM2.step, TM2.stepAux]

@[simp] theorem tick_clear_nil (test : Option Bool → Bool) (flag : Bool) :
    tick test (some (cfg test (some false) flag [])) = some (cfg test none false [flag]) := by
  simp [tick, cfg, tm, program, FinTM2.step, TM2.step, TM2.stepAux]

theorem clear_pass (test : Option Bool → Bool) (flag : Bool) (bits : Binary) :
    (tick test)^[bits.length + 1] (some (cfg test (some false) flag bits)) =
      some (cfg test none false [flag]) := by
  induction bits with
  | nil => simp
  | cons b bits ih =>
      rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply, tick_clear_cons, ih]

theorem run_total (test : Option Bool → Bool) (bits : Binary) :
    (tick test)^[bits.tail.length + 2] (some (cfg test (some true) false bits)) =
      some (cfg test none false [test bits.head?]) := by
  rw [show bits.tail.length + 2 = (bits.tail.length + 1) + 1 by omega,
    Function.iterate_succ_apply, tick_start, clear_pass]

@[simp] theorem init_eq (test : Option Bool → Bool) (bits : Binary) :
    initList (tm test) bits = cfg test (some true) false bits := by
  unfold initList cfg
  congr 1

@[simp] theorem halt_eq (test : Option Bool → Bool) (bits : Binary) :
    haltList (tm test) bits = cfg test none false bits := by
  unfold haltList cfg
  congr 1

theorem bitPolyTime_output (test : Option Bool → Bool) :
    BitPolyTime (fun bits : Binary => [test bits.head?]) := by
  refine ⟨machine test, Polynomial.X + 2, ?_⟩
  intro bits
  refine ⟨{ steps := bits.tail.length + 2, evals_in_steps := ?_, steps_le_m := ?_ }⟩
  · change (tick test)^[bits.tail.length + 2] (some (initList (tm test) (bits.map id))) =
      some (haltList (tm test) ([test bits.head?].map id))
    simpa only [List.map_id_fun, id_eq, init_eq, halt_eq] using run_total test bits
  · simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_ofNat, List.length_tail]
    omega

end HeadTest

theorem bitPolyTime_isEmpty : BitPolyTime (fun bits : Binary => [bits.isEmpty]) := by
  have h := HeadTest.bitPolyTime_output Option.isNone
  have he : (fun bits : Binary => [bits.head?.isNone]) = (fun bits : Binary => [bits.isEmpty]) := by
    funext bits
    cases bits <;> rfl
  rw [he] at h
  exact h

theorem bitPolyTime_headEq (b : Bool) :
    BitPolyTime (fun bits : Binary => [decide (bits.head? = some b)]) :=
  HeadTest.bitPolyTime_output (fun head => decide (head = some b))

end AdditiveDichotomyRebuild.BinaryConditionalMachine
