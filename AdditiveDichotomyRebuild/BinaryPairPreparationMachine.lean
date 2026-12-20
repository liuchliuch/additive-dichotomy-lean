import AdditiveDichotomyRebuild.BinaryPairPreparationCore

/-! A three-stack finite machine for two escaped blocks, materialization of
implicit leading one bits, and padded two-lane interleaving. -/
namespace AdditiveDichotomyRebuild.BinaryPairPreparation

open ComputationalBitModel Turing TM2 TM2.Stmt
open BinaryAdditionMachine (interleave interleave_length)
open BinaryDuplicatePairMachine (Port tape)
set_option backward.isDefEq.respectTransparency false

inductive Label where
  | first | normalizeFirst | second | normalizeSecond | clear
  | restoreFirst | restoreSecond | interleave | restoreOutput | rejectFirst | rejectSecond
  deriving DecidableEq

instance : Fintype Label where
  elems := {.first, .normalizeFirst, .second, .normalizeSecond, .clear,
    .restoreFirst, .restoreSecond, .interleave, .restoreOutput, .rejectFirst, .rejectSecond}
  complete l := by cases l <;> simp

abbrev Register := Option Bool × Option Bool
def cleared : Register := (none, none)
abbrev Statement := TM2.Stmt (fun _ : Port => Bool) Label Register

def finish (next : Option Label) : Statement :=
  load (fun _ => cleared) (match next with | none => halt | some l => goto (fun _ => l))

def parser (port : Port) (loop success : Label) : Statement :=
  pop .io (fun _ b => (b, none))
    (branch (fun s => s.1.isSome)
      (branch (fun s => s.1.getD false)
        (finish (some success))
        (pop .io (fun _ b => (b, none))
          (branch (fun s => s.1.isSome)
            (push port (fun s => s.1.getD false) (finish (some loop)))
            (finish (some .rejectFirst)))))
      (finish (some .rejectFirst)))

def normalizer (port : Port) (next : Label) : Statement :=
  pop port (fun _ b => (b, none))
    (branch (fun s => s.1.isSome)
      (push port (fun s => s.1.getD false)
        (branch (fun s => s.1.getD false)
          (finish (some next))
          (push port (fun _ => true) (finish (some next)))))
      (finish (some next)))

def mover (sourcePort targetPort : Port) (loop : Label) (next : Option Label) : Statement :=
  pop sourcePort (fun _ b => (b, none))
    (branch (fun s => s.1.isSome)
      (push targetPort (fun s => s.1.getD false) (finish (some loop)))
      (finish next))

def clearer (port : Port) (loop : Label) (next : Option Label) : Statement :=
  pop port (fun _ b => (b, none))
    (branch (fun s => s.1.isSome) (finish (some loop)) (finish next))

def program : Label → Statement
  | .first => parser .first .first .normalizeFirst
  | .normalizeFirst => normalizer .first .second
  | .second => parser .second .second .normalizeSecond
  | .normalizeSecond => normalizer .second .clear
  | .clear => clearer .io .clear (some .restoreFirst)
  | .restoreFirst => mover .first .io .restoreFirst (some .restoreSecond)
  | .restoreSecond => mover .second .first .restoreSecond (some .interleave)
  | .interleave =>
      pop .io (fun _ a => (a, none))
        (pop .first (fun s b => (s.1, b))
          (branch (fun s => s.1.isSome || s.2.isSome)
            (push .second (fun s => s.1.getD false)
              (push .second (fun s => s.2.getD false) (finish (some .interleave))))
            (finish (some .restoreOutput))))
  | .restoreOutput => mover .second .io .restoreOutput none
  | .rejectFirst => clearer .first .rejectFirst (some .rejectSecond)
  | .rejectSecond => clearer .second .rejectSecond none

def tm : FinTM2 where
  K := Port
  k₀ := .io
  k₁ := .io
  Γ _ := Bool
  Λ := Label
  main := .first
  σ := Register
  initialState := cleared
  m := program

def machine : BitMachine where
  machine := { tm := tm, inputAlphabet := Equiv.refl Bool, outputAlphabet := Equiv.refl Bool }
  finiteAlphabet _ := inferInstanceAs (Finite Bool)

def cfg (label : Option Label) (out first second : Binary) : tm.Cfg :=
  ⟨label, cleared, tape out first second⟩

def tick (c : Option tm.Cfg) : Option tm.Cfg := c.bind tm.step

@[simp] theorem tick_first_pair (b : Bool) (bits a c : Binary) :
    tick (some (cfg (some .first) (false :: b :: bits) a c)) =
      some (cfg (some .first) bits (b :: a) c) := by
  change some (TM2.stepAux (program .first) cleared (tape _ _ _)) = _
  simp [program, parser, finish, cleared, TM2.stepAux, cfg]

@[simp] theorem tick_first_end (bits a c : Binary) :
    tick (some (cfg (some .first) (true :: bits) a c)) =
      some (cfg (some .normalizeFirst) bits a c) := by
  change some (TM2.stepAux (program .first) cleared (tape _ _ _)) = _
  simp [program, parser, finish, cleared, TM2.stepAux, cfg]

@[simp] theorem tick_first_nil (a c : Binary) :
    tick (some (cfg (some .first) [] a c)) = some (cfg (some .rejectFirst) [] a c) := by
  change some (TM2.stepAux (program .first) cleared (tape _ _ _)) = _
  simp [program, parser, finish, cleared, TM2.stepAux, cfg]

@[simp] theorem tick_first_dangling (a c : Binary) :
    tick (some (cfg (some .first) [false] a c)) = some (cfg (some .rejectFirst) [] a c) := by
  change some (TM2.stepAux (program .first) cleared (tape _ _ _)) = _
  simp [program, parser, finish, cleared, TM2.stepAux, cfg]

@[simp] theorem tick_second_pair (b : Bool) (bits a c : Binary) :
    tick (some (cfg (some .second) (false :: b :: bits) a c)) =
      some (cfg (some .second) bits a (b :: c)) := by
  change some (TM2.stepAux (program .second) cleared (tape _ _ _)) = _
  simp [program, parser, finish, cleared, TM2.stepAux, cfg]

@[simp] theorem tick_second_end (bits a c : Binary) :
    tick (some (cfg (some .second) (true :: bits) a c)) =
      some (cfg (some .normalizeSecond) bits a c) := by
  change some (TM2.stepAux (program .second) cleared (tape _ _ _)) = _
  simp [program, parser, finish, cleared, TM2.stepAux, cfg]

@[simp] theorem tick_second_nil (a c : Binary) :
    tick (some (cfg (some .second) [] a c)) = some (cfg (some .rejectFirst) [] a c) := by
  change some (TM2.stepAux (program .second) cleared (tape _ _ _)) = _
  simp [program, parser, finish, cleared, TM2.stepAux, cfg]

@[simp] theorem tick_second_dangling (a c : Binary) :
    tick (some (cfg (some .second) [false] a c)) = some (cfg (some .rejectFirst) [] a c) := by
  change some (TM2.stepAux (program .second) cleared (tape _ _ _)) = _
  simp [program, parser, finish, cleared, TM2.stepAux, cfg]

theorem first_parse (bits acc other : Binary) :
    tick^[parseSteps bits] (some (cfg (some .first) bits acc other)) =
      some (cfg (some (if (parse bits acc).ok then .normalizeFirst else .rejectFirst))
        (parse bits acc).remainder (parse bits acc).reversed other) := by
  induction bits using List.twoStepInduction generalizing acc with
  | nil => simp [parseSteps, parse]
  | singleton b => cases b <;> simp [parseSteps, parse]
  | cons_cons a b tail ih _ =>
      cases a
      · rw [parseSteps, Function.iterate_succ_apply, tick_first_pair, ih]
        rfl
      · simp [parseSteps, parse]

theorem second_parse (bits acc other : Binary) :
    tick^[parseSteps bits] (some (cfg (some .second) bits other acc)) =
      some (cfg (some (if (parse bits acc).ok then .normalizeSecond else .rejectFirst))
        (parse bits acc).remainder other (parse bits acc).reversed) := by
  induction bits using List.twoStepInduction generalizing acc with
  | nil => simp [parseSteps, parse]
  | singleton b => cases b <;> simp [parseSteps, parse]
  | cons_cons a b tail ih _ =>
      cases a
      · rw [parseSteps, Function.iterate_succ_apply, tick_second_pair, ih]
        rfl
      · simp [parseSteps, parse]

@[simp] theorem tick_normalize_first (out a b : Binary) :
    tick (some (cfg (some .normalizeFirst) out a b)) =
      some (cfg (some .second) out (normalizeReverse a) b) := by
  cases a with
  | nil =>
      change some (TM2.stepAux (program .normalizeFirst) cleared (tape _ _ _)) = _
      simp [program, normalizer, finish, cleared, TM2.stepAux, cfg, normalizeReverse]
  | cons c a =>
      cases c <;>
        change some (TM2.stepAux (program .normalizeFirst) cleared (tape _ _ _)) = _ <;>
        simp [program, normalizer, finish, cleared, TM2.stepAux, cfg, normalizeReverse]

@[simp] theorem tick_normalize_second (out a b : Binary) :
    tick (some (cfg (some .normalizeSecond) out a b)) =
      some (cfg (some .clear) out a (normalizeReverse b)) := by
  cases b with
  | nil =>
      change some (TM2.stepAux (program .normalizeSecond) cleared (tape _ _ _)) = _
      simp [program, normalizer, finish, cleared, TM2.stepAux, cfg, normalizeReverse]
  | cons c b =>
      cases c <;>
        change some (TM2.stepAux (program .normalizeSecond) cleared (tape _ _ _)) = _ <;>
        simp [program, normalizer, finish, cleared, TM2.stepAux, cfg, normalizeReverse]

@[simp] theorem tick_clear_cons (b : Bool) (xs a c : Binary) :
    tick (some (cfg (some .clear) (b :: xs) a c)) = some (cfg (some .clear) xs a c) := by
  change some (TM2.stepAux (program .clear) cleared (tape _ _ _)) = _
  simp [program, clearer, finish, cleared, TM2.stepAux, cfg]

@[simp] theorem tick_clear_nil (a c : Binary) :
    tick (some (cfg (some .clear) [] a c)) = some (cfg (some .restoreFirst) [] a c) := by
  change some (TM2.stepAux (program .clear) cleared (tape _ _ _)) = _
  simp [program, clearer, finish, cleared, TM2.stepAux, cfg]

@[simp] theorem tick_restoreFirst_cons (b : Bool) (out xs c : Binary) :
    tick (some (cfg (some .restoreFirst) out (b :: xs) c)) =
      some (cfg (some .restoreFirst) (b :: out) xs c) := by
  change some (TM2.stepAux (program .restoreFirst) cleared (tape _ _ _)) = _
  simp [program, mover, finish, cleared, TM2.stepAux, cfg]

@[simp] theorem tick_restoreFirst_nil (out c : Binary) :
    tick (some (cfg (some .restoreFirst) out [] c)) =
      some (cfg (some .restoreSecond) out [] c) := by
  change some (TM2.stepAux (program .restoreFirst) cleared (tape _ _ _)) = _
  simp [program, mover, finish, cleared, TM2.stepAux, cfg]

@[simp] theorem tick_restoreSecond_cons (b : Bool) (out a xs : Binary) :
    tick (some (cfg (some .restoreSecond) out a (b :: xs))) =
      some (cfg (some .restoreSecond) out (b :: a) xs) := by
  change some (TM2.stepAux (program .restoreSecond) cleared (tape _ _ _)) = _
  simp [program, mover, finish, cleared, TM2.stepAux, cfg]

@[simp] theorem tick_restoreSecond_nil (out a : Binary) :
    tick (some (cfg (some .restoreSecond) out a [])) =
      some (cfg (some .interleave) out a []) := by
  change some (TM2.stepAux (program .restoreSecond) cleared (tape _ _ _)) = _
  simp [program, mover, finish, cleared, TM2.stepAux, cfg]

@[simp] theorem tick_interleave_pair (a b : Bool) (as bs acc : Binary) :
    tick (some (cfg (some .interleave) (a :: as) (b :: bs) acc)) =
      some (cfg (some .interleave) as bs (b :: a :: acc)) := by
  change some (TM2.stepAux (program .interleave) cleared (tape _ _ _)) = _
  simp [program, finish, cleared, TM2.stepAux, cfg]

@[simp] theorem tick_interleave_left (a : Bool) (as acc : Binary) :
    tick (some (cfg (some .interleave) (a :: as) [] acc)) =
      some (cfg (some .interleave) as [] (false :: a :: acc)) := by
  change some (TM2.stepAux (program .interleave) cleared (tape _ _ _)) = _
  simp [program, finish, cleared, TM2.stepAux, cfg]

@[simp] theorem tick_interleave_right (b : Bool) (bs acc : Binary) :
    tick (some (cfg (some .interleave) [] (b :: bs) acc)) =
      some (cfg (some .interleave) [] bs (b :: false :: acc)) := by
  change some (TM2.stepAux (program .interleave) cleared (tape _ _ _)) = _
  simp [program, finish, cleared, TM2.stepAux, cfg]

@[simp] theorem tick_interleave_nil (acc : Binary) :
    tick (some (cfg (some .interleave) [] [] acc)) =
      some (cfg (some .restoreOutput) [] [] acc) := by
  change some (TM2.stepAux (program .interleave) cleared (tape _ _ _)) = _
  simp [program, finish, cleared, TM2.stepAux, cfg]

@[simp] theorem tick_restoreOutput_cons (b : Bool) (out a xs : Binary) :
    tick (some (cfg (some .restoreOutput) out a (b :: xs))) =
      some (cfg (some .restoreOutput) (b :: out) a xs) := by
  change some (TM2.stepAux (program .restoreOutput) cleared (tape _ _ _)) = _
  simp [program, mover, finish, cleared, TM2.stepAux, cfg]

@[simp] theorem tick_restoreOutput_nil (out a : Binary) :
    tick (some (cfg (some .restoreOutput) out a [])) = some (cfg none out a []) := by
  change some (TM2.stepAux (program .restoreOutput) cleared (tape _ _ _)) = _
  simp [program, mover, finish, cleared, TM2.stepAux, cfg]

@[simp] theorem tick_rejectFirst_cons (b : Bool) (xs c : Binary) :
    tick (some (cfg (some .rejectFirst) [] (b :: xs) c)) =
      some (cfg (some .rejectFirst) [] xs c) := by
  change some (TM2.stepAux (program .rejectFirst) cleared (tape _ _ _)) = _
  simp [program, clearer, finish, cleared, TM2.stepAux, cfg]

@[simp] theorem tick_rejectFirst_nil (c : Binary) :
    tick (some (cfg (some .rejectFirst) [] [] c)) =
      some (cfg (some .rejectSecond) [] [] c) := by
  change some (TM2.stepAux (program .rejectFirst) cleared (tape _ _ _)) = _
  simp [program, clearer, finish, cleared, TM2.stepAux, cfg]

@[simp] theorem tick_rejectSecond_cons (b : Bool) (xs : Binary) :
    tick (some (cfg (some .rejectSecond) [] [] (b :: xs))) =
      some (cfg (some .rejectSecond) [] [] xs) := by
  change some (TM2.stepAux (program .rejectSecond) cleared (tape _ _ _)) = _
  simp [program, clearer, finish, cleared, TM2.stepAux, cfg]

@[simp] theorem tick_rejectSecond_nil :
    tick (some (cfg (some .rejectSecond) [] [] [])) = some (cfg none [] [] []) := by
  change some (TM2.stepAux (program .rejectSecond) cleared (tape _ _ _)) = _
  simp [program, clearer, finish, cleared, TM2.stepAux, cfg]

theorem clear_pass (xs a b : Binary) :
    tick^[xs.length + 1] (some (cfg (some .clear) xs a b)) =
      some (cfg (some .restoreFirst) [] a b) := by
  induction xs with
  | nil => simp
  | cons c xs ih =>
      rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply, tick_clear_cons, ih]

theorem restoreFirst_pass (xs out b : Binary) :
    tick^[xs.length + 1] (some (cfg (some .restoreFirst) out xs b)) =
      some (cfg (some .restoreSecond) (xs.reverse ++ out) [] b) := by
  induction xs generalizing out with
  | nil => simp
  | cons c xs ih =>
      rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply,
        tick_restoreFirst_cons, ih]
      simp

theorem restoreSecond_pass (xs out a : Binary) :
    tick^[xs.length + 1] (some (cfg (some .restoreSecond) out a xs)) =
      some (cfg (some .interleave) out (xs.reverse ++ a) []) := by
  induction xs generalizing a with
  | nil => simp
  | cons c xs ih =>
      rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply,
        tick_restoreSecond_cons, ih]
      simp

theorem restoreOutput_pass (xs out a : Binary) :
    tick^[xs.length + 1] (some (cfg (some .restoreOutput) out a xs)) =
      some (cfg none (xs.reverse ++ out) a []) := by
  induction xs generalizing out with
  | nil => simp
  | cons c xs ih =>
      rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply,
        tick_restoreOutput_cons, ih]
      simp

theorem rejectFirst_pass (xs b : Binary) :
    tick^[xs.length + 1] (some (cfg (some .rejectFirst) [] xs b)) =
      some (cfg (some .rejectSecond) [] [] b) := by
  induction xs with
  | nil => simp
  | cons c xs ih =>
      rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply,
        tick_rejectFirst_cons, ih]

theorem rejectSecond_pass (xs : Binary) :
    tick^[xs.length + 1] (some (cfg (some .rejectSecond) [] [] xs)) =
      some (cfg none [] [] []) := by
  induction xs with
  | nil => simp
  | cons c xs ih =>
      rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply,
        tick_rejectSecond_cons, ih]

def pairSteps : Binary → Binary → ℕ
  | [], [] => 1
  | _ :: as, [] => pairSteps as [] + 1
  | [], _ :: bs => pairSteps [] bs + 1
  | _ :: as, _ :: bs => pairSteps as bs + 1
termination_by as bs => as.length + bs.length

theorem pairSteps_le (as bs : Binary) : pairSteps as bs ≤ as.length + bs.length + 1 := by
  induction as, bs using interleave.induct with
  | case1 => simp [pairSteps]
  | case2 a as ih => simp only [pairSteps, List.length_cons, List.length_nil] at *; omega
  | case3 b bs ih => simp only [pairSteps, List.length_cons, List.length_nil] at *; omega
  | case4 a as b bs ih => simp only [pairSteps, List.length_cons] at *; omega

theorem interleave_pass (as bs acc : Binary) :
    tick^[pairSteps as bs] (some (cfg (some .interleave) as bs acc)) =
      some (cfg (some .restoreOutput) [] [] ((interleave as bs).reverse ++ acc)) := by
  induction as, bs using interleave.induct generalizing acc with
  | case1 => simp [pairSteps, interleave]
  | case2 a as ih =>
      rw [pairSteps, Function.iterate_succ_apply, tick_interleave_left, ih]
      simp [interleave, List.append_assoc]
  | case3 b bs ih =>
      rw [pairSteps, Function.iterate_succ_apply, tick_interleave_right, ih]
      simp [interleave, List.append_assoc]
  | case4 a as b bs ih =>
      rw [pairSteps, Function.iterate_succ_apply, tick_interleave_pair, ih]
      simp [interleave, List.append_assoc]

def finishSteps (suffix a b : Binary) : ℕ :=
  ((interleave a.reverse b.reverse).length + 1) +
    (pairSteps a.reverse b.reverse + (b.length + 1 + (a.length + 1 + (suffix.length + 1))))

theorem finish_run (suffix a b : Binary) :
    tick^[finishSteps suffix a b] (some (cfg (some .clear) suffix a b)) =
      some (cfg none (interleave a.reverse b.reverse) [] []) := by
  rw [finishSteps, Function.iterate_add_apply,
    Function.iterate_add_apply tick (pairSteps a.reverse b.reverse),
    Function.iterate_add_apply tick (b.length + 1),
    Function.iterate_add_apply tick (a.length + 1),
    clear_pass, restoreFirst_pass, restoreSecond_pass]
  simp only [List.append_nil]
  rw [interleave_pass]
  simp only [List.append_nil]
  simpa using restoreOutput_pass (interleave a.reverse b.reverse).reverse [] []

theorem finishSteps_le (suffix a b : Binary) :
    finishSteps suffix a b ≤ suffix.length + 4 * (a.length + b.length) + 5 := by
  have hp := pairSteps_le a.reverse b.reverse
  simp only [List.length_reverse] at hp
  simp only [finishSteps, interleave_length, List.length_reverse]
  omega

end AdditiveDichotomyRebuild.BinaryPairPreparation
