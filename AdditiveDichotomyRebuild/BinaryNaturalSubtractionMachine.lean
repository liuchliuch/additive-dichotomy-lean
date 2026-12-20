import AdditiveDichotomyRebuild.BinaryNaturalSubtractionCore

/-! Two-stack finite borrow machine. Underflow clears the reversed result;
otherwise high zeros are removed and the canonical little-endian result is
restored. All inputs have a complete trace and a linear bound. -/
namespace AdditiveDichotomyRebuild.BinaryNaturalSubtraction

open ComputationalBitModel BinaryAdditionMachine Turing TM2 TM2.Stmt
open BinaryCodecMachine (tape)
open BinaryNaturalMultiplication (trimHigh trimSteps trimSteps_le trimHigh_length canonicalize)
set_option backward.isDefEq.respectTransparency false

inductive Label where
  | scan | clear | trim | restore
  deriving DecidableEq

instance : Fintype Label where
  elems := {.scan, .clear, .trim, .restore}
  complete l := by cases l <;> simp

abbrev Register := Bool × Option Bool × Option Bool
def reg (borrow : Bool) : Register := (borrow, none, none)
abbrev Statement := TM2.Stmt (fun _ : Bool => Bool) Label Register

def finish (next : Option Label) : Statement :=
  load (fun _ => reg false) (match next with | none => halt | some l => goto (fun _ => l))

def program : Label → Statement
  | .scan =>
      pop false (fun s a => (s.1, a, none))
        (branch (fun s => s.2.1.isSome)
          (pop false (fun s b => (s.1, s.2.1, b))
            (push true (fun s => differenceBit (s.2.1.getD false) (s.2.2.getD false) s.1)
              (load (fun s => reg (nextBorrow (s.2.1.getD false) (s.2.2.getD false) s.1))
                (goto (fun _ => .scan)))))
          (branch Prod.fst (finish (some .clear)) (finish (some .trim))))
  | .clear =>
      pop true (fun _ b => (false, b, none))
        (branch (fun s => s.2.1.isSome) (finish (some .clear)) (finish none))
  | .trim =>
      pop true (fun _ b => (false, b, none))
        (branch (fun s => s.2.1.isSome)
          (branch (fun s => s.2.1.getD false)
            (push true (fun _ => true) (finish (some .restore))) (finish (some .trim)))
          (finish (some .restore)))
  | .restore =>
      pop true (fun _ b => (false, b, none))
        (branch (fun s => s.2.1.isSome)
          (push false (fun s => s.2.1.getD false) (finish (some .restore)))
          (finish none))

def tm : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := false
  Γ _ := Bool
  Λ := Label
  main := .scan
  σ := Register
  initialState := reg false
  m := program

def machine : BitMachine where
  machine := { tm := tm, inputAlphabet := Equiv.refl Bool, outputAlphabet := Equiv.refl Bool }
  finiteAlphabet _ := inferInstanceAs (Finite Bool)

def cfg (label : Option Label) (borrow : Bool) (io scratch : Binary) : tm.Cfg :=
  ⟨label, reg borrow, tape io scratch⟩

def tick (c : Option tm.Cfg) : Option tm.Cfg := c.bind tm.step

macro "subtraction_step" : tactic => `(tactic|
  simp [tick, cfg, tm, program, finish, reg, FinTM2.step, TM2.step, TM2.stepAux])

@[simp] theorem tick_scan_pair (a b borrow : Bool) (bits acc : Binary) :
    tick (some (cfg (some .scan) borrow (a :: b :: bits) acc)) =
      some (cfg (some .scan) (nextBorrow a b borrow) bits (differenceBit a b borrow :: acc)) := by
  subtraction_step

@[simp] theorem tick_scan_singleton (a borrow : Bool) (acc : Binary) :
    tick (some (cfg (some .scan) borrow [a] acc)) =
      some (cfg (some .scan) (nextBorrow a false borrow) [] (differenceBit a false borrow :: acc)) := by
  subtraction_step

@[simp] theorem tick_scan_nil (borrow : Bool) (acc : Binary) :
    tick (some (cfg (some .scan) borrow [] acc)) =
      some (cfg (some (if borrow then .clear else .trim)) false [] acc) := by
  cases borrow <;> subtraction_step

@[simp] theorem tick_clear_cons (b : Bool) (xs : Binary) :
    tick (some (cfg (some .clear) false [] (b :: xs))) =
      some (cfg (some .clear) false [] xs) := by subtraction_step

@[simp] theorem tick_clear_nil :
    tick (some (cfg (some .clear) false [] [])) = some (cfg none false [] []) := by subtraction_step

@[simp] theorem tick_trim_false (xs : Binary) :
    tick (some (cfg (some .trim) false [] (false :: xs))) =
      some (cfg (some .trim) false [] xs) := by subtraction_step

@[simp] theorem tick_trim_true (xs : Binary) :
    tick (some (cfg (some .trim) false [] (true :: xs))) =
      some (cfg (some .restore) false [] (true :: xs)) := by subtraction_step

@[simp] theorem tick_trim_nil :
    tick (some (cfg (some .trim) false [] [])) =
      some (cfg (some .restore) false [] []) := by subtraction_step

@[simp] theorem tick_restore_cons (b : Bool) (io xs : Binary) :
    tick (some (cfg (some .restore) false io (b :: xs))) =
      some (cfg (some .restore) false (b :: io) xs) := by subtraction_step

@[simp] theorem tick_restore_nil (io : Binary) :
    tick (some (cfg (some .restore) false io [])) = some (cfg none false io []) := by subtraction_step

theorem scan_run (bits acc : Binary) (borrow : Bool) :
    tick^[addSteps bits] (some (cfg (some .scan) borrow bits acc)) =
      some (cfg (some (if (subtractRaw borrow bits).2 then .clear else .trim)) false []
        ((subtractRaw borrow bits).1.reverse ++ acc)) := by
  induction bits using List.twoStepInduction generalizing borrow acc with
  | nil => cases borrow <;> simp [addSteps, subtractRaw]
  | singleton a =>
      rw [addSteps, show 2 = 1 + 1 by rfl, Function.iterate_succ_apply, tick_scan_singleton]
      simp [subtractRaw]
  | cons_cons a b rest ih _ =>
      rw [addSteps, Function.iterate_succ_apply, tick_scan_pair, ih]
      simp [subtractRaw, List.append_assoc]

theorem clear_pass (xs : Binary) :
    tick^[xs.length + 1] (some (cfg (some .clear) false [] xs)) = some (cfg none false [] []) := by
  induction xs with
  | nil => simp
  | cons b xs ih =>
      rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply, tick_clear_cons, ih]

theorem trim_pass (xs : Binary) :
    tick^[trimSteps xs] (some (cfg (some .trim) false [] xs)) =
      some (cfg (some .restore) false [] (trimHigh xs)) := by
  induction xs with
  | nil => simp [trimSteps, trimHigh]
  | cons b xs ih =>
      cases b
      · rw [trimSteps, Function.iterate_succ_apply, tick_trim_false, ih]
        rfl
      · simp [trimSteps, trimHigh]

theorem restore_pass (xs io : Binary) :
    tick^[xs.length + 1] (some (cfg (some .restore) false io xs)) =
      some (cfg none false (xs.reverse ++ io) []) := by
  induction xs generalizing io with
  | nil => simp
  | cons b xs ih =>
      rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply, tick_restore_cons, ih]
      simp

def runtime (bits : Binary) : ℕ :=
  let r := subtractRaw false bits
  if r.2 then r.1.length + 1 + addSteps bits
  else ((trimHigh r.1.reverse).length + 1) + (trimSteps r.1.reverse + addSteps bits)

theorem runtime_le (bits : Binary) : runtime bits ≤ 3 * bits.length + 3 := by
  have hlen := subtractRaw_length bits false
  have hr := rounds_le bits
  have ha := addSteps_le bits
  have ht := trimSteps_le (subtractRaw false bits).1.reverse
  have hh := trimHigh_length (subtractRaw false bits).1.reverse
  simp only [List.length_reverse] at ht hh
  dsimp only [runtime]
  split_ifs <;> omega

theorem run_total (bits : Binary) :
    tick^[runtime bits] (some (cfg (some .scan) false bits [])) =
      some (cfg none false (rawSubtract bits) []) := by
  have hs := scan_run bits [] false
  simp only [List.append_nil] at hs
  dsimp only [runtime, rawSubtract]
  cases h : (subtractRaw false bits).2 with
  | false =>
      simp only [h, Bool.false_eq_true, ite_false] at hs ⊢
      rw [Function.iterate_add_apply,
        Function.iterate_add_apply tick (trimSteps (subtractRaw false bits).1.reverse),
        hs, trim_pass, restore_pass]
      simp [canonicalize]
  | true =>
      simp only [h, ite_true] at hs ⊢
      rw [Function.iterate_add_apply, hs]
      simpa using clear_pass (subtractRaw false bits).1.reverse

@[simp] theorem init_eq (bits : Binary) :
    initList tm bits = cfg (some .scan) false bits [] := by
  unfold initList cfg
  congr 1
  funext b
  cases b <;> rfl

@[simp] theorem halt_eq (bits : Binary) : haltList tm bits = cfg none false bits [] := by
  unfold haltList cfg
  congr 1
  funext b
  cases b <;> rfl

def outputsWithin (bits : Binary) :
    machine.OutputsWithin bits (rawSubtract bits) (3 * bits.length + 3) where
  steps := runtime bits
  evals_in_steps := by
    change tick^[runtime bits] (some (initList tm (bits.map id))) =
      some (haltList tm ((rawSubtract bits).map id))
    simp only [List.map_id_fun]
    dsimp only [id]
    rw [init_eq, halt_eq]
    exact run_total bits
  steps_le_m := runtime_le bits

theorem bitPolyTime_rawSubtract : BitPolyTime rawSubtract := by
  refine ⟨machine, 3 * Polynomial.X + 3, ?_⟩
  intro bits
  simpa using (show Nonempty (machine.OutputsWithin bits (rawSubtract bits)
    (3 * bits.length + 3)) from ⟨outputsWithin bits⟩)

end AdditiveDichotomyRebuild.BinaryNaturalSubtraction
