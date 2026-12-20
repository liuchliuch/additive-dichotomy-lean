import AdditiveDichotomyRebuild.BinaryCodecMachine

/-!
# A genuine finite machine appending a fixed binary suffix

The input is reversed into a scratch stack, the fixed suffix is written by
finitely many literal push statements, and the input is restored before it.
Every stack alphabet is Boolean. The operational bound is exactly `2*n+2`
TM2 label steps; each label is a fixed finite statement depending on the
fixed suffix, never on the input length.
-/
namespace AdditiveDichotomyRebuild.BinarySuffixMachine

open ComputationalBitModel
open Turing TM2 TM2.Stmt
open BinaryCodecMachine (tape)

abbrev Statement := TM2.Stmt (fun _ : Bool => Bool) Bool (Option Bool)

/-- A finite piece of program text, not a primitive operating on an entire
runtime list. The suffix is fixed when the machine is chosen. -/
def prepend : Binary → Statement → Statement
  | [], cont => cont
  | b :: bs, cont => prepend bs (push false (fun _ => b) cont)

theorem stepAux_prepend (bs : Binary) (cont : Statement) (state : Option Bool)
    (out scratch : Binary) :
    TM2.stepAux (prepend bs cont) state (tape out scratch) =
      TM2.stepAux cont state (tape (bs ++ out) scratch) := by
  induction bs generalizing cont out with
  | nil => rfl
  | cons b bs ih =>
      rw [prepend, ih]
      simp [TM2.stepAux]

def program (suffix : Binary) : Bool → Statement
  | false =>
      pop false (fun _ b => b)
        (branch Option.isSome
          (push true (fun b => b.getD false)
            (load (fun _ => none) (goto (fun _ => false))))
          (prepend suffix (goto (fun _ => true))))
  | true =>
      pop true (fun _ b => b)
        (branch Option.isSome
          (push false (fun b => b.getD false)
            (load (fun _ => none) (goto (fun _ => true))))
          halt)

def tm (suffix : Binary) : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := false
  Γ _ := Bool
  Λ := Bool
  main := false
  σ := Option Bool
  initialState := none
  m := program suffix

def machine (suffix : Binary) : BitMachine where
  machine :=
    { tm := tm suffix
      inputAlphabet := Equiv.refl Bool
      outputAlphabet := Equiv.refl Bool }
  finiteAlphabet _ := inferInstanceAs (Finite Bool)

def cfg (suffix : Binary) (label : Option Bool) (out scratch : Binary) :
    (tm suffix).Cfg := ⟨label, none, tape out scratch⟩

def tick (suffix : Binary) (c : Option (tm suffix).Cfg) :
    Option (tm suffix).Cfg := c.bind (tm suffix).step

@[simp] theorem tick_reverse_cons (suffix : Binary) (b : Bool) (xs ys : Binary) :
    tick suffix (some (cfg suffix (some false) (b :: xs) ys)) =
      some (cfg suffix (some false) xs (b :: ys)) := by
  change some (TM2.stepAux (program suffix false) none (tape (b :: xs) ys)) =
    some (⟨some false, none, tape xs (b :: ys)⟩ :
      TM2.Cfg (fun _ : Bool => Bool) Bool (Option Bool))
  simp [program, TM2.stepAux]

@[simp] theorem tick_reverse_nil (suffix ys : Binary) :
    tick suffix (some (cfg suffix (some false) [] ys)) =
      some (cfg suffix (some true) suffix ys) := by
  change some (TM2.stepAux (program suffix false) none (tape [] ys)) =
    some (⟨some true, none, tape suffix ys⟩ :
      TM2.Cfg (fun _ : Bool => Bool) Bool (Option Bool))
  simp [program, TM2.stepAux, stepAux_prepend]

@[simp] theorem tick_restore_cons (suffix : Binary) (b : Bool) (out ys : Binary) :
    tick suffix (some (cfg suffix (some true) out (b :: ys))) =
      some (cfg suffix (some true) (b :: out) ys) := by
  change some (TM2.stepAux (program suffix true) none (tape out (b :: ys))) =
    some (⟨some true, none, tape (b :: out) ys⟩ :
      TM2.Cfg (fun _ : Bool => Bool) Bool (Option Bool))
  simp [program, TM2.stepAux]

@[simp] theorem tick_restore_nil (suffix out : Binary) :
    tick suffix (some (cfg suffix (some true) out [])) = some (cfg suffix none out []) := by
  change some (TM2.stepAux (program suffix true) none (tape out [])) =
    some (⟨none, none, tape out []⟩ : TM2.Cfg (fun _ : Bool => Bool) Bool (Option Bool))
  simp [program, TM2.stepAux]

theorem reverse_pass (suffix xs ys : Binary) :
    (tick suffix)^[xs.length + 1] (some (cfg suffix (some false) xs ys)) =
      some (cfg suffix (some true) suffix (xs.reverse ++ ys)) := by
  induction xs generalizing ys with
  | nil => simp
  | cons b xs ih =>
      rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply,
        tick_reverse_cons, ih]
      simp

theorem restore_pass (suffix xs out : Binary) :
    (tick suffix)^[xs.length + 1] (some (cfg suffix (some true) out xs)) =
      some (cfg suffix none (xs.reverse ++ out) []) := by
  induction xs generalizing out with
  | nil => simp
  | cons b xs ih =>
      rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply,
        tick_restore_cons, ih]
      simp [List.append_assoc]

@[simp] theorem init_eq (suffix xs : Binary) :
    initList (tm suffix) xs = cfg suffix (some false) xs [] := by
  unfold initList cfg
  congr 1
  funext k
  cases k <;> rfl

@[simp] theorem halt_eq (suffix xs : Binary) :
    haltList (tm suffix) xs = cfg suffix none xs [] := by
  unfold haltList cfg
  congr 1
  funext k
  cases k <;> rfl

theorem append_exact_steps (suffix xs : Binary) :
    (tick suffix)^[2 * xs.length + 2] (some (initList (tm suffix) xs)) =
      some (haltList (tm suffix) (xs ++ suffix)) := by
  have ht : 2 * xs.length + 2 = (xs.length + 1) + (xs.length + 1) := by omega
  rw [ht, Function.iterate_add_apply, init_eq, reverse_pass]
  simpa using restore_pass suffix xs.reverse suffix

def outputsWithin (suffix xs : Binary) :
    (machine suffix).OutputsWithin xs (xs ++ suffix) (2 * xs.length + 2) where
  steps := 2 * xs.length + 2
  evals_in_steps := by
    change (tick suffix)^[2 * xs.length + 2]
      (some (initList (tm suffix) (xs.map id))) =
        some (haltList (tm suffix) ((xs ++ suffix).map id))
    simp only [List.map_id_fun]
    dsimp only [id]
    exact append_exact_steps suffix xs
  steps_le_m := le_refl _

/-- A fixed suffix is appended by an actual linear-time finite stack machine
on every input, including malformed circuit descriptions. -/
theorem bitPolyTime_append_fixed (suffix : Binary) : BitPolyTime (fun bits => bits ++ suffix) := by
  refine ⟨machine suffix, 2 * Polynomial.X + 2, ?_⟩
  intro xs
  simpa using (show Nonempty ((machine suffix).OutputsWithin xs (xs ++ suffix)
    (2 * xs.length + 2)) from ⟨outputsWithin suffix xs⟩)

end AdditiveDichotomyRebuild.BinarySuffixMachine
