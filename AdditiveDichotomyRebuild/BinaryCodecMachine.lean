import AdditiveDichotomyRebuild.ComputationalBitModel

/-!
# A linear-time binary block encoder

The two-stack TM2 program uses Boolean stack alphabets, Boolean labels
and an `Option Bool` register. The first pass reverses the input onto
the scratch stack and writes the terminator. The second pass writes the
escaped payload ahead of it on the original stack.

On input of length `n` the machine reaches `haltList` in exactly
`2*n+2` label steps. Each label executes a fixed finite statement.
The scratch stack is empty at termination and the register is restored.
-/
namespace AdditiveDichotomyRebuild.BinaryCodecMachine

open ComputationalBitModel
open Turing TM2 TM2.Stmt

/-- `false` is the input/output stack, `true` the scratch stack. The labels
likewise mean reverse and escape. The only register is the last popped bit. -/
def program : Bool → TM2.Stmt (fun _ : Bool => Bool) Bool (Option Bool)
  | false =>
      pop false (fun _ b => b)
        (branch Option.isSome
          (push true (fun b => b.getD false)
            (load (fun _ => none) (goto (fun _ => false))))
          (push false (fun _ => true) (goto (fun _ => true))))
  | true =>
      pop true (fun _ b => b)
        (branch Option.isSome
          (push false (fun b => b.getD false)
            (push false (fun _ => false)
              (load (fun _ => none) (goto (fun _ => true)))))
          halt)

/-- A fully finite stack machine, with two labels and three register states. -/
def tm : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := false
  Γ _ := Bool
  Λ := Bool
  main := false
  σ := Option Bool
  initialState := none
  m := program

/-- This bundle also records finiteness of the scratch alphabet. -/
def machine : BitMachine where
  machine :=
    { tm := tm
      inputAlphabet := Equiv.refl Bool
      outputAlphabet := Equiv.refl Bool }
  finiteAlphabet _ := inferInstanceAs (Finite Bool)

/-- The two concrete stacks, indexed by a Boolean. -/
def tape (output scratch : Binary) : Bool → Binary := fun k => cond k scratch output

@[simp] theorem tape_false (out scratch : Binary) : tape out scratch false = out := rfl

@[simp] theorem tape_true (out scratch : Binary) : tape out scratch true = scratch := rfl

/-- Updating either concrete stack changes only that stack. -/
@[simp] theorem update_tape_false (out scratch next : Binary) :
    Function.update (tape out scratch) false next = tape next scratch := by
  funext k
  cases k <;> rfl

@[simp] theorem update_tape_true (out scratch next : Binary) :
    Function.update (tape out scratch) true next = tape out next := by
  funext k
  cases k <;> rfl

/-- A named configuration with the register cleared. -/
def cfg (label : Option Bool) (output scratch : Binary) : tm.Cfg :=
  ⟨label, none, tape output scratch⟩

/-- The lifted actual TM2 step, used to count transitions by iteration. -/
def tick (c : Option tm.Cfg) : Option tm.Cfg := c.bind tm.step

@[simp] theorem tick_reverse_cons (b : Bool) (xs ys : Binary) :
    tick (some (cfg (some false) (b :: xs) ys)) =
      some (cfg (some false) xs (b :: ys)) := by
  change some (TM2.stepAux (program false) none (tape (b :: xs) (ys))) =
    some (⟨some false, none, tape (xs) (b :: ys)⟩ :
      TM2.Cfg (fun _ : Bool => Bool) Bool (Option Bool))
  simp [program, TM2.stepAux]

@[simp] theorem tick_reverse_nil (ys : Binary) :
    tick (some (cfg (some false) [] ys)) =
      some (cfg (some true) [true] ys) := by
  change some (TM2.stepAux (program false) none (tape ([]) (ys))) =
    some (⟨some true, none, tape ([true]) (ys)⟩ :
      TM2.Cfg (fun _ : Bool => Bool) Bool (Option Bool))
  simp [program, TM2.stepAux]

@[simp] theorem tick_escape_cons (b : Bool) (out ys : Binary) :
    tick (some (cfg (some true) out (b :: ys))) =
      some (cfg (some true) (false :: b :: out) ys) := by
  change some (TM2.stepAux (program true) none (tape (out) (b :: ys))) =
    some (⟨some true, none, tape (false :: b :: out) (ys)⟩ :
      TM2.Cfg (fun _ : Bool => Bool) Bool (Option Bool))
  simp [program, TM2.stepAux]

@[simp] theorem tick_escape_nil (out : Binary) :
    tick (some (cfg (some true) out [])) = some (cfg none out []) := by
  change some (TM2.stepAux (program true) none (tape (out) ([]))) =
    some (⟨none, none, tape (out) ([])⟩ :
      TM2.Cfg (fun _ : Bool => Bool) Bool (Option Bool))
  simp [program, TM2.stepAux]

/-- After the first pass the input is reversed on the scratch stack and the
output contains precisely the terminating bit. -/
theorem reverse_pass (xs ys : Binary) :
    tick^[xs.length + 1] (some (cfg (some false) xs ys)) =
      some (cfg (some true) [true] (xs.reverse ++ ys)) := by
  induction xs generalizing ys with
  | nil => simp
  | cons b xs ih =>
      rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply,
        tick_reverse_cons, ih]
      simp

/-- Escaping without a terminator, used only to state loop invariants. -/
def payload (xs : Binary) : Binary := xs.flatMap (fun b => [false, b])

@[simp] theorem payload_append (xs ys : Binary) :
    payload (xs ++ ys) = payload xs ++ payload ys := by
  simp [payload]

@[simp] theorem payload_terminator (xs : Binary) : payload xs ++ [true] = block xs := by
  induction xs with
  | nil => rfl
  | cons b xs ih => simpa [payload, block] using congrArg (false :: b :: ·) ih

/-- The second pass empties the scratch stack, restoring payload order. -/
theorem escape_pass (xs out : Binary) :
    tick^[xs.length + 1] (some (cfg (some true) out xs)) =
      some (cfg none (payload xs.reverse ++ out) []) := by
  induction xs generalizing out with
  | nil => simp [payload]
  | cons b xs ih =>
      rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply,
        tick_escape_cons, ih]
      simp [payload, List.append_assoc]

@[simp] theorem init_eq (xs : Binary) : initList tm xs = cfg (some false) xs [] := by
  unfold initList cfg
  congr 1
  funext k
  cases k <;> rfl

@[simp] theorem halt_eq (xs : Binary) : haltList tm xs = cfg none xs [] := by
  unfold haltList cfg
  congr 1
  funext k
  cases k <;> rfl

/-- Exact operational trace, including the final empty-stack tests. -/
theorem block_exact_steps (xs : Binary) :
    tick^[2 * xs.length + 2] (some (initList tm xs)) =
      some (haltList tm (block xs)) := by
  have ht : 2 * xs.length + 2 = (xs.length + 1) + (xs.length + 1) := by omega
  rw [ht, Function.iterate_add_apply, init_eq, reverse_pass]
  simpa using escape_pass xs.reverse [true]

/-- A concrete runtime certificate under the frozen bit-model definition. -/
def outputsWithin (xs : Binary) :
    machine.OutputsWithin xs (block xs) (2 * xs.length + 2) where
  steps := 2 * xs.length + 2
  evals_in_steps := by
    change tick^[2 * xs.length + 2]
      (some (initList tm (xs.map id))) = some (haltList tm ((block xs).map id))
    simp only [List.map_id_fun]
    dsimp only [id]
    exact block_exact_steps xs
  steps_le_m := le_refl _

/-- Polynomial-time block framing on every Boolean input, including empty
and malformed outer encodings: the primitive has no validity precondition. -/
theorem bitPolyTime_block : BitPolyTime block := by
  refine ⟨machine, 2 * Polynomial.X + 2, ?_⟩
  intro xs
  simpa using (show Nonempty (machine.OutputsWithin xs (block xs)
    (2 * xs.length + 2)) from ⟨outputsWithin xs⟩)

end AdditiveDichotomyRebuild.BinaryCodecMachine
