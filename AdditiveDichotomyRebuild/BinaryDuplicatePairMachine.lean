import AdditiveDichotomyRebuild.BinaryCodecMachine

/-!
# A finite machine duplicating an input into two escaped blocks

The first pass reverses the input into two scratch stacks. Two restoration
passes write the second and first escaped blocks, respectively. This uses
three Boolean stacks and a three-state label type; every working stack is
empty at the final halt. The exact runtime is `3*n+3` label steps.
-/
namespace AdditiveDichotomyRebuild.BinaryDuplicatePairMachine

open ComputationalBitModel Turing TM2 TM2.Stmt
open BinaryCodecMachine (payload payload_terminator)
set_option backward.isDefEq.respectTransparency false

inductive Port where
  | io | first | second
  deriving DecidableEq

instance : Fintype Port where
  elems := {.io, .first, .second}
  complete k := by cases k <;> simp

inductive Label where
  | duplicate | second | first
  deriving DecidableEq

instance : Fintype Label where
  elems := {.duplicate, .second, .first}
  complete l := by cases l <;> simp

abbrev Statement := TM2.Stmt (fun _ : Port => Bool) Label (Option Bool)

def program : Label → Statement
  | .duplicate =>
      pop .io (fun _ b => b)
        (branch Option.isSome
          (push .first (fun b => b.getD false)
            (push .second (fun b => b.getD false)
              (load (fun _ => none) (goto (fun _ => .duplicate)))))
          (push .io (fun _ => true) (goto (fun _ => .second))))
  | .second =>
      pop .second (fun _ b => b)
        (branch Option.isSome
          (push .io (fun b => b.getD false)
            (push .io (fun _ => false)
              (load (fun _ => none) (goto (fun _ => .second)))))
          (push .io (fun _ => true) (goto (fun _ => .first))))
  | .first =>
      pop .first (fun _ b => b)
        (branch Option.isSome
          (push .io (fun b => b.getD false)
            (push .io (fun _ => false)
              (load (fun _ => none) (goto (fun _ => .first)))))
          halt)

def tm : FinTM2 where
  K := Port
  k₀ := .io
  k₁ := .io
  Γ _ := Bool
  Λ := Label
  main := .duplicate
  σ := Option Bool
  initialState := none
  m := program

def machine : BitMachine where
  machine :=
    { tm := tm
      inputAlphabet := Equiv.refl Bool
      outputAlphabet := Equiv.refl Bool }
  finiteAlphabet _ := inferInstanceAs (Finite Bool)

def tape (out first second : Binary) : Port → Binary
  | .io => out
  | .first => first
  | .second => second

@[simp] theorem tape_io (out first second : Binary) : tape out first second .io = out := rfl
@[simp] theorem tape_first (out first second : Binary) : tape out first second .first = first := rfl
@[simp] theorem tape_second (out first second : Binary) : tape out first second .second = second := rfl

@[simp] theorem update_io (out first second xs : Binary) :
    Function.update (tape out first second) .io xs = tape xs first second := by
  funext k; cases k <;> rfl

@[simp] theorem update_first (out first second xs : Binary) :
    Function.update (tape out first second) .first xs = tape out xs second := by
  funext k; cases k <;> rfl

@[simp] theorem update_second (out first second xs : Binary) :
    Function.update (tape out first second) .second xs = tape out first xs := by
  funext k; cases k <;> rfl

def cfg (label : Option Label) (out first second : Binary) : tm.Cfg :=
  ⟨label, none, tape out first second⟩

def tick (c : Option tm.Cfg) : Option tm.Cfg := c.bind tm.step

@[simp] theorem tick_duplicate_cons (b : Bool) (xs ys zs : Binary) :
    tick (some (cfg (some .duplicate) (b :: xs) ys zs)) =
      some (cfg (some .duplicate) xs (b :: ys) (b :: zs)) := by
  change some (TM2.stepAux (program .duplicate) none (tape (b :: xs) ys zs)) = _
  simp [program, TM2.stepAux, cfg]

@[simp] theorem tick_duplicate_nil (ys zs : Binary) :
    tick (some (cfg (some .duplicate) [] ys zs)) =
      some (cfg (some .second) [true] ys zs) := by
  change some (TM2.stepAux (program .duplicate) none (tape [] ys zs)) = _
  simp [program, TM2.stepAux, cfg]

@[simp] theorem tick_second_cons (b : Bool) (out ys zs : Binary) :
    tick (some (cfg (some .second) out ys (b :: zs))) =
      some (cfg (some .second) (false :: b :: out) ys zs) := by
  change some (TM2.stepAux (program .second) none (tape out ys (b :: zs))) = _
  simp [program, TM2.stepAux, cfg]

@[simp] theorem tick_second_nil (out ys : Binary) :
    tick (some (cfg (some .second) out ys [])) =
      some (cfg (some .first) (true :: out) ys []) := by
  change some (TM2.stepAux (program .second) none (tape out ys [])) = _
  simp [program, TM2.stepAux, cfg]

@[simp] theorem tick_first_cons (b : Bool) (out ys zs : Binary) :
    tick (some (cfg (some .first) out (b :: ys) zs)) =
      some (cfg (some .first) (false :: b :: out) ys zs) := by
  change some (TM2.stepAux (program .first) none (tape out (b :: ys) zs)) = _
  simp [program, TM2.stepAux, cfg]

@[simp] theorem tick_first_nil (out zs : Binary) :
    tick (some (cfg (some .first) out [] zs)) = some (cfg none out [] zs) := by
  change some (TM2.stepAux (program .first) none (tape out [] zs)) = _
  simp [program, TM2.stepAux, cfg]

theorem duplicate_pass (xs ys zs : Binary) :
    tick^[xs.length + 1] (some (cfg (some .duplicate) xs ys zs)) =
      some (cfg (some .second) [true] (xs.reverse ++ ys) (xs.reverse ++ zs)) := by
  induction xs generalizing ys zs with
  | nil => simp
  | cons b xs ih =>
      rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply,
        tick_duplicate_cons, ih]
      simp

theorem second_pass (xs out ys : Binary) :
    tick^[xs.length + 1] (some (cfg (some .second) out ys xs)) =
      some (cfg (some .first) (true :: (payload xs.reverse ++ out)) ys []) := by
  induction xs generalizing out with
  | nil => simp [payload]
  | cons b xs ih =>
      rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply,
        tick_second_cons, ih]
      simp [payload, List.append_assoc]

theorem first_pass (xs out zs : Binary) :
    tick^[xs.length + 1] (some (cfg (some .first) out xs zs)) =
      some (cfg none (payload xs.reverse ++ out) [] zs) := by
  induction xs generalizing out with
  | nil => simp [payload]
  | cons b xs ih =>
      rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply,
        tick_first_cons, ih]
      simp [payload, List.append_assoc]

def duplicatePair (bits : Binary) : Binary := binaryCodec.put bits ++ binaryCodec.put bits

@[simp] theorem duplicatePair_eq (bits : Binary) : duplicatePair bits = block bits ++ block bits := rfl

@[simp] theorem init_eq (bits : Binary) :
    initList tm bits = cfg (some .duplicate) bits [] [] := by
  unfold initList cfg
  congr 1
  funext k
  cases k <;> rfl

@[simp] theorem halt_eq (bits : Binary) : haltList tm bits = cfg none bits [] [] := by
  unfold haltList cfg
  congr 1
  funext k
  cases k <;> rfl

theorem duplicate_exact_steps (bits : Binary) :
    tick^[3 * bits.length + 3] (some (initList tm bits)) =
      some (haltList tm (duplicatePair bits)) := by
  have ht : 3 * bits.length + 3 = (bits.length + 1) +
      ((bits.length + 1) + (bits.length + 1)) := by omega
  rw [ht, Function.iterate_add_apply]
  rw [Function.iterate_add_apply tick (bits.length + 1) (bits.length + 1), init_eq, duplicate_pass]
  simp only [List.append_nil]
  have hs := second_pass bits.reverse [true] bits.reverse
  simp only [List.length_reverse, List.reverse_reverse, payload_terminator] at hs
  rw [hs]
  have hf := first_pass bits.reverse (true :: block bits) []
  simp only [List.length_reverse, List.reverse_reverse] at hf
  rw [hf, halt_eq]
  have he : payload bits ++ true :: block bits = duplicatePair bits := by
    change payload bits ++ true :: block bits = block bits ++ block bits
    calc
      _ = (payload bits ++ [true]) ++ block bits :=
        (List.append_assoc (payload bits) [true] (block bits)).symm
      _ = _ := by rw [payload_terminator]
  exact congrArg (fun out => some (cfg none out [] [])) he

def outputsWithin (bits : Binary) :
    machine.OutputsWithin bits (duplicatePair bits) (3 * bits.length + 3) where
  steps := 3 * bits.length + 3
  evals_in_steps := by
    change tick^[3 * bits.length + 3] (some (initList tm (bits.map id))) =
      some (haltList tm ((duplicatePair bits).map id))
    simp only [List.map_id_fun]
    dsimp only [id]
    exact duplicate_exact_steps bits
  steps_le_m := le_rfl

theorem bitPolyTime_duplicatePair : BitPolyTime duplicatePair := by
  refine ⟨machine, 3 * Polynomial.X + 3, ?_⟩
  intro bits
  simpa using (show Nonempty (machine.OutputsWithin bits (duplicatePair bits)
    (3 * bits.length + 3)) from ⟨outputsWithin bits⟩)

end AdditiveDichotomyRebuild.BinaryDuplicatePairMachine
