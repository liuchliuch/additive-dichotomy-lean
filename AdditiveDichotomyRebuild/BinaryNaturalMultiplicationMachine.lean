import AdditiveDichotomyRebuild.BinaryNaturalMultiplicationCore

/-! Actual six-stack finite shift-add multiplier. One multiplier bit selects
one addition; the number of outer rounds is the payload length, never the
represented natural value. The multiplicand is copied while adding and then
restored. Final high-zero trimming produces a canonical output payload. -/
namespace AdditiveDichotomyRebuild.BinaryNaturalMultiplication

open ComputationalBitModel BinaryAdditionMachine Turing TM2 TM2.Stmt
set_option backward.isDefEq.respectTransparency false

inductive Port where
  | io | multiplier | multiplicand | accumulator | sum | copy
  deriving DecidableEq

instance : Fintype Port where
  elems := {.io, .multiplier, .multiplicand, .accumulator, .sum, .copy}
  complete p := by cases p <;> simp

inductive Label where
  | demux | startA | startB | main | add | copyBack | sumBack | clearB | reverseAcc | trim | emit
  deriving DecidableEq

instance : Fintype Label where
  elems := {.demux, .startA, .startB, .main, .add, .copyBack, .sumBack,
    .clearB, .reverseAcc, .trim, .emit}
  complete l := by cases l <;> simp

abbrev Register := Bool × Option Bool × Option Bool
def reg (carry : Bool) : Register := (carry, none, none)
abbrev Statement := TM2.Stmt (fun _ : Port => Bool) Label Register

def finish (next : Option Label) : Statement :=
  load (fun _ => reg false) (match next with | none => halt | some l => goto (fun _ => l))

def mover (sourcePort targetPort : Port) (loop : Label) (onEmpty : Statement) : Statement :=
  pop sourcePort (fun _ b => (false, b, none))
    (branch (fun s => s.2.1.isSome)
      (push targetPort (fun s => s.2.1.getD false) (finish (some loop))) onEmpty)

def emitSum : Statement :=
  push .sum (fun s => sumBit (s.2.1.getD false) (s.2.2.getD false) s.1)
    (load (fun s => reg (carryBit (s.2.1.getD false) (s.2.2.getD false) s.1))
      (goto (fun _ => .add)))

def program : Label → Statement
  | .demux =>
      pop .io (fun _ a => (false, a, none))
        (branch (fun s => s.2.1.isSome)
          (pop .io (fun s b => (false, s.2.1, b))
            (push .accumulator (fun s => s.2.1.getD false)
              (push .copy (fun s => s.2.2.getD false) (finish (some .demux)))))
          (finish (some .startA)))
  | .startA => mover .accumulator .multiplier .startA (finish (some .startB))
  | .startB => mover .copy .multiplicand .startB (finish (some .main))
  | .main =>
      pop .multiplier (fun _ a => (false, a, none))
        (branch (fun s => s.2.1.isSome)
          (branch (fun s => s.2.1.getD false)
            (finish (some .add))
            (push .multiplicand (fun _ => false) (finish (some .main))))
          (finish (some .clearB)))
  | .add =>
      pop .multiplicand (fun s b => (s.1, b, none))
        (pop .accumulator (fun s a => (s.1, s.2.1, a))
          (branch (fun s => s.2.1.isSome || s.2.2.isSome)
            (branch (fun s => s.2.1.isSome)
              (push .copy (fun s => s.2.1.getD false) emitSum) emitSum)
            (branch Prod.fst
              (push .sum (fun _ => true) (finish (some .copyBack)))
              (finish (some .copyBack)))))
  | .copyBack => mover .copy .multiplicand .copyBack (finish (some .sumBack))
  | .sumBack => mover .sum .accumulator .sumBack
      (push .multiplicand (fun _ => false) (finish (some .main)))
  | .clearB =>
      pop .multiplicand (fun _ b => (false, b, none))
        (branch (fun s => s.2.1.isSome) (finish (some .clearB)) (finish (some .reverseAcc)))
  | .reverseAcc => mover .accumulator .io .reverseAcc (finish (some .trim))
  | .trim =>
      pop .io (fun _ b => (false, b, none))
        (branch (fun s => s.2.1.isSome)
          (branch (fun s => s.2.1.getD false)
            (push .io (fun _ => true) (finish (some .emit)))
            (finish (some .trim)))
          (finish (some .emit)))
  | .emit => mover .io .sum .emit (finish none)

def tm : FinTM2 where
  K := Port
  k₀ := .io
  k₁ := .sum
  Γ _ := Bool
  Λ := Label
  main := .demux
  σ := Register
  initialState := reg false
  m := program

def machine : BitMachine where
  machine := { tm := tm, inputAlphabet := Equiv.refl Bool, outputAlphabet := Equiv.refl Bool }
  finiteAlphabet _ := inferInstanceAs (Finite Bool)

def tape (io a b acc out copy : Binary) : Port → Binary
  | .io => io
  | .multiplier => a
  | .multiplicand => b
  | .accumulator => acc
  | .sum => out
  | .copy => copy

@[simp] theorem tape_io (io a b acc out copy : Binary) : tape io a b acc out copy .io = io := rfl
@[simp] theorem tape_a (io a b acc out copy : Binary) : tape io a b acc out copy .multiplier = a := rfl
@[simp] theorem tape_b (io a b acc out copy : Binary) : tape io a b acc out copy .multiplicand = b := rfl
@[simp] theorem tape_acc (io a b acc out copy : Binary) : tape io a b acc out copy .accumulator = acc := rfl
@[simp] theorem tape_out (io a b acc out copy : Binary) : tape io a b acc out copy .sum = out := rfl
@[simp] theorem tape_copy (io a b acc out copy : Binary) : tape io a b acc out copy .copy = copy := rfl

@[simp] theorem update_io (io a b acc out copy next : Binary) :
    Function.update (tape io a b acc out copy) .io next = tape next a b acc out copy := by
  funext p; cases p <;> rfl
@[simp] theorem update_a (io a b acc out copy next : Binary) :
    Function.update (tape io a b acc out copy) .multiplier next = tape io next b acc out copy := by
  funext p; cases p <;> rfl
@[simp] theorem update_b (io a b acc out copy next : Binary) :
    Function.update (tape io a b acc out copy) .multiplicand next = tape io a next acc out copy := by
  funext p; cases p <;> rfl
@[simp] theorem update_acc (io a b acc out copy next : Binary) :
    Function.update (tape io a b acc out copy) .accumulator next = tape io a b next out copy := by
  funext p; cases p <;> rfl
@[simp] theorem update_out (io a b acc out copy next : Binary) :
    Function.update (tape io a b acc out copy) .sum next = tape io a b acc next copy := by
  funext p; cases p <;> rfl
@[simp] theorem update_copy (io a b acc out copy next : Binary) :
    Function.update (tape io a b acc out copy) .copy next = tape io a b acc out next := by
  funext p; cases p <;> rfl

def cfg (label : Option Label) (carry : Bool) (io a b acc out copy : Binary) : tm.Cfg :=
  ⟨label, reg carry, tape io a b acc out copy⟩

def tick (c : Option tm.Cfg) : Option tm.Cfg := c.bind tm.step

macro "multiplication_step" : tactic => `(tactic|
  simp [tick, cfg, tm, program, mover, emitSum, finish, reg,
    FinTM2.step, TM2.step, TM2.stepAux])

@[simp] theorem tick_demux_pair (a b : Bool) (xs as bs : Binary) :
    tick (some (cfg (some .demux) false (a :: b :: xs) [] [] as [] bs)) =
      some (cfg (some .demux) false xs [] [] (a :: as) [] (b :: bs)) := by multiplication_step
@[simp] theorem tick_demux_singleton (a : Bool) (as bs : Binary) :
    tick (some (cfg (some .demux) false [a] [] [] as [] bs)) =
      some (cfg (some .demux) false [] [] [] (a :: as) [] (false :: bs)) := by multiplication_step
@[simp] theorem tick_demux_nil (as bs : Binary) :
    tick (some (cfg (some .demux) false [] [] [] as [] bs)) =
      some (cfg (some .startA) false [] [] [] as [] bs) := by multiplication_step

@[simp] theorem tick_startA_cons (x : Bool) (as out bs : Binary) :
    tick (some (cfg (some .startA) false [] out [] (x :: as) [] bs)) =
      some (cfg (some .startA) false [] (x :: out) [] as [] bs) := by multiplication_step
@[simp] theorem tick_startA_nil (out bs : Binary) :
    tick (some (cfg (some .startA) false [] out [] [] [] bs)) =
      some (cfg (some .startB) false [] out [] [] [] bs) := by multiplication_step
@[simp] theorem tick_startB_cons (x : Bool) (as out bs : Binary) :
    tick (some (cfg (some .startB) false [] as out [] [] (x :: bs))) =
      some (cfg (some .startB) false [] as (x :: out) [] [] bs) := by multiplication_step
@[simp] theorem tick_startB_nil (as out : Binary) :
    tick (some (cfg (some .startB) false [] as out [] [] [])) =
      some (cfg (some .main) false [] as out [] [] []) := by multiplication_step

@[simp] theorem tick_main_false (as b acc : Binary) :
    tick (some (cfg (some .main) false [] (false :: as) b acc [] [])) =
      some (cfg (some .main) false [] as (false :: b) acc [] []) := by multiplication_step
@[simp] theorem tick_main_true (as b acc : Binary) :
    tick (some (cfg (some .main) false [] (true :: as) b acc [] [])) =
      some (cfg (some .add) false [] as b acc [] []) := by multiplication_step
@[simp] theorem tick_main_nil (b acc : Binary) :
    tick (some (cfg (some .main) false [] [] b acc [] [])) =
      some (cfg (some .clearB) false [] [] b acc [] []) := by multiplication_step

@[simp] theorem tick_add_pair (x y carry : Bool) (a b acc out copy : Binary) :
    tick (some (cfg (some .add) carry [] a (x :: b) (y :: acc) out copy)) =
      some (cfg (some .add) (carryBit x y carry) [] a b acc
        (sumBit x y carry :: out) (x :: copy)) := by multiplication_step
@[simp] theorem tick_add_left (x carry : Bool) (a b out copy : Binary) :
    tick (some (cfg (some .add) carry [] a (x :: b) [] out copy)) =
      some (cfg (some .add) (carryBit x false carry) [] a b []
        (sumBit x false carry :: out) (x :: copy)) := by multiplication_step
@[simp] theorem tick_add_right (y carry : Bool) (a acc out copy : Binary) :
    tick (some (cfg (some .add) carry [] a [] (y :: acc) out copy)) =
      some (cfg (some .add) (carryBit false y carry) [] a [] acc
        (sumBit false y carry :: out) copy) := by multiplication_step
@[simp] theorem tick_add_nil (carry : Bool) (a out copy : Binary) :
    tick (some (cfg (some .add) carry [] a [] [] out copy)) =
      some (cfg (some .copyBack) false [] a [] []
        ((if carry then [true] else []) ++ out) copy) := by
  cases carry <;> multiplication_step

@[simp] theorem tick_copyBack_cons (x : Bool) (a b out xs : Binary) :
    tick (some (cfg (some .copyBack) false [] a b [] out (x :: xs))) =
      some (cfg (some .copyBack) false [] a (x :: b) [] out xs) := by multiplication_step
@[simp] theorem tick_copyBack_nil (a b out : Binary) :
    tick (some (cfg (some .copyBack) false [] a b [] out [])) =
      some (cfg (some .sumBack) false [] a b [] out []) := by multiplication_step
@[simp] theorem tick_sumBack_cons (x : Bool) (a b acc xs : Binary) :
    tick (some (cfg (some .sumBack) false [] a b acc (x :: xs) [])) =
      some (cfg (some .sumBack) false [] a b (x :: acc) xs []) := by multiplication_step
@[simp] theorem tick_sumBack_nil (a b acc : Binary) :
    tick (some (cfg (some .sumBack) false [] a b acc [] [])) =
      some (cfg (some .main) false [] a (false :: b) acc [] []) := by multiplication_step

@[simp] theorem tick_clearB_cons (x : Bool) (b acc : Binary) :
    tick (some (cfg (some .clearB) false [] [] (x :: b) acc [] [])) =
      some (cfg (some .clearB) false [] [] b acc [] []) := by multiplication_step
@[simp] theorem tick_clearB_nil (acc : Binary) :
    tick (some (cfg (some .clearB) false [] [] [] acc [] [])) =
      some (cfg (some .reverseAcc) false [] [] [] acc [] []) := by multiplication_step
@[simp] theorem tick_reverseAcc_cons (x : Bool) (io acc : Binary) :
    tick (some (cfg (some .reverseAcc) false io [] [] (x :: acc) [] [])) =
      some (cfg (some .reverseAcc) false (x :: io) [] [] acc [] []) := by multiplication_step
@[simp] theorem tick_reverseAcc_nil (io : Binary) :
    tick (some (cfg (some .reverseAcc) false io [] [] [] [] [])) =
      some (cfg (some .trim) false io [] [] [] [] []) := by multiplication_step
@[simp] theorem tick_trim_false (io : Binary) :
    tick (some (cfg (some .trim) false (false :: io) [] [] [] [] [])) =
      some (cfg (some .trim) false io [] [] [] [] []) := by multiplication_step
@[simp] theorem tick_trim_true (io : Binary) :
    tick (some (cfg (some .trim) false (true :: io) [] [] [] [] [])) =
      some (cfg (some .emit) false (true :: io) [] [] [] [] []) := by multiplication_step
@[simp] theorem tick_trim_nil :
    tick (some (cfg (some .trim) false [] [] [] [] [] [])) =
      some (cfg (some .emit) false [] [] [] [] [] []) := by multiplication_step
@[simp] theorem tick_emit_cons (x : Bool) (io out : Binary) :
    tick (some (cfg (some .emit) false (x :: io) [] [] [] out [])) =
      some (cfg (some .emit) false io [] [] [] (x :: out) []) := by multiplication_step
@[simp] theorem tick_emit_nil (out : Binary) :
    tick (some (cfg (some .emit) false [] [] [] [] out [])) =
      some (cfg none false [] [] [] [] out []) := by multiplication_step

end AdditiveDichotomyRebuild.BinaryNaturalMultiplication
