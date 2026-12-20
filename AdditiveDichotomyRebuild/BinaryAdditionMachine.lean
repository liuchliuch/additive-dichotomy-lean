import AdditiveDichotomyRebuild.BinaryCodecMachine

/-!
# Operational addition on interleaved little-endian payloads

The input consists of alternating bits of two natural numbers, padding the
shorter operand with zero bits. An odd final bit is paired with zero. A finite
two-stack machine performs a full-adder transition per pair and reverses its
output. Every input halts with all work storage cleared in at most `2*n+3`
label transitions. No unbounded list operation is a machine instruction.

`valueBits` is ordinary positional binary evaluation, including redundant
high zero bits. Mathlib's `Computability.decodeNat` is different on such
noncanonical payloads. Their agreement is proved only for canonical payloads,
and the natural-number correctness theorem uses actual `encodeNat` inputs.
Conversion from the paper's two-block framing to interleaved input is not
claimed here.
-/
namespace AdditiveDichotomyRebuild.BinaryAdditionMachine

open ComputationalBitModel Turing TM2 TM2.Stmt
open BinaryCodecMachine (tape)
set_option backward.isDefEq.respectTransparency false

def bitValue (b : Bool) : ℕ := if b then 1 else 0

def valueBits : Binary → ℕ
  | [] => 0
  | b :: bs => bitValue b + 2 * valueBits bs

def sumBit (a b carry : Bool) : Bool := Bool.xor (Bool.xor a b) carry

def carryBit (a b carry : Bool) : Bool :=
  (a && b) || (a && carry) || (b && carry)

theorem full_adder (a b carry : Bool) :
    bitValue (sumBit a b carry) + 2 * bitValue (carryBit a b carry) =
      bitValue a + bitValue b + bitValue carry := by
  cases a <;> cases b <;> cases carry <;> decide

/-- Total raw interleaved-payload addition with an explicit incoming carry. -/
def addRaw (carry : Bool) : Binary → Binary
  | [] => if carry then [true] else []
  | [a] => sumBit a false carry :: addRaw (carryBit a false carry) []
  | a :: b :: rest => sumBit a b carry :: addRaw (carryBit a b carry) rest

def leftValue : Binary → ℕ
  | [] => 0
  | [a] => bitValue a
  | a :: _ :: rest => bitValue a + 2 * leftValue rest

def rightValue : Binary → ℕ
  | [] => 0
  | [_] => 0
  | _ :: b :: rest => bitValue b + 2 * rightValue rest

theorem value_addRaw (bits : Binary) (carry : Bool) :
    valueBits (addRaw carry bits) = leftValue bits + rightValue bits + bitValue carry := by
  induction bits using List.twoStepInduction generalizing carry with
  | nil => cases carry <;> rfl
  | singleton a =>
      cases a <;> cases carry <;> rfl
  | cons_cons a b rest ih _ =>
      simp only [addRaw, valueBits, ih, leftValue, rightValue]
      have h := full_adder a b carry
      omega

theorem addRaw_length (bits : Binary) (carry : Bool) :
    (addRaw carry bits).length ≤ bits.length + 1 := by
  induction bits using List.twoStepInduction generalizing carry with
  | nil => cases carry <;> simp [addRaw]
  | singleton a => cases a <;> cases carry <;> decide
  | cons_cons a b rest ih _ =>
      simp only [addRaw, List.length_cons]
      have h := ih (carryBit a b carry)
      omega

/-- Padding is data representation, not an atomic operation of the machine. -/
def interleave : Binary → Binary → Binary
  | [], [] => []
  | a :: as, [] => a :: false :: interleave as []
  | [], b :: bs => false :: b :: interleave [] bs
  | a :: as, b :: bs => a :: b :: interleave as bs
termination_by as bs => as.length + bs.length

theorem interleave_values (as bs : Binary) :
    leftValue (interleave as bs) = valueBits as ∧
      rightValue (interleave as bs) = valueBits bs := by
  induction as, bs using interleave.induct with
  | case1 => simp [interleave, leftValue, rightValue, valueBits]
  | case2 a as ih => simpa [interleave, leftValue, rightValue, valueBits, bitValue] using ih
  | case3 b bs ih => simpa [interleave, leftValue, rightValue, valueBits, bitValue] using ih
  | case4 a as b bs ih =>
      simp [interleave, leftValue, rightValue, valueBits, ih.1, ih.2]

def addBits (as bs : Binary) : Binary := addRaw false (interleave as bs)

theorem value_addBits (as bs : Binary) :
    valueBits (addBits as bs) = valueBits as + valueBits bs := by
  simpa [addBits, (interleave_values as bs).1, (interleave_values as bs).2, bitValue]
    using value_addRaw (interleave as bs) false

abbrev Register := Bool × Option Bool × Option Bool

def reg (carry : Bool) : Register := (carry, none, none)

abbrev Statement := TM2.Stmt (fun _ : Bool => Bool) Bool Register

/-- Only finite Boolean arithmetic is performed by register updates. -/
def program : Bool → Statement
  | false =>
      pop false (fun s a => (s.1, a, none))
        (branch (fun s => s.2.1.isSome)
          (pop false (fun s b => (s.1, s.2.1, b))
            (push true (fun s => sumBit (s.2.1.getD false) (s.2.2.getD false) s.1)
              (load (fun s => reg (carryBit (s.2.1.getD false) (s.2.2.getD false) s.1))
                (goto (fun _ => false)))))
          (branch Prod.fst
            (push true (fun _ => true)
              (load (fun _ => reg false) (goto (fun _ => true))))
            (load (fun _ => reg false) (goto (fun _ => true)))))
  | true =>
      pop true (fun _ a => (false, a, none))
        (branch (fun s => s.2.1.isSome)
          (push false (fun s => s.2.1.getD false)
            (load (fun _ => reg false) (goto (fun _ => true))))
          (load (fun _ => reg false) halt))

def tm : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := false
  Γ _ := Bool
  Λ := Bool
  main := false
  σ := Register
  initialState := reg false
  m := program

def machine : BitMachine where
  machine :=
    { tm := tm
      inputAlphabet := Equiv.refl Bool
      outputAlphabet := Equiv.refl Bool }
  finiteAlphabet _ := inferInstanceAs (Finite Bool)

def cfg (label : Option Bool) (carry : Bool) (out scratch : Binary) : tm.Cfg :=
  ⟨label, reg carry, tape out scratch⟩

def tick (c : Option tm.Cfg) : Option tm.Cfg := c.bind tm.step

@[simp] theorem tick_add_pair (a b carry : Bool) (bits acc : Binary) :
    tick (some (cfg (some false) carry (a :: b :: bits) acc)) =
      some (cfg (some false) (carryBit a b carry) bits (sumBit a b carry :: acc)) := by
  change some (TM2.stepAux (program false) (reg carry) (tape (a :: b :: bits) acc)) = _
  simp [program, TM2.stepAux, cfg, reg]

@[simp] theorem tick_add_singleton (a carry : Bool) (acc : Binary) :
    tick (some (cfg (some false) carry [a] acc)) =
      some (cfg (some false) (carryBit a false carry) [] (sumBit a false carry :: acc)) := by
  change some (TM2.stepAux (program false) (reg carry) (tape [a] acc)) = _
  simp [program, TM2.stepAux, cfg, reg]

@[simp] theorem tick_add_nil (carry : Bool) (acc : Binary) :
    tick (some (cfg (some false) carry [] acc)) =
      some (cfg (some true) false [] ((if carry then [true] else []) ++ acc)) := by
  cases carry <;>
    simp [tick, cfg, tm, program, reg, FinTM2.step, TM2.step, TM2.stepAux]

@[simp] theorem tick_restore_cons (b : Bool) (out scratch : Binary) :
    tick (some (cfg (some true) false out (b :: scratch))) =
      some (cfg (some true) false (b :: out) scratch) := by
  change some (TM2.stepAux (program true) (reg false) (tape out (b :: scratch))) = _
  simp [program, TM2.stepAux, cfg, reg]

@[simp] theorem tick_restore_nil (out : Binary) :
    tick (some (cfg (some true) false out [])) = some (cfg none false out []) := by
  change some (TM2.stepAux (program true) (reg false) (tape out [])) = _
  simp [program, TM2.stepAux, cfg, reg]

def addSteps : Binary → ℕ
  | [] => 1
  | [_] => 2
  | _ :: _ :: rest => addSteps rest + 1

theorem addSteps_le (bits : Binary) : addSteps bits ≤ bits.length + 1 := by
  induction bits using List.twoStepInduction with
  | nil => simp [addSteps]
  | singleton a => simp [addSteps]
  | cons_cons a b rest ih _ => simp only [addSteps, List.length_cons]; omega

theorem add_pass (bits acc : Binary) (carry : Bool) :
    tick^[addSteps bits] (some (cfg (some false) carry bits acc)) =
      some (cfg (some true) false [] ((addRaw carry bits).reverse ++ acc)) := by
  induction bits using List.twoStepInduction generalizing carry acc with
  | nil => cases carry <;> simp [addSteps, addRaw]
  | singleton a =>
      rw [addSteps, show 2 = 1 + 1 by rfl, Function.iterate_succ_apply,
        tick_add_singleton]
      cases a <;> cases carry <;> simp [addRaw, sumBit, carryBit]
  | cons_cons a b rest ih _ =>
      rw [addSteps, Function.iterate_succ_apply, tick_add_pair, ih]
      simp [addRaw, List.append_assoc]

theorem restore_pass (scratch out : Binary) :
    tick^[scratch.length + 1] (some (cfg (some true) false out scratch)) =
      some (cfg none false (scratch.reverse ++ out) []) := by
  induction scratch generalizing out with
  | nil => simp
  | cons b scratch ih =>
      rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply,
        tick_restore_cons, ih]
      simp

@[simp] theorem init_eq (bits : Binary) :
    initList tm bits = cfg (some false) false bits [] := by
  unfold initList cfg
  congr 1
  funext k
  cases k <;> rfl

@[simp] theorem halt_eq (bits : Binary) : haltList tm bits = cfg none false bits [] := by
  unfold haltList cfg
  congr 1
  funext k
  cases k <;> rfl

theorem add_exact_steps (bits : Binary) :
    tick^[((addRaw false bits).length + 1) + addSteps bits]
        (some (initList tm bits)) = some (haltList tm (addRaw false bits)) := by
  rw [Function.iterate_add_apply, init_eq, add_pass]
  simp only [List.append_nil]
  simpa using restore_pass (addRaw false bits).reverse []

def outputsWithin (bits : Binary) :
    machine.OutputsWithin bits (addRaw false bits) (2 * bits.length + 3) where
  steps := ((addRaw false bits).length + 1) + addSteps bits
  evals_in_steps := by
    change tick^[((addRaw false bits).length + 1) + addSteps bits]
        (some (initList tm (bits.map id))) =
      some (haltList tm ((addRaw false bits).map id))
    simpa only [List.map_id_fun, id_eq] using add_exact_steps bits
  steps_le_m := by
    have ha := addRaw_length bits false
    have hs := addSteps_le bits
    omega

/-- A total genuine finite-machine bound, including odd and noncanonical
input streams. Preparing the interleaved representation is a separate task. -/
theorem bitPolyTime_addRaw : BitPolyTime (addRaw false) := by
  refine ⟨machine, 2 * Polynomial.X + 3, ?_⟩
  intro bits
  simpa using (show Nonempty (machine.OutputsWithin bits (addRaw false bits)
    (2 * bits.length + 3)) from ⟨outputsWithin bits⟩)

end AdditiveDichotomyRebuild.BinaryAdditionMachine
