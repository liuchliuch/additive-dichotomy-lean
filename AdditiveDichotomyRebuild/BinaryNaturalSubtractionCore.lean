import AdditiveDichotomyRebuild.BinaryNaturalMultiplicationCore

/-! Exact positional subtraction with one finite borrow bit. A final borrow
detects underflow and makes the natural subtraction result zero. -/
namespace AdditiveDichotomyRebuild.BinaryNaturalSubtraction

open ComputationalBitModel BinaryAdditionMachine
open BinaryNaturalMultiplication (canonicalize canonicalize_value canonicalize_canonical)

def differenceBit (a b borrow : Bool) : Bool := Bool.xor (Bool.xor a b) borrow

def nextBorrow (a b borrow : Bool) : Bool := (!a && b) || (!a && borrow) || (b && borrow)

theorem full_subtractor (a b borrow : Bool) :
    bitValue (differenceBit a b borrow) + bitValue b + bitValue borrow =
      bitValue a + 2 * bitValue (nextBorrow a b borrow) := by
  cases a <;> cases b <;> cases borrow <;> decide

def subtractRaw (borrow : Bool) : Binary → Binary × Bool
  | [] => ([], borrow)
  | [a] => ([differenceBit a false borrow], nextBorrow a false borrow)
  | a :: b :: rest =>
      let result := subtractRaw (nextBorrow a b borrow) rest
      (differenceBit a b borrow :: result.1, result.2)

def rounds : Binary → ℕ
  | [] => 0
  | [_] => 1
  | _ :: _ :: rest => rounds rest + 1

theorem subtractRaw_length (bits : Binary) (borrow : Bool) :
    (subtractRaw borrow bits).1.length = rounds bits := by
  induction bits using List.twoStepInduction generalizing borrow with
  | nil => rfl
  | singleton a => rfl
  | cons_cons a b rest ih _ => simp [subtractRaw, rounds, ih]

theorem rounds_le (bits : Binary) : rounds bits ≤ bits.length := by
  induction bits using List.twoStepInduction with
  | nil => simp [rounds]
  | singleton a => simp [rounds]
  | cons_cons a b rest ih _ => simp [rounds]; omega

theorem valueBits_lt_pow (bits : Binary) : valueBits bits < 2 ^ bits.length := by
  induction bits with
  | nil => decide
  | cons b bits ih =>
      cases b <;> simp [valueBits, bitValue, pow_succ] <;> omega

/-- Fixed-width subtraction identity, retaining the incoming and outgoing
borrow as actual Boolean values rather than assuming absence of underflow. -/
theorem subtractRaw_value (bits : Binary) (borrow : Bool) :
    valueBits (subtractRaw borrow bits).1 + rightValue bits + bitValue borrow =
      leftValue bits + 2 ^ rounds bits * bitValue (subtractRaw borrow bits).2 := by
  induction bits using List.twoStepInduction generalizing borrow with
  | nil => cases borrow <;> rfl
  | singleton a =>
      cases a <;> cases borrow <;> decide
  | cons_cons a b rest ih _ =>
      have ht := ih (nextBorrow a b borrow)
      have hd := full_subtractor a b borrow
      simp only [subtractRaw, valueBits, leftValue, rightValue, rounds, pow_succ]
      nlinarith

theorem finalBorrow_iff (bits : Binary) (borrow : Bool) :
    (subtractRaw borrow bits).2 = true ↔ leftValue bits < rightValue bits + bitValue borrow := by
  have hv := subtractRaw_value bits borrow
  have hl := valueBits_lt_pow (subtractRaw borrow bits).1
  rw [subtractRaw_length] at hl
  cases h : (subtractRaw borrow bits).2 <;> simp [h, bitValue] at hv ⊢ <;>
    omega

def rawSubtract (bits : Binary) : Binary :=
  let result := subtractRaw false bits
  if result.2 then [] else canonicalize result.1

theorem rawSubtract_value (bits : Binary) :
    valueBits (rawSubtract bits) = leftValue bits - rightValue bits := by
  have hv := subtractRaw_value bits false
  have hb := finalBorrow_iff bits false
  unfold rawSubtract
  cases h : (subtractRaw false bits).2
  · simp only [h, Bool.false_eq_true, ite_false, canonicalize_value]
    simp [h, bitValue] at hv
    omega
  · simp only [h, ite_true, valueBits]
    have hh : leftValue bits < rightValue bits := by simpa [h, bitValue] using hb.mp h
    omega

theorem rawSubtract_canonical (bits : Binary) : Canonical (rawSubtract bits) := by
  dsimp only [rawSubtract]
  split_ifs
  · trivial
  · exact canonicalize_canonical _

end AdditiveDichotomyRebuild.BinaryNaturalSubtraction
