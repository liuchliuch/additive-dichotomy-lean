import AdditiveDichotomyRebuild.BinaryNaturalAddition

/-! Positional semantics and list-size bounds for the finite shift-add machine.
The recursive functions in this file are specifications, not charged machine
instructions; their actual operational realizations are in the companion files. -/
namespace AdditiveDichotomyRebuild.BinaryNaturalMultiplication

open ComputationalBitModel BinaryAdditionMachine

def addCarry (carry : Bool) (a b : Binary) : Binary := addRaw carry (interleave a b)

theorem addCarry_length (a b : Binary) (carry : Bool) :
    (addCarry carry a b).length ≤ a.length + b.length + 1 := by
  induction a, b using interleave.induct generalizing carry with
  | case1 => cases carry <;> simp [addCarry, interleave, addRaw]
  | case2 a as ih =>
      have h := ih (carryBit a false carry)
      simpa [addCarry, interleave, addRaw] using Nat.add_le_add_left h 1
  | case3 b bs ih =>
      have h := ih (carryBit false b carry)
      simpa [addCarry, interleave, addRaw] using Nat.add_le_add_left h 1
  | case4 a as b bs ih =>
      have h := ih (carryBit a b carry)
      simp only [addCarry, interleave, addRaw, List.length_cons] at h ⊢
      omega

theorem addBits_length_le (a b : Binary) : (addBits a b).length ≤ a.length + b.length + 1 :=
  addCarry_length a b false

def multiplyAcc : Binary → Binary → Binary → Binary
  | [], _, acc => acc
  | a :: as, b, acc => multiplyAcc as (false :: b) (if a then addBits b acc else acc)

theorem value_multiplyAcc (a b acc : Binary) :
    valueBits (multiplyAcc a b acc) = valueBits a * valueBits b + valueBits acc := by
  induction a generalizing b acc with
  | nil => simp [multiplyAcc, valueBits]
  | cons x xs ih =>
      cases x <;> simp [multiplyAcc, ih, valueBits, bitValue, value_addBits] <;> ring

/-- Drop only the high zero padding, after the arithmetic value has already
been interpreted. This is deliberately different from input normalization. -/
def trimHigh : Binary → Binary
  | false :: xs => trimHigh xs
  | xs => xs

def trimSteps : Binary → ℕ
  | false :: xs => trimSteps xs + 1
  | _ => 1

theorem trimHigh_length (xs : Binary) : (trimHigh xs).length ≤ xs.length := by
  induction xs with
  | nil => simp [trimHigh]
  | cons x xs ih => cases x <;> simp [trimHigh]; omega

theorem trimSteps_le (xs : Binary) : trimSteps xs ≤ xs.length + 1 := by
  induction xs with
  | nil => simp [trimSteps]
  | cons x xs ih => cases x <;> simp [trimSteps]; omega

theorem valueBits_append_false (xs : Binary) : valueBits (xs ++ [false]) = valueBits xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [valueBits, ih]

theorem trimHigh_value (xs : Binary) :
    valueBits (trimHigh xs).reverse = valueBits xs.reverse := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      cases x
      · simpa [trimHigh, List.reverse_cons, valueBits_append_false] using ih
      · rfl

theorem canonical_append_true (xs : Binary) : Canonical (xs ++ [true]) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact canonical_prepend x _ ih (by simp)

theorem trimHigh_canonical (xs : Binary) : Canonical (trimHigh xs).reverse := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
      cases x
      · exact ih
      · simpa [trimHigh] using canonical_append_true xs.reverse

def canonicalize (xs : Binary) : Binary := (trimHigh xs.reverse).reverse

theorem canonicalize_value (xs : Binary) : valueBits (canonicalize xs) = valueBits xs := by
  simpa [canonicalize] using trimHigh_value xs.reverse

theorem canonicalize_canonical (xs : Binary) : Canonical (canonicalize xs) :=
  trimHigh_canonical xs.reverse

/-- Both lanes include an explicit zero when the input has an odd final bit. -/
def lanes : Binary → Binary × Binary
  | [] => ([], [])
  | [a] => ([a], [false])
  | a :: b :: xs => (a :: (lanes xs).1, b :: (lanes xs).2)

theorem lanes_values (xs : Binary) :
    valueBits (lanes xs).1 = leftValue xs ∧ valueBits (lanes xs).2 = rightValue xs := by
  induction xs using List.twoStepInduction with
  | nil => exact ⟨rfl, rfl⟩
  | singleton a => cases a <;> exact ⟨rfl, rfl⟩
  | cons_cons a b xs ih _ => simp [lanes, valueBits, leftValue, rightValue, ih.1, ih.2]

theorem lanes_length (xs : Binary) :
    (lanes xs).1.length ≤ xs.length ∧ (lanes xs).2.length ≤ xs.length := by
  induction xs using List.twoStepInduction with
  | nil => simp [lanes]
  | singleton a => simp [lanes]
  | cons_cons a b xs ih _ => simp only [lanes, List.length_cons]; omega

def rawMultiply (xs : Binary) : Binary :=
  canonicalize (multiplyAcc (lanes xs).1 (lanes xs).2 [])

theorem rawMultiply_value (xs : Binary) :
    valueBits (rawMultiply xs) = leftValue xs * rightValue xs := by
  simp [rawMultiply, canonicalize_value, value_multiplyAcc, valueBits,
    (lanes_values xs).1, (lanes_values xs).2]

theorem rawMultiply_canonical (xs : Binary) : Canonical (rawMultiply xs) :=
  canonicalize_canonical _

/-- A decreasing storage allowance for the outer shift-add loop. -/
def potential (remaining multiplicand accumulator : ℕ) : ℕ :=
  accumulator + multiplicand + remaining * (multiplicand + remaining + 1) + remaining + 1

theorem potential_false (n b acc : ℕ) : potential n (b + 1) acc ≤ potential (n + 1) b acc := by
  dsimp [potential]
  nlinarith

theorem potential_true (n b acc next : ℕ) (h : next ≤ b + acc + 1) :
    potential n (b + 1) next ≤ potential (n + 1) b acc := by
  dsimp [potential]
  nlinarith

theorem lengths_le_potential (n b acc : ℕ) : b + acc + 1 ≤ potential n b acc := by
  dsimp [potential]
  omega

end AdditiveDichotomyRebuild.BinaryNaturalMultiplication
