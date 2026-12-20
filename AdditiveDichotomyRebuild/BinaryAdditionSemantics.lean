import AdditiveDichotomyRebuild.BinaryAdditionMachine

/-!
The operational addition primitive uses ordinary little-endian positional
values. This module proves that canonical natural encodings remain canonical
under that addition and connects the actual output to Mathlib's `decodeNat`.
The decoder is not identified with positional evaluation on malformed payloads.
-/
namespace AdditiveDichotomyRebuild.BinaryAdditionMachine

open ComputationalBitModel Computability

/-- Empty denotes zero; a nonempty canonical payload ends in a one bit. -/
def Canonical : Binary → Prop
  | [] => True
  | [b] => b = true
  | _ :: b :: bs => Canonical (b :: bs)

theorem canonical_tail {b : Bool} {bs : Binary}
    (h : Canonical (b :: bs)) : Canonical bs := by
  cases bs <;> simpa [Canonical] using h

theorem canonical_prepend (b : Bool) (bs : Binary)
    (h : Canonical bs) (hne : bs ≠ []) : Canonical (b :: bs) := by
  cases bs with
  | nil => contradiction
  | cons c cs => exact h

theorem canonical_encodePosNum (n : PosNum) : Canonical (encodePosNum n) := by
  induction n with
  | one => rfl
  | bit0 n ih => exact canonical_prepend false _ ih (encodePosNum_nonempty n)
  | bit1 n ih => exact canonical_prepend true _ ih (encodePosNum_nonempty n)

theorem canonical_encodeNat (n : ℕ) : Canonical (encodeNat n) := by
  unfold encodeNat
  generalize (n : Num) = m
  cases m with
  | zero => trivial
  | pos m => exact canonical_encodePosNum m

/-- The recursive decoder has the ordinary little-endian recurrence whenever
the more significant tail is nonempty. Its empty-tail corner needs canonicity. -/
theorem decodeNat_cons_nonempty (b : Bool) (bs : Binary) (hne : bs ≠ []) :
    decodeNat (b :: bs) = bitValue b + 2 * decodeNat bs := by
  cases b <;>
    simp [decodeNat, decodeNum, decodePosNum, hne, bitValue,
      Num.cast_pos, PosNum.cast_bit0, PosNum.cast_bit1] <;> omega

theorem decodeNat_eq_valueBits (bs : Binary) (h : Canonical bs) :
    decodeNat bs = valueBits bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
      cases bs with
      | nil =>
          have hb : b = true := h
          subst b
          rfl
      | cons c cs =>
          rw [decodeNat_cons_nonempty b (c :: cs) (List.cons_ne_nil _ _),
            ih (canonical_tail h)]
          rfl

theorem valueBits_encodeNat (n : ℕ) : valueBits (encodeNat n) = n := by
  rw [← decodeNat_eq_valueBits _ (canonical_encodeNat n), decode_encodeNat]

/-- The most significant occupied pair has at least one active operand bit. -/
def Active : Binary → Prop
  | [] => True
  | [a] => a = true
  | a :: b :: rest => if rest = [] then a = true ∨ b = true else Active rest

theorem interleave_eq_nil (as bs : Binary) :
    interleave as bs = [] ↔ as = [] ∧ bs = [] := by
  cases as <;> cases bs <;> simp [interleave]

theorem active_interleave (as bs : Binary)
    (ha : Canonical as) (hb : Canonical bs) : Active (interleave as bs) := by
  induction as, bs using interleave.induct with
  | case1 => simp [interleave, Active]
  | case2 a as ih =>
      rw [interleave, Active]
      split_ifs with h
      · have he : as = [] := ((interleave_eq_nil as []).mp h).1
        subst as
        exact Or.inl ha
      · exact ih (canonical_tail ha) hb
  | case3 b bs ih =>
      rw [interleave, Active]
      split_ifs with h
      · have he : bs = [] := ((interleave_eq_nil [] bs).mp h).2
        subst bs
        exact Or.inr hb
      · exact ih ha (canonical_tail hb)
  | case4 a as b bs ih =>
      rw [interleave, Active]
      split_ifs with h
      · obtain ⟨he, hf⟩ := (interleave_eq_nil as bs).mp h
        subst as
        subst bs
        exact Or.inl ha
      · exact ih (canonical_tail ha) (canonical_tail hb)

theorem addRaw_nonempty (bits : Binary) (carry : Bool) (hne : bits ≠ []) :
    addRaw carry bits ≠ [] := by
  cases bits with
  | nil => contradiction
  | cons a bits => cases bits <;> simp [addRaw]

theorem canonical_addRaw (bits : Binary) (carry : Bool) (h : Active bits) :
    Canonical (addRaw carry bits) := by
  induction bits using List.twoStepInduction generalizing carry with
  | nil => cases carry <;> simp [addRaw, Canonical]
  | singleton a =>
      have ha : a = true := h
      subst a
      cases carry <;> simp [addRaw, Canonical, sumBit, carryBit]
  | cons_cons a b rest ih _ =>
      by_cases hn : rest = []
      · subst rest
        cases a <;> cases b <;> cases carry <;>
          simp_all [Active, addRaw, Canonical, sumBit, carryBit]
      · have ht : Active rest := by simpa [Active, hn] using h
        exact canonical_prepend _ _ (ih _ ht) (addRaw_nonempty rest _ hn)

theorem canonical_addBits (as bs : Binary)
    (ha : Canonical as) (hb : Canonical bs) : Canonical (addBits as bs) :=
  canonical_addRaw _ _ (active_interleave as bs ha hb)

/-- Correctness for the actual Mathlib decoder, with its precise canonicity
domain rather than an incorrect assumption about arbitrary bitstrings. -/
theorem decodeNat_addBits (as bs : Binary)
    (ha : Canonical as) (hb : Canonical bs) :
    decodeNat (addBits as bs) = decodeNat as + decodeNat bs := by
  rw [decodeNat_eq_valueBits _ (canonical_addBits as bs ha hb), value_addBits,
    decodeNat_eq_valueBits as ha, decodeNat_eq_valueBits bs hb]

/-- The emitted payload denotes the exact sum of the two encoded naturals. -/
theorem decodeNat_addBits_encodeNat (a b : ℕ) :
    decodeNat (addBits (encodeNat a) (encodeNat b)) = a + b := by
  simpa using decodeNat_addBits _ _ (canonical_encodeNat a) (canonical_encodeNat b)

theorem interleave_length (as bs : Binary) :
    (interleave as bs).length = 2 * max as.length bs.length := by
  induction as, bs using interleave.induct with
  | case1 => simp [interleave]
  | case2 a as ih => simp [interleave, ih]; omega
  | case3 b bs ih => simp [interleave, ih]; omega
  | case4 a as b bs ih => simp [interleave, ih]; omega

/-- The arithmetic interpretation and the concrete operational run concern
the same output bits. The input representation has twice the longer payload's
length, and the physical machine leaves every work stack empty. -/
theorem natural_addition_run (a b : ℕ) :
    ∃ output : Binary,
      decodeNat output = a + b ∧
      Nonempty (machine.OutputsWithin (interleave (encodeNat a) (encodeNat b)) output
        (4 * max (encodeNat a).length (encodeNat b).length + 3)) := by
  refine ⟨addBits (encodeNat a) (encodeNat b), decodeNat_addBits_encodeNat a b, ?_⟩
  have run := outputsWithin (interleave (encodeNat a) (encodeNat b))
  have he : 2 * (interleave (encodeNat a) (encodeNat b)).length + 3 =
      4 * max (encodeNat a).length (encodeNat b).length + 3 := by
    rw [interleave_length]
    omega
  rw [he] at run
  exact ⟨run⟩

end AdditiveDichotomyRebuild.BinaryAdditionMachine
