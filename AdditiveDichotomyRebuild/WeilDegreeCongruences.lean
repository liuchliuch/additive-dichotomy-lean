import Mathlib

/-!
# Parity constraints for integral binary Weil degrees

Reducing `3 * d = 2 ^ a + s` modulo three determines the parity of
`a` for each correction `s` in `{1, -1, 2, -2}`. These are arithmetic
constraints on the degree equation alone.
-/

namespace AdditiveDichotomyRebuild.WeilDegreeCongruences

theorem two_pow_mod_three_of_even {a : ℕ} (ha : Even a) :
    (2 : ZMod 3) ^ a = 1 := by
  obtain ⟨k, hk⟩ := ha
  have he : a = 2 * k := by omega
  rw [he, pow_mul, show (2 : ZMod 3) ^ 2 = 1 by decide, one_pow]

theorem two_pow_mod_three_of_odd {a : ℕ} (ha : Odd a) :
    (2 : ZMod 3) ^ a = 2 := by
  obtain ⟨k, hk⟩ := ha
  have he : a = 2 * k + 1 := by omega
  rw [he, pow_add, pow_mul, show (2 : ZMod 3) ^ 2 = 1 by decide]
  simp

theorem degree_mod_three {d s : ℤ} {a : ℕ}
    (hdegree : 3 * d = (2 : ℤ) ^ a + s) :
    (0 : ZMod 3) = (2 : ZMod 3) ^ a + (s : ZMod 3) := by
  have h := congrArg (fun z : ℤ => (z : ZMod 3)) hdegree
  push_cast at h
  rw [show (3 : ZMod 3) = 0 by decide, zero_mul] at h
  exact h

/-- The two unitary corrections have the required parity, derived from
integrality rather than put into the numerical branch as another premise. -/
theorem unit_shift_parity {d s : ℤ} {a : ℕ}
    (hdegree : 3 * d = (2 : ℤ) ^ a + s) (hs : s = 1 ∨ s = -1) :
    (Even a ∧ s = -1) ∨ (Odd a ∧ s = 1) := by
  have hmod := degree_mod_three hdegree
  rcases Nat.even_or_odd a with he | ho
  · left
    refine ⟨he, ?_⟩
    rcases hs with hs | hs
    · rw [two_pow_mod_three_of_even he, hs] at hmod
      norm_num at hmod
      exact False.elim ((by decide : (0 : ZMod 3) ≠ 2) hmod)
    · exact hs
  · right
    refine ⟨ho, ?_⟩
    rcases hs with hs | hs
    · exact hs
    · rw [two_pow_mod_three_of_odd ho, hs] at hmod
      norm_num at hmod

theorem plus_two_shift_even {d : ℤ} {a : ℕ}
    (hdegree : 3 * d = (2 : ℤ) ^ a + 2) : Even a := by
  rcases Nat.even_or_odd a with he | ho
  · exact he
  · have hmod := degree_mod_three hdegree
    rw [two_pow_mod_three_of_odd ho] at hmod
    norm_num at hmod
    exact False.elim ((by decide : (0 : ZMod 3) ≠ 4) hmod)

theorem minus_two_shift_odd {d : ℤ} {a : ℕ}
    (hdegree : 3 * d = (2 : ℤ) ^ a + (-2)) : Odd a := by
  rcases Nat.even_or_odd a with he | ho
  · have hmod := degree_mod_three hdegree
    rw [two_pow_mod_three_of_even he] at hmod
    norm_num at hmod
  · exact ho

/-- Actual natural dimensions and a real displayed quotient satisfy the
same integer equation. Natural division is never substituted for `/ 3`. -/
theorem integer_degree_equation_of_real_quotient {d a : ℕ} {s : ℤ}
    (hdegree : (d : ℝ) = ((2 : ℝ) ^ a + (s : ℝ)) / 3) :
    (3 : ℤ) * (d : ℤ) = (2 : ℤ) ^ a + s := by
  have hreal : (3 : ℝ) * (d : ℝ) = (2 : ℝ) ^ a + (s : ℝ) := by
    have h := (eq_div_iff (by norm_num : (3 : ℝ) ≠ 0)).mp hdegree
    simpa only [mul_comm] using h
  exact_mod_cast hreal

end AdditiveDichotomyRebuild.WeilDegreeCongruences
