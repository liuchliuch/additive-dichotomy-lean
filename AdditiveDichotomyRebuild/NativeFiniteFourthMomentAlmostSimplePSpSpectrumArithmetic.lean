import AdditiveDichotomyRebuild.NativeDyadicMomentDegrees
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.LinearCombination

namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open NativeDyadicMomentDegrees
noncomputable section

private theorem no_large_square_sub_one_power_two {n k : ℕ} (hn : 4 ≤ n)
    (h : (n : ℂ) ^ 2 = (2 : ℂ) ^ k + 1) : False := by
  have hs : n ^ 2 = 2 ^ k + 1 := by exact_mod_cast h
  have hprod : (n - 1) * (n + 1) = 2 ^ k := by
    calc
      _ = n * (n + 1) - (n + 1) := by rw [Nat.sub_mul, one_mul]
      _ = (n ^ 2 + n) - (n + 1) := by rw [Nat.mul_add, Nat.mul_one, ← pow_two]
      _ = _ := by rw [hs, add_assoc, add_comm 1 n, Nat.add_sub_cancel]
  have hleft : n - 1 ∣ 2 ^ k := hprod ▸ dvd_mul_right (n - 1) (n + 1)
  have hright : n + 1 ∣ 2 ^ k := hprod ▸ dvd_mul_left (n + 1) (n - 1)
  obtain ⟨u, -, hu⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hleft
  obtain ⟨v, -, hv⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hright
  have huv : u ≤ v := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (by omega)
  have hd : 2 ^ u ∣ (2 : ℕ) ^ v - 2 ^ u :=
    Nat.dvd_sub (pow_dvd_pow 2 huv) (dvd_refl _)
  have he : (2 : ℕ) ^ v - 2 ^ u = 2 := by omega
  rw [he] at hd
  have hle := Nat.le_of_dvd (by decide : 0 < 2) hd
  omega

private theorem no_three_degree_square {a j : ℕ} (ha : 3 ≤ a) (hj : 4 ≤ j)
    {s : ℤ} (hs : s = 1 ∨ s = -1)
    (h : (2 * (2 : ℂ) ^ j) ^ 2 = ((3 : ℂ) ^ a + (s : ℂ)) ^ 2) : False := by
  have hZ : (2 * (2 : ℤ) ^ j) ^ 2 = ((3 : ℤ) ^ a + s) ^ 2 := by exact_mod_cast h
  have hfac : (2 * (2 : ℤ) ^ j - ((3 : ℤ) ^ a + s)) *
      (2 * (2 : ℤ) ^ j + ((3 : ℤ) ^ a + s)) = 0 := by linear_combination hZ
  rcases mul_eq_zero.mp hfac with he | he
  · exact no_base_three_degree (by omega) hj hs (sub_eq_zero.mp he)
  · have h3 : (27 : ℤ) ≤ (3 : ℤ) ^ a := by
      exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 3) ha : (3 : ℕ) ^ 3 ≤ 3 ^ a)
    have hpos : (0 : ℤ) ≤ (2 : ℤ) ^ j := pow_nonneg (by decide) _
    rcases hs with rfl | rfl <;> omega

/-- None of the three possible compressed symplectic point traces
matches the trace-zero dimension of a dyadic source over three or five. -/
theorem no_dyadic_psp_point_trace_cases {p a j : ℕ} (hp : p = 3 ∨ p = 5)
    (ha : 3 ≤ a) (hj : 4 ≤ j) :
    let x := (p : ℂ) ^ a
    let N := (x ^ 2 - 1) / ((p : ℂ) - 1)
    let D := ((2 : ℂ) ^ j) ^ 2 - 1
    ¬ (D = N - 1 ∨ 2 * D = N - 1 + x ∨ 2 * D = N - 1 - x) := by
  dsimp only
  rcases hp with rfl | rfl
  · have h3 : 4 ≤ (3 : ℕ) ^ a :=
      le_trans (by decide : 4 ≤ 3 ^ 3) (Nat.pow_le_pow_right (by decide : 0 < 3) ha)
    rintro (h | h | h)
    · apply no_large_square_sub_one_power_two (n := 3 ^ a) (k := j * 2 + 1) h3
      push_cast
      rw [pow_add, pow_mul]
      push_cast at h
      norm_num at h ⊢
      linear_combination -2 * h
    · apply no_three_degree_square ha hj (s := 1) (Or.inl rfl)
      norm_num at h ⊢
      linear_combination 2 * h
    · apply no_three_degree_square ha hj (s := -1) (Or.inr rfl)
      norm_num at h ⊢
      linear_combination 2 * h
  · have h5 : 125 ≤ (5 : ℕ) ^ a :=
      Nat.pow_le_pow_right (by decide : 0 < 5) ha
    rintro (h | h | h)
    · apply no_large_square_sub_one_power_two (n := 5 ^ a) (k := j * 2 + 2) (by omega)
      push_cast
      rw [pow_add, pow_mul]
      norm_num at h ⊢
      linear_combination -4 * h
    · apply no_large_square_sub_one_power_two (n := 5 ^ a + 2) (k := j * 2 + 3) (by omega)
      push_cast
      rw [pow_add, pow_mul]
      norm_num at h ⊢
      linear_combination -4 * h
    · apply no_large_square_sub_one_power_two (n := 5 ^ a - 2) (k := j * 2 + 3) (by omega)
      rw [Nat.cast_sub (by omega : 2 ≤ (5 : ℕ) ^ a)]
      push_cast
      rw [pow_add, pow_mul]
      norm_num at h ⊢
      linear_combination -4 * h

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
