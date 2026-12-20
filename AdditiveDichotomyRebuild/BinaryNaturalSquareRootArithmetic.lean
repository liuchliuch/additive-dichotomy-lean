import AdditiveDichotomyRebuild.BinaryNaturalDivision
import Mathlib.Data.Nat.Sqrt

/-! Exact high-to-low integer square root. Each round tests the square of
one candidate and adds at most its current binary weight. -/
namespace AdditiveDichotomyRebuild.BinaryNaturalSquareRoot

open BinaryNaturalDivision (flag flag_le_one)

def nextRoot (n w r : ℕ) : ℕ := r + w * flag ((r + w) ^ 2) n

def arithmeticRound (s : ℕ × (ℕ × ℕ)) : ℕ × (ℕ × ℕ) :=
  (s.1, s.2.1 / 2, nextRoot s.1 s.2.1 s.2.2)

def searchAt (n : ℕ) : ℕ → ℕ → ℕ
  | 0, r => r
  | k + 1, r => searchAt n k (nextRoot n (2 ^ k) r)

theorem nextRoot_le_add (n w r : ℕ) : nextRoot n w r ≤ r + w := by
  unfold nextRoot
  have h := Nat.mul_le_mul_left w (flag_le_one ((r + w) ^ 2) n)
  omega

theorem searchAt_correct (n k r : ℕ) (hlo : r ≤ Nat.sqrt n)
    (hhi : Nat.sqrt n < r + 2 ^ k) : searchAt n k r = Nat.sqrt n := by
  induction k generalizing r with
  | zero => simp only [pow_zero] at hhi; simp only [searchAt]; omega
  | succ k ih =>
      rw [searchAt]
      by_cases hc : r + 2 ^ k ≤ Nat.sqrt n
      · have ht : (r + 2 ^ k) ^ 2 ≤ n := Nat.le_sqrt'.mp hc
        simp only [nextRoot, flag, ht, ite_true, mul_one]
        apply ih _ hc
        rw [pow_succ] at hhi
        omega
      · have ht : ¬ (r + 2 ^ k) ^ 2 ≤ n := by simpa only [← Nat.le_sqrt'] using hc
        simp only [nextRoot, flag, ht, ite_false, mul_zero, add_zero]
        exact ih r hlo (by omega)

theorem half_power (k : ℕ) : 2 ^ (k + 1) / 2 = 2 ^ k := by
  rw [pow_succ]
  omega

theorem arithmeticRound_iterate (n k r : ℕ) :
    (arithmeticRound^[k + 1] (n, 2 ^ k, r)).2.2 = searchAt n (k + 1) r := by
  induction k generalizing r with
  | zero => simp [arithmeticRound, searchAt]
  | succ k ih =>
      rw [Function.iterate_succ_apply]
      simp only [arithmeticRound, half_power]
      exact ih _

theorem arithmeticRound_sqrt (n k : ℕ) (hn : n < 2 ^ (k + 1)) :
    (arithmeticRound^[k + 1] (n, 2 ^ k, 0)).2.2 = Nat.sqrt n := by
  rw [arithmeticRound_iterate]
  exact searchAt_correct n (k + 1) 0 (Nat.zero_le _) (by
    simpa only [zero_add] using (Nat.sqrt_le_self n).trans_lt hn)

end AdditiveDichotomyRebuild.BinaryNaturalSquareRoot
