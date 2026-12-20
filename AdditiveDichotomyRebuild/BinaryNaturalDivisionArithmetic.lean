import AdditiveDichotomyRebuild.BinaryNaturalPowerSize

/-! Arithmetic invariant of high-to-low binary long division. Each round
subtracts its current divisor weight at most once and shifts the quotient
by one bit. No division operation is used by the round itself. -/
namespace AdditiveDichotomyRebuild.BinaryNaturalDivision

/-- Numeric value of the comparison bit, always zero or one. -/
def flag (d r : ℕ) : ℕ := if d ≤ r then 1 else 0

theorem flag_le_one (d r : ℕ) : flag d r ≤ 1 := by unfold flag; split_ifs <;> omega

def arithmeticRound (s : ℕ × (ℕ × ℕ)) : ℕ × (ℕ × ℕ) :=
  (s.1 / 2, s.2.1 - s.1 * flag s.1 s.2.1, 2 * s.2.2 + flag s.1 s.2.1)

/-- The same arithmetic round with its descending weight made explicit. -/
def divideAt (b : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, r, q => (r, q)
  | k + 1, r, q =>
      let d := b * 2 ^ k
      divideAt b k (r - d * flag d r) (2 * q + flag d r)

theorem remainder_step {d r : ℕ} (hr : r < 2 * d) :
    r - d * flag d r < d ∧ d * flag d r + (r - d * flag d r) = r := by
  unfold flag
  split_ifs with h <;> simp only [mul_one, mul_zero, Nat.sub_zero] <;> omega

theorem divideAt_invariant (b k r q : ℕ) (_hb : 0 < b) (hr : r < b * 2 ^ k) :
    (divideAt b k r q).1 < b ∧
      b * (divideAt b k r q).2 + (divideAt b k r q).1 = b * q * 2 ^ k + r := by
  induction k generalizing r q with
  | zero => simpa [divideAt] using hr
  | succ k ih =>
      have hs := remainder_step (d := b * 2 ^ k) (r := r) (by simpa [pow_succ, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hr)
      have h := ih (r - b * 2 ^ k * flag (b * 2 ^ k) r)
        (2 * q + flag (b * 2 ^ k) r) hs.1
      refine ⟨h.1, ?_⟩
      change b * (divideAt b k _ _).2 + (divideAt b k _ _).1 = _
      rw [h.2]
      rw [pow_succ]
      nlinarith [hs.2]

theorem half_weight (b k : ℕ) : b * 2 ^ (k + 1) / 2 = b * 2 ^ k := by
  rw [pow_succ, ← Nat.mul_assoc]
  omega

theorem arithmeticRound_iterate (b k r q : ℕ) :
    (arithmeticRound^[k + 1] (b * 2 ^ k, r, q)).2 = divideAt b (k + 1) r q := by
  induction k generalizing r q with
  | zero => simp [arithmeticRound, divideAt]
  | succ k ih =>
      rw [Function.iterate_succ_apply]
      simp only [arithmeticRound, half_weight]
      exact ih _ _

theorem arithmeticRound_div_mod (a b k : ℕ) (hb : 0 < b)
    (ha : a < b * 2 ^ (k + 1)) :
    (arithmeticRound^[k + 1] (b * 2 ^ k, a, 0)).2 = (a % b, a / b) := by
  rw [arithmeticRound_iterate]
  have h := divideAt_invariant b (k + 1) a 0 hb ha
  simp only [Nat.mul_zero, zero_mul, zero_add] at h
  generalize he : divideAt b (k + 1) a 0 = result at h ⊢
  obtain ⟨r, q⟩ := result
  have hq : a / b = q := by
    rw [← h.2, Nat.add_comm, Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt h.1, zero_add]
  have hr : a % b = r := by
    rw [← h.2, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h.1]
  exact Prod.ext hr.symm hq.symm

end AdditiveDichotomyRebuild.BinaryNaturalDivision
