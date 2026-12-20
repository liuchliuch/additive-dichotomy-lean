import Mathlib.Tactic

/-! The unsigned and signed point spectra combine to determine the
prime-five degree, including the transpose sign. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

/-- The negative constituent's signed spectrum first forces the
represented degree to be prime to the defining prime. -/
theorem not_five_dvd_degree_of_signed_trace {d a : ℕ} {s : ℤ} (ha : a ≠ 0) :
    let q := (5 : ℂ)^a
    let N := (q^2-1)/4
    let D := (d : ℂ) * ((d : ℂ) - (s : ℂ))/2
    (D = N ∨ 2*D = N) → ¬5 ∣ d := by
  dsimp only
  intro h hd
  have hZ : ∃ c : ℤ, c * (d : ℤ) * ((d : ℤ) - s) = ((5 : ℤ)^a)^2 - 1 := by
    rcases h with h | h
    · use 2
      exact_mod_cast (show (2 : ℂ) * (d : ℂ) * ((d : ℂ) - (s : ℂ)) =
        ((5 : ℂ)^a)^2 - 1 by linear_combination 4 * h)
    · use 4
      exact_mod_cast (show (4 : ℂ) * (d : ℂ) * ((d : ℂ) - (s : ℂ)) =
        ((5 : ℂ)^a)^2 - 1 by linear_combination 4 * h)
  obtain ⟨c, hc⟩ := hZ
  have hm := congrArg (fun z : ℤ => (z : ZMod 5)) hc
  push_cast at hm
  have hd0 : (d : ZMod 5) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  rw [hd0, mul_zero, zero_mul, show (5 : ZMod 5) = 0 by decide, zero_pow ha, zero_pow (by decide),
    zero_sub] at hm
  exact (by decide : (0 : ZMod 5) ≠ -1) hm

/-- The compatible signed and unsigned trace alternatives give the exact
degree with the sign prescribed by the invariant bilinear form. -/
theorem five_degree_of_signed_unsigned_trace {d a : ℕ} {s : ℤ}
    (hd : 3 ≤ d) (ha : 2 ≤ a) (hs : s = 1 ∨ s = -1) :
    let q := (5 : ℂ)^a
    let N := (q^2-1)/4
    let Dm := (d : ℂ) * ((d : ℂ) - (s : ℂ))/2
    let Dp := (d : ℂ) * ((d : ℂ) + (s : ℂ))/2-1
    (Dm = N ∨ 2*Dm = N) →
    (Dp = N-1 ∨ 2*Dp = N-1+q ∨ 2*Dp = N-1-q) →
    2 * (d : ℤ) = (5 : ℤ)^a + s := by
  dsimp only
  intro hm hp
  let q : ℚ := (5 : ℚ)^a
  let N : ℚ := (q^2-1)/4
  let Dm : ℚ := (d : ℚ) * ((d : ℚ) - (s : ℚ))/2
  let Dp : ℚ := (d : ℚ) * ((d : ℚ) + (s : ℚ))/2-1
  have hm' : Dm = N ∨ 2*Dm = N := by
    rcases hm with h|h
    · left
      apply Rat.cast_injective (α := ℂ)
      push_cast [Dm, N, q]
      exact h
    · right
      apply Rat.cast_injective (α := ℂ)
      push_cast [Dm, N, q]
      exact h
  have hp' : Dp = N-1 ∨ 2*Dp = N-1+q ∨ 2*Dp = N-1-q := by
    rcases hp with h|h|h
    · left
      apply Rat.cast_injective (α := ℂ)
      push_cast [Dp, N, q]
      exact h
    · right; left
      apply Rat.cast_injective (α := ℂ)
      push_cast [Dp, N, q]
      exact h
    · right; right
      apply Rat.cast_injective (α := ℂ)
      push_cast [Dp, N, q]
      exact h
  have hq : 25 ≤ q := by
    change (25 : ℚ) ≤ (5 : ℚ)^a
    exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < (5 : ℕ)) ha : (5 : ℕ)^2 ≤ 5^a)
  have hN : 3*q + 1 < N := by
    change _ < (q^2-1)/4
    have he : 0 < (q-14)*q := mul_pos (by linarith) (by linarith)
    nlinarith only [he, hq]
  have hdQ : (3 : ℚ) ≤ d := by exact_mod_cast hd
  have hDm : Dm ≤ N := by rcases hm' with h|h <;> linarith only [h,hN,hq]
  have hsQ : (s : ℚ) ≤ 1 := by rcases hs with rfl | rfl <;> norm_num
  have hprod₁ : 0 ≤ (d : ℚ)*(1-(s : ℚ)) := mul_nonneg (by positivity) (by linarith)
  have hprod₂ : 0 ≤ (d : ℚ)*((d : ℚ)-2) := mul_nonneg (by positivity) (by linarith)
  have hdq : (d : ℚ) < q := by
    by_contra! hh
    have he := mul_nonneg (sub_nonneg.mpr hh) (show 0 ≤ (d : ℚ)+q by linarith)
    change (d : ℚ)*((d : ℚ)-(s : ℚ))/2 ≤ (q^2-1)/4 at hDm
    nlinarith only [he, hprod₁, hprod₂, hDm]
  have hed : Dm - Dp = 1 - (s : ℚ)*(d : ℚ) := by dsimp [Dm,Dp]; ring
  have he : 2 * (d : ℚ) = q + (s : ℚ) := by
    rcases hs with rfl | rfl <;> norm_num at hed ⊢ <;>
      rcases hm' with h | h <;> rcases hp' with h' | h' | h' <;>
      linarith only [h,h',hed,hq,hN,hdQ,hdq]
  change 2*(d : ℚ) = (5 : ℚ)^a + (s : ℚ) at he
  exact_mod_cast he

end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
