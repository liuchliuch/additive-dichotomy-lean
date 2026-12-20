import Mathlib.Tactic

/-! The two form-adjoint components cannot both have their projective
point traces in defining prime three. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

private theorem three_form_negative_trace_not_full {a d : ℕ} {s : ℤ}
    (ha : 3 ≤ a) (hd : 3 ≤ d) (hs : s=1 ∨ s=-1) :
    let q := (3 : ℂ)^a
    let N := (q^2-1)/2
    let D := (d : ℂ)*((d : ℂ)-(s : ℂ))/2
    D ≠ N-1 := by
  dsimp only
  intro h
  let q : ℤ := (3 : ℤ)^a
  have hq : 27 ≤ q := by
    change (27 : ℤ) ≤ (3 : ℤ)^a
    exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < (3 : ℕ)) ha : (3 : ℕ)^3 ≤ 3^a)
  have hdZ : (3 : ℤ) ≤ d := by exact_mod_cast hd
  have he : (d : ℤ)*((d : ℤ)-s)=q^2-3 := by
    change (d : ℤ)*((d : ℤ)-s)=((3 : ℤ)^a)^2-3
    exact_mod_cast (show (d : ℂ)*((d : ℂ)-(s : ℂ))=((3 : ℂ)^a)^2-3 by
      linear_combination 2*h)
  rcases hs with rfl|rfl
  · by_cases hle : (d : ℤ) ≤ q
    · have hmul : (d : ℤ)*((d : ℤ)-1) ≤ q*(q-1) :=
        mul_le_mul hle (by omega) (by omega) (by omega)
      nlinarith only [he,hmul,hq]
    · have hmul : (q+1)*q ≤ (d : ℤ)*((d : ℤ)-1) :=
        mul_le_mul (by omega) (by omega) (by omega) (by omega)
      nlinarith only [he,hmul,hq]
  · rw [sub_neg_eq_add] at he
    by_cases hle : (d : ℤ) ≤ q-1
    · have hmul : (d : ℤ)*((d : ℤ)+1) ≤ (q-1)*q :=
        mul_le_mul hle (by omega) (by omega) (by omega)
      nlinarith only [he,hmul,hq]
    · have hmul : q*(q+1) ≤ (d : ℤ)*((d : ℤ)+1) :=
        mul_le_mul (by omega) (by omega) (by omega) (by omega)
      nlinarith only [he,hmul,hq]

/-- The negative-constituent point traces rule out divisibility by nine. -/
theorem three_form_not_nine_dvd_of_negative_trace {a d : ℕ} {s : ℤ}
    (ha : 3 ≤ a) (hd : 3 ≤ d) (hs : s=1 ∨ s=-1) :
    let q := (3 : ℂ)^a
    let N := (q^2-1)/2
    let D := (d : ℂ)*((d : ℂ)-(s : ℂ))/2
    (D=N-1 ∨ 2*D=N-1+q ∨ 2*D=N-1-q) → ¬9 ∣ d := by
  dsimp only
  intro h h9
  have hZ : ∃ t : ℤ, 2*(d : ℤ)*((d : ℤ)-s) = ((3 : ℤ)^a)^2-3+t*(3 : ℤ)^a := by
    rcases h with h|h|h
    · exact (three_form_negative_trace_not_full ha hd hs h).elim
    · use 2
      exact_mod_cast (show (2 : ℂ)*(d : ℂ)*((d : ℂ)-(s : ℂ)) =
        ((3 : ℂ)^a)^2-3+2*(3 : ℂ)^a by linear_combination 2*h)
    · use -2
      exact_mod_cast (show (2 : ℂ)*(d : ℂ)*((d : ℂ)-(s : ℂ)) =
        ((3 : ℂ)^a)^2-3+(-2)*(3 : ℂ)^a by linear_combination 2*h)
  obtain ⟨t,he⟩ := hZ
  have hm := congrArg (fun z : ℤ => (z : ZMod 9)) he
  push_cast at hm
  have hd0 : (d : ZMod 9)=0 := (ZMod.natCast_eq_zero_iff _ _).mpr h9
  have hq0 : (3 : ZMod 9)^a=0 := pow_eq_zero_of_le (by omega : 2 ≤ a)
    (by decide : (3 : ZMod 9)^2=0)
  rw [hd0,hq0] at hm
  have hh : (0 : ZMod 9) = -3 := by simpa only [mul_zero,zero_mul,zero_pow (by decide : (2 : ℕ) ≠ 0),
    zero_sub,add_zero] using hm
  exact (by decide : (0 : ZMod 9) ≠ -3) hh

/-- The positive and negative form-adjoint components cannot both occur
as projective-point quotients in prime three. -/
theorem no_three_positive_and_negative_form_traces {a d : ℕ} {s : ℤ}
    (ha : 3 ≤ a) (hd : 3 ≤ d) (hs : s=1 ∨ s=-1) :
    let q := (3 : ℂ)^a
    let N := (q^2-1)/2
    let Dm := (d : ℂ)*((d : ℂ)-(s : ℂ))/2
    let Dp := (d : ℂ)*((d : ℂ)+(s : ℂ))/2-1
    (Dm=N-1 ∨ 2*Dm=N-1+q ∨ 2*Dm=N-1-q) →
    (Dp=N-1 ∨ 2*Dp=N-1+q ∨ 2*Dp=N-1-q) → False := by
  dsimp only
  intro hm hp
  let q : ℚ := (3 : ℚ)^a
  let N : ℚ := (q^2-1)/2
  let Dm : ℚ := (d : ℚ)*((d : ℚ)-(s : ℚ))/2
  let Dp : ℚ := (d : ℚ)*((d : ℚ)+(s : ℚ))/2-1
  have hm' : 2*Dm=N-1+q ∨ 2*Dm=N-1-q := by
    rcases hm with h|h|h
    · exact (three_form_negative_trace_not_full ha hd hs h).elim
    · left
      apply Rat.cast_injective (α := ℂ)
      push_cast [Dm,N,q]
      exact h
    · right
      apply Rat.cast_injective (α := ℂ)
      push_cast [Dm,N,q]
      exact h
  have hp' : Dp=N-1 ∨ 2*Dp=N-1+q ∨ 2*Dp=N-1-q := by
    rcases hp with h|h|h
    · left
      apply Rat.cast_injective (α := ℂ)
      push_cast [Dp,N,q]
      exact h
    · right; left
      apply Rat.cast_injective (α := ℂ)
      push_cast [Dp,N,q]
      exact h
    · right; right
      apply Rat.cast_injective (α := ℂ)
      push_cast [Dp,N,q]
      exact h
  have hq : 27 ≤ q := by
    change (27 : ℚ) ≤ (3 : ℚ)^a
    exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < (3 : ℕ)) ha : (3 : ℕ)^3 ≤ 3^a)
  have hdQ : (3 : ℚ) ≤ d := by exact_mod_cast hd
  have hsQ : (s : ℚ) ≤ 1 := by rcases hs with rfl|rfl <;> norm_num
  have hN : 3*q+1 < N := by
    change _ < (q^2-1)/2
    have hprod : 0 < (q-7)*q := mul_pos (by linarith) (by linarith)
    nlinarith only [hprod,hq]
  have hD : 2*Dm ≤ N-1+q := by rcases hm' with h|h <;> linarith only [h,hq]
  have hdq : (d : ℚ) < q-1 := by
    by_contra! hdq
    have hprod : (q-1)*(q-2) ≤ (d : ℚ)*((d : ℚ)-(s : ℚ)) :=
      mul_le_mul hdq (by linarith) (by linarith) (by positivity)
    have hpos : 0 < (q-1)*(q-7) := mul_pos (by linarith) (by linarith)
    dsimp only [Dm,N] at hD
    nlinarith only [hD,hprod,hpos]
  have hdiff : Dp-Dm=(s : ℚ)*(d : ℚ)-1 := by dsimp [Dp,Dm]; ring
  rcases hs with rfl|rfl <;> norm_num at hdiff <;>
    rcases hm' with h|h <;> rcases hp' with h'|h'|h' <;>
    linarith only [h,h',hdiff,hq,hN,hdq,hdQ]

end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
