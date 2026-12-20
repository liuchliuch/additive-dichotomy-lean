import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

/-! Neither the traceless square nor the positive symmetric traceless
square has the prime-power degree forced by a unitary rank-one point orbit. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

private theorem prime_dvd_of_dvd_prime_pow {x p r : ℕ}
    (hp : p.Prime) (hx : 1 < x) (hdiv : x ∣ p^r) : p ∣ x := by
  obtain ⟨a,_,rfl⟩ := (Nat.dvd_prime_pow hp).mp hdiv
  exact dvd_pow_self p (by rintro rfl; simp at hx)

private theorem sq_prime_dvd_of_dvd_prime_pow {x p r : ℕ}
    (hp : p.Prime) (hx : p < x) (hdiv : x ∣ p^r) : p^2 ∣ x := by
  obtain ⟨a,_,rfl⟩ := (Nat.dvd_prime_pow hp).mp hdiv
  have ha : 2 ≤ a := by
    by_contra! he
    have hpos := hp.one_lt
    interval_cases a <;> simp at hx <;> omega
  exact pow_dvd_pow p ha

/-- No large traceless square has prime-power dimension. -/
theorem no_traceless_square_prime_power {d p r : ℕ}
    (hd : 5 ≤ d) (hp : p.Prime) (h : d^2-1 = p^r) : False := by
  let x := d-1
  let y := d+1
  have hx : 3 < x := by dsimp [x]; omega
  have hy : 3 < y := by dsimp [y]; omega
  have hgap : y-x = 2 := by dsimp [x,y]; omega
  have hmul : x*y = p^r := by
    have hz : x*y = d^2-1 := by
      dsimp [x,y]
      have h₁ : 1 ≤ d := by omega
      have h₂ : 1 ≤ d^2 := Nat.one_le_pow _ _ h₁
      zify [h₁,h₂]
      ring
    exact hz.trans h
  have hxdvd : x ∣ p^r := hmul ▸ dvd_mul_right x y
  have hydvd : y ∣ p^r := hmul ▸ dvd_mul_left y x
  have hp₂ : p ∣ 2 := by
    rw [← hgap]
    exact Nat.dvd_sub (prime_dvd_of_dvd_prime_pow hp (by omega) hydvd)
      (prime_dvd_of_dvd_prime_pow hp (by omega) hxdvd)
  have he := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp₂
  subst p
  have hbad := Nat.dvd_sub (sq_prime_dvd_of_dvd_prime_pow hp (by omega) hydvd)
    (sq_prime_dvd_of_dvd_prime_pow hp (by omega) hxdvd)
  rw [hgap] at hbad
  exact (by decide : ¬ 2^2 ∣ (2:ℕ)) hbad

private theorem no_shifted_product_prime_power {x y p r : ℕ}
    (hx : 3 < x) (hy : 3 < y) (hp : p.Prime)
    (hgap : x + 3 = 2*y ∨ 2*x + 3 = y) (h : x*y = p^r) : False := by
  have hxdvd : x ∣ p^r := h ▸ dvd_mul_right x y
  have hydvd : y ∣ p^r := h ▸ dvd_mul_left y x
  have hdvd (k : ℕ) (h₁ : k ∣ x) (h₂ : k ∣ y) : k ∣ 3 := by
    rcases hgap with hEq | hEq
    · convert Nat.dvd_sub (dvd_mul_of_dvd_right h₂ 2) h₁ using 1; omega
    · convert Nat.dvd_sub h₂ (dvd_mul_of_dvd_right h₁ 2) using 1; omega
  have hp₃ := hdvd p (prime_dvd_of_dvd_prime_pow hp (by omega) hxdvd)
    (prime_dvd_of_dvd_prime_pow hp (by omega) hydvd)
  have he := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)).mp hp₃
  subst p
  exact (by decide : ¬ 3^2 ∣ (3:ℕ)) (hdvd _
    (sq_prime_dvd_of_dvd_prime_pow hp hx hxdvd) (sq_prime_dvd_of_dvd_prime_pow hp hy hydvd))

/-- No large positive symmetric traceless square has prime-power
dimension, regardless of the parity of the original degree. -/
theorem no_symmetric_traceless_square_prime_power {d p r : ℕ}
    (hd : 8 ≤ d) (hp : p.Prime) (h : d*(d+1)/2-1 = p^r) : False := by
  rcases Nat.even_or_odd d with he | ho
  · obtain ⟨k,hk⟩ := he
    have heq : d = 2*k := by omega
    have hk₄ : 4 ≤ k := by omega
    rw [heq, show (2*k)*(2*k+1)=k*(2*k+1)*2 by ring,
      Nat.mul_div_cancel _ (by decide : 0 < (2:ℕ))] at h
    have hprod : (2*k-1)*(k+1)+1 = k*(2*k+1) := by
      zify [show 1 ≤ 2*k by omega]
      ring
    rw [← hprod,Nat.add_sub_cancel] at h
    exact no_shifted_product_prime_power (by omega) (by omega) hp (Or.inl (by omega)) h
  · obtain ⟨k,rfl⟩ := ho
    rw [show (2*k+1)*(2*k+1+1)=(2*k+1)*(k+1)*2 by ring,
      Nat.mul_div_cancel _ (by decide : 0 < (2:ℕ)),
      show (2*k+1)*(k+1)=k*(2*k+3)+1 by ring, Nat.add_sub_cancel] at h
    exact no_shifted_product_prime_power (by omega) (by omega) hp (Or.inr (by omega)) h

end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
