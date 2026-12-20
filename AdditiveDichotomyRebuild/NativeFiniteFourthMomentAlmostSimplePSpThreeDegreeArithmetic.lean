import Mathlib.Tactic

/-! The three unweighted point traces give exactly the two prime-three
Weil degrees. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

private theorem nat_eq_square_of_coprime_product {u v d : ℕ}
    (hc : u.Coprime v) (h : u*v = d^2) : ∃ w : ℕ, u = w^2 := by
  apply exists_eq_pow_of_mul_eq_pow _ h
  change IsUnit (u.gcd v)
  rw [hc.gcd_eq_one]
  exact isUnit_one

private theorem three_dvd_of_one_lt_dvd_pow {a n : ℕ} (hn : 1 < n)
    (h : n ∣ (3 : ℕ)^a) : 3 ∣ n := by
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 3)).mp h
  have hk0 : k ≠ 0 := by rintro rfl; simp [hk] at hn
  rw [hk]
  exact dvd_pow_self 3 hk0

private theorem no_three_full_point_degree {a d : ℕ} (ha : 2 ≤ a)
    (h : ((3 : ℕ)^a)^2 = 2*d^2+1) : False := by
  have hqa : 9 ≤ (3 : ℕ)^a :=
    Nat.pow_le_pow_right (by decide : 0 < (3 : ℕ)) ha
  have hO : Odd ((3 : ℕ)^a) := (by decide : Odd (3 : ℕ)).pow
  obtain ⟨u, hu⟩ := hO
  let v := u+1
  have hcop : u.Coprime v := by rw [show v = u+1 from rfl, Nat.coprime_self_add_right]; simp
  have h2v : 2*v=(3 : ℕ)^a+1 := by dsimp [v]; omega
  have huv : u*(2*v)=d^2 := by
    rw [hu] at h
    dsimp [v]
    nlinarith only [h]
  rcases Nat.even_or_odd v with hv | hv
  · have huOdd : Odd u := Nat.odd_iff.mpr (by
      have hm := Nat.even_iff.mp hv
      change (u+1)%2=0 at hm
      omega)
    have hc : (2*v).Coprime u := (huOdd.coprime_two_right.mul_right hcop).symm
    obtain ⟨w,hw⟩ := nat_eq_square_of_coprime_product hc (by simpa only [mul_comm] using huv)
    have hwQ : w^2 = (3 : ℕ)^a+1 := hw.symm.trans h2v
    have hw3 : 3 ≤ w := by
      by_contra! he
      have hW : w^2 ≤ 2^2 := Nat.pow_le_pow_left (by omega) 2
      omega
    have hwEven : Even w := (Nat.even_pow.mp (show Even (w^2) from hw ▸ (even_two.mul_right v))).1
    have hwOdd : Odd (w-1) := Nat.odd_iff.mpr (by
      have he := Nat.even_iff.mp hwEven
      omega)
    have hwC : (w-1).Coprime (w+1) := by
      rw [show w+1=(w-1)+2 by omega, Nat.coprime_self_add_right]
      exact hwOdd.coprime_two_right
    have hfact : (w-1)*(w+1)=(3 : ℕ)^a := by
      apply Int.ofNat_injective
      change (((w-1)*(w+1) : ℕ) : ℤ) = (((3 : ℕ)^a : ℕ) : ℤ)
      push_cast [Nat.cast_sub (by omega : 1 ≤ w)]
      have he : (w : ℤ)^2 = (3 : ℤ)^a+1 := by exact_mod_cast hwQ
      linear_combination he
    have h1 : 3 ∣ w-1 :=
      three_dvd_of_one_lt_dvd_pow (by omega) (hfact ▸ dvd_mul_right (w-1) (w+1))
    have h2 : 3 ∣ w+1 :=
      three_dvd_of_one_lt_dvd_pow (by omega) (hfact ▸ dvd_mul_left (w+1) (w-1))
    have hg := Nat.dvd_gcd h1 h2
    rw [hwC.gcd_eq_one] at hg
    exact (by decide : ¬ (3 : ℕ) ∣ 1) hg
  · have hc : v.Coprime (2*u) := hv.coprime_two_right.mul_right hcop.symm
    obtain ⟨w,hw⟩ := nat_eq_square_of_coprime_product (d := d) hc (by nlinarith only [huv])
    have he := congrArg (fun n : ℕ => (n : ZMod 3)) h2v
    push_cast at he
    rw [show (3 : ZMod 3)=0 by decide, zero_pow (by omega : a ≠ 0), zero_add,
      hw, Nat.cast_pow] at he
    exact (by decide : ∀ z : ZMod 3, 2*z^2 ≠ 1) (w : ZMod 3) he

/-- The full augmentation trace cannot occur at defining prime three,
and the other two traces recover the usual two degrees. -/
theorem three_degree_of_unsigned_trace {a d : ℕ} (ha : 2 ≤ a) :
    let q := (3 : ℂ)^a
    let N := (q^2-1)/2
    let D := (d : ℂ)^2-1
    (D=N-1 ∨ 2*D=N-1+q ∨ 2*D=N-1-q) →
      2 * (d : ℤ) = (3 : ℤ)^a + 1 ∨ 2 * (d : ℤ) = (3 : ℤ)^a - 1 := by
  dsimp only
  rintro (h|h|h)
  · exfalso
    apply no_three_full_point_degree ha
    exact_mod_cast (show ((3 : ℂ)^a)^2=2*(d : ℂ)^2+1 by linear_combination -2*h)
  · left
    apply (pow_left_inj₀ (by positivity) (by positivity) (by decide : 2 ≠ 0)).mp
    exact_mod_cast (show (2*(d : ℂ))^2=((3 : ℂ)^a+1)^2 by linear_combination 2*h)
  · right
    have hq : (9 : ℤ) ≤ (3 : ℤ)^a := by
      exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < (3 : ℕ)) ha : 3^2 ≤ (3 : ℕ)^a)
    apply (pow_left_inj₀ (by positivity) (by omega) (by decide : 2 ≠ 0)).mp
    exact_mod_cast (show (2*(d : ℂ))^2=((3 : ℂ)^a-1)^2 by linear_combination 2*h)

end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
