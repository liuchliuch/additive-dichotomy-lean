import Mathlib.Tactic

/-! The form degree is forced by the two exact root-involution traces
and divisibility of the negative eigenspace degree. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

private theorem binary_psu_form_degree_core {a d m k s e x : ℤ}
    (ha : 64 ≤ a) (hd : 3 ≤ d) (hm : 0 < m) (hmd : m ≤ d) (hmk : m = a*k)
    (hs : s = 1 ∨ s = -1) (he : e = 1 ∨ e = -1) (hx : x = e*a)
    (hcases :
      (3*d*(d+s) = 16*x^2+4*x-2 ∧ m*(d-m) = x^2) ∨
      (9*d*(d+s) = 16*x^2+28*x+10 ∧ 3*m*(d-m) = x^2+2*x) ∨
      (9*d*(d+s) = 32*x^2-16*x+2 ∧ 3*m*(d-m) = 2*x^2-2*x)) :
    s = e ∧ 3*d = 4*a+2*e := by
  have ha0 : 0 ≤ a := by omega
  have ha' : a ≠ 0 := by omega
  have haSq : 64*a ≤ a^2 := by
    nlinarith only [mul_nonneg ha0 (show 0 ≤ a-64 by omega)]
  have hsLo : -1 ≤ s := by rcases hs with h | h <;> omega
  have hsHi : s ≤ 1 := by rcases hs with h | h <;> omega
  have heLo : -1 ≤ e := by rcases he with h | h <;> omega
  have hxLo : -a ≤ x := by rcases he with h | h <;> rw [hx, h] <;> nlinarith
  have hxHi : x ≤ a := by rcases he with h | h <;> rw [hx, h] <;> nlinarith
  have hxSq : x^2 = a^2 := by rcases he with h | h <;> rw [hx, h] <;> ring
  have hkPos : 0 < k := by
    by_contra! hk
    rw [hmk] at hm
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos ha0 hk)) hm
  have hsmall : 9*d*(d+s) ≤ 32*a^2+28*a+10 → d < 2*a := by
    intro hbound
    by_contra! hle
    have hprod := mul_le_mul hle (show 2*a-1 ≤ d+s by omega)
      (show 0 ≤ 2*a-1 by omega) (show 0 ≤ d by omega)
    nlinarith only [hbound, hprod, haSq, ha]
  have hmOne (hlt : d < 2*a) : m = a := by
    have hklt : k < 2 := by
      by_contra! hk
      have hb : 2*a ≤ m := by
        rw [hmk, mul_comm 2 a]
        exact mul_le_mul_of_nonneg_left hk ha0
      omega
    have hk : k = 1 := by omega
    simpa [hk] using hmk
  rcases hcases with ⟨hf, hp⟩ | ⟨hf, hp⟩ | ⟨hf, hp⟩
  · exfalso
    have hlow : 2*a < d := by
      by_contra! hle
      have hprod := mul_le_mul hle (show d+s ≤ 2*a+1 by omega)
        (show 0 ≤ d+s by omega) (show 0 ≤ 2*a by omega)
      nlinarith only [hf, hxSq, hxLo, hprod, haSq, ha]
    have hhigh : 2*d < 5*a := by
      by_contra! hle
      have hprod := mul_le_mul hle (show 5*a-2 ≤ 2*(d+s) by omega)
        (show 0 ≤ 5*a-2 by omega) (show 0 ≤ 2*d by omega)
      nlinarith only [hf, hxSq, hxHi, hprod, haSq, ha]
    have hklt : k < 3 := by
      by_contra! hk
      have hb : 3*a ≤ m := by
        rw [hmk, mul_comm 3 a]
        exact mul_le_mul_of_nonneg_left hk ha0
      omega
    rcases (show k = 1 ∨ k = 2 by omega) with hk | hk
    · rw [hmk, hk, mul_one, hxSq] at hp
      have hzero : a*(d-2*a) = 0 := by nlinarith only [hp]
      have hz := (mul_eq_zero.mp hzero).resolve_left ha'
      omega
    · rw [hmk, hk, hxSq] at hp
      have hzero : a*(2*d-5*a) = 0 := by nlinarith only [hp]
      have hz := (mul_eq_zero.mp hzero).resolve_left ha'
      omega
  · have hlt : d < 2*a := hsmall (by nlinarith only [hf, hxSq, hxHi, sq_nonneg a])
    rw [hmOne hlt, hxSq, hx] at hp
    have hzero : a*(3*d-4*a-2*e) = 0 := by nlinarith only [hp]
    have hz := (mul_eq_zero.mp hzero).resolve_left ha'
    have hd3 : 3*d = 4*a+2*e := by omega
    have hprod : 9*d*(d+s) = (4*a+2*e)*(4*a+2*e+3*s) := by
      calc
        _ = (3*d)*(3*d+3*s) := by ring
        _ = _ := by rw [hd3]
    rw [hprod, hxSq, hx] at hf
    have hse : s = e := by
      rcases he with he | he <;> rcases hs with hs | hs <;>
        rw [he, hs] at hf ⊢ <;> nlinarith only [hf, ha]
    exact ⟨hse, hd3⟩
  · exfalso
    have hlt : d < 2*a := hsmall (by nlinarith only [hf, hxSq, hxLo, ha])
    rw [hmOne hlt, hxSq, hx] at hp
    have hzero : a*(3*d-5*a+2*e) = 0 := by nlinarith only [hp]
    have hz := (mul_eq_zero.mp hzero).resolve_left ha'
    have hd3 : 3*d ≤ 5*a+2 := by omega
    have hprod := mul_le_mul hd3 (show 3*(d+s) ≤ 5*a+5 by omega)
      (show 0 ≤ 3*(d+s) by omega) (show 0 ≤ 5*a+2 by omega)
    nlinarith only [hf, hxSq, hxHi, hprod, haSq, ha]

/-- A nonzero negative eigenspace rank divisible by `2^(n-2)` selects
the second moment-three trace alternative and forces the Weil degree
and form sign. -/
theorem binary_psu_form_degree_arithmetic {n d m : ℕ}
    (hn : 8 ≤ n) (hd : 3 ≤ d) (hm : 0 < m) (hmd : m ≤ d)
    (hdiv : (2:ℕ)^(n-2) ∣ m) {s : ℤ} (hs : s = 1 ∨ s = -1)
    (hcases :
      let x := (-2:ℤ)^(n-2)
      ((3*(d:ℤ)*((d:ℤ)+s) = 16*x^2+4*x-2) ∧
        (m:ℤ)*((d:ℤ)-(m:ℤ)) = x^2) ∨
      ((9*(d:ℤ)*((d:ℤ)+s) = 16*x^2+28*x+10) ∧
        3*(m:ℤ)*((d:ℤ)-(m:ℤ)) = x^2+2*x) ∨
      ((9*(d:ℤ)*((d:ℤ)+s) = 32*x^2-16*x+2) ∧
        3*(m:ℤ)*((d:ℤ)-(m:ℤ)) = 2*x^2-2*x)) :
    s = (-1:ℤ)^n ∧ 3*(d:ℤ) = (2:ℤ)^n+2*(-1:ℤ)^n := by
  let a : ℤ := 2^(n-2)
  let e : ℤ := (-1)^(n-2)
  let x : ℤ := (-2)^(n-2)
  have hpow (z : ℤ) : z^n = z^(n-2)*z^2 := by
    rw [← pow_add, Nat.sub_add_cancel (by omega : 2 ≤ n)]
  have ha : 64 ≤ a := by
    calc
      (64:ℤ) = 2^6 := by norm_num
      _ ≤ a := pow_le_pow_right₀ (by norm_num : (1:ℤ) ≤ 2) (by omega : 6 ≤ n-2)
  have heSq : e^2 = 1 := by
    dsimp only [e]
    rw [← pow_mul, mul_comm (n-2) 2, pow_mul]
    norm_num
  have he : e = 1 ∨ e = -1 :=
    mul_self_eq_one_iff.mp (by simpa only [pow_two] using heSq)
  have hx : x = e*a := by
    dsimp only [x, e, a]
    rw [show (-2:ℤ) = (-1)*2 by norm_num, mul_pow]
  have heN : (-1:ℤ)^n = e := by rw [hpow]; norm_num [e]
  have haN : (2:ℤ)^n = 4*a := by rw [hpow]; norm_num [a] <;> ring
  obtain ⟨k, hk⟩ := hdiv
  have hmk : (m:ℤ) = a*(k:ℤ) := by
    dsimp only [a]
    exact_mod_cast hk
  rw [heN, haN]
  exact binary_psu_form_degree_core ha (by exact_mod_cast hd) (by exact_mod_cast hm)
    (by exact_mod_cast hmd) hmk hs he hx hcases

end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
