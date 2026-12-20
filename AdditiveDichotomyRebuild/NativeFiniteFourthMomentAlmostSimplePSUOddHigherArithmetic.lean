import Mathlib

/-! Comparing the radical degree with the number of isotropic lines. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple.PSUOddHigher

private theorem odd_unitary_line_count_bound {q m N : ℕ}
    (hq : 3 ≤ q) (hm : 2 ≤ m)
    (hN : (N : ℤ) * ((q : ℤ)^2-1) =
      ((q : ℤ)^(m+2)-(-1)^(m+2))*((q : ℤ)^(m+1)-(-1)^(m+1))) :
    (N+1 : ℤ) < ((q : ℤ)+1) * ((q : ℤ)^m)^2 := by
  let Q : ℤ := q
  let a : ℤ := Q^m
  have hQ : 3 ≤ Q := by
    change (3 : ℤ) ≤ (q : ℤ)
    exact_mod_cast hq
  have haq : Q^2 ≤ a := by
    have h : q^2 ≤ q^m := Nat.pow_le_pow_right (by omega) hm
    change (q : ℤ)^2 ≤ (q : ℤ)^m
    exact_mod_cast h
  have ha : 9 ≤ a := by nlinarith
  have haQ : Q ≤ a := by nlinarith [mul_nonneg (by omega : 0 ≤ Q) (by omega : 0 ≤ Q-1)]
  have hfact : 0 < Q^2-1 := by nlinarith
  have he (n : ℕ) : ((-1 : ℤ)^n = 1) ∨ ((-1 : ℤ)^n = -1) := by
    induction n with
    | zero => simp
    | succ n ih => rcases ih with h | h <;> simp [pow_succ, h]
  change (N : ℤ) * (Q^2-1) =
    (Q^(m+2)-(-1)^(m+2))*(Q^(m+1)-(-1)^(m+1)) at hN
  rw [pow_add Q m 2, pow_succ Q m, pow_succ (-1 : ℤ) (m+1)] at hN
  have hcount : (N : ℤ) * (Q^2-1) ≤ Q^3*a^2+(Q^2-Q)*a-1 := by
    rcases he (m+1) with h | h
    · rw [h] at hN
      change (N : ℤ) * (Q^2-1) = (a*Q^2-1*(-1))*(a*Q-1) at hN
      nlinarith [mul_nonneg (by nlinarith : 0 ≤ Q^2-Q) (by omega : 0 ≤ a)]
    · rw [h] at hN
      change (N : ℤ) * (Q^2-1) = (a*Q^2-(-1)*(-1))*(a*Q-(-1)) at hN
      nlinarith
  have hc : Q^2-Q ≤ Q*a := by
    nlinarith [mul_le_mul_of_nonneg_left haQ (by omega : 0 ≤ Q)]
  have hQa : Q^2 ≤ a^2 := by
    nlinarith [mul_nonneg (show 0 ≤ a-Q by omega) (show 0 ≤ a+Q by omega)]
  have hgap : Q+1 ≤ Q^2-Q-2 := by
    nlinarith [mul_nonneg (show 0 ≤ Q-3 by omega) (show 0 ≤ Q+1 by omega)]
  have hstrong : Q^3*a^2+(Q^2-Q)*a-1 + (Q^2-1) <
      ((Q+1)*a^2)*(Q^2-1) := by
    nlinarith [mul_le_mul_of_nonneg_right hc (show 0 ≤ a by omega),
      mul_le_mul_of_nonneg_right hgap (sq_nonneg a)]
  apply (mul_lt_mul_iff_left₀ hfact).mp
  change ((N : ℤ)+1) * (Q^2-1) < ((Q+1)*a^2)*(Q^2-1)
  linarith

/-- The ordinary fourth-moment dimension exceeds the isotropic line count. -/
theorem odd_unitary_moment_two_dimension_contradiction {q m N d : ℕ}
    (hq : 3 ≤ q) (hm : 2 ≤ m) (hd : (q-1)*q^m ≤ d)
    (hN : (N : ℤ) * ((q : ℤ)^2-1) =
      ((q : ℤ)^(m+2)-(-1)^(m+2))*((q : ℤ)^(m+1)-(-1)^(m+1)))
    (hD : d^2 ≤ N+1) : False := by
  have hlines := odd_unitary_line_count_bound hq hm hN
  have hQ : (3 : ℤ) ≤ q := by exact_mod_cast hq
  have hg : (q : ℤ)+1 ≤ ((q : ℤ)-1)^2 := by
    nlinarith [mul_nonneg (show 0 ≤ (q : ℤ)-3 by omega) (show 0 ≤ (q : ℤ) by omega)]
  have hdeg : ((q : ℤ)-1)*(q : ℤ)^m ≤ d := by
    have hcast : (((q-1)*q^m : ℕ) : ℤ) ≤ (d : ℤ) := Nat.cast_le.mpr hd
    simpa only [Nat.cast_mul, Nat.cast_pow,
      Nat.cast_sub (show 1 ≤ q by omega), Nat.cast_one] using hcast
  have hprod : 0 ≤ ((q : ℤ)-1)*(q : ℤ)^m :=
    mul_nonneg (by omega) (by positivity)
  have hsq : (((q : ℤ)-1)*(q : ℤ)^m)^2 ≤ (d : ℤ)^2 :=
    pow_le_pow_left₀ hprod hdeg _
  have hupper : (d : ℤ)^2 ≤ (N : ℤ)+1 := by exact_mod_cast hD
  nlinarith [mul_le_mul_of_nonneg_right hg (sq_nonneg ((q : ℤ)^m))]

/-- At field order at least five even the smaller form-adjoint dimension exceeds the line count. -/
theorem odd_unitary_moment_three_dimension_contradiction {q m N d : ℕ}
    (hq : 5 ≤ q) (hm : 2 ≤ m) (hd : (q-1)*q^m ≤ d)
    (hN : (N : ℤ) * ((q : ℤ)^2-1) =
      ((q : ℤ)^(m+2)-(-1)^(m+2))*((q : ℤ)^(m+1)-(-1)^(m+1)))
    (hD : (d : ℤ)*((d : ℤ)-1) ≤ 2*((N : ℤ)+1)) : False := by
  have hlines := odd_unitary_line_count_bound (by omega : 3 ≤ q) hm hN
  have hQ : (5 : ℤ) ≤ q := by exact_mod_cast hq
  have ha : 1 ≤ (q : ℤ)^m := by exact_mod_cast (Nat.one_le_pow m q (by omega))
  have hdeg : ((q : ℤ)-1)*(q : ℤ)^m ≤ d := by
    have hcast : (((q-1)*q^m : ℕ) : ℤ) ≤ (d : ℤ) := Nat.cast_le.mpr hd
    simpa only [Nat.cast_mul, Nat.cast_pow,
      Nat.cast_sub (show 1 ≤ q by omega), Nat.cast_one] using hcast
  have hdeg' : ((q : ℤ)-2)*(q : ℤ)^m ≤ (d : ℤ)-1 := by linarith
  have hbase : 0 ≤ ((q : ℤ)-2)*(q : ℤ)^m :=
    mul_nonneg (by omega) (by positivity)
  have hd' : 0 ≤ (d : ℤ)-1 :=
    le_trans hbase hdeg'
  have hprod := mul_le_mul hdeg hdeg'
    hbase
    (show 0 ≤ (d : ℤ) by positivity)
  have hg : 2*((q : ℤ)+1) ≤ ((q : ℤ)-1)*((q : ℤ)-2) := by
    nlinarith [mul_nonneg (show 0 ≤ (q : ℤ)-5 by omega) (show 0 ≤ (q : ℤ) by omega)]
  nlinarith [mul_le_mul_of_nonneg_right hg (sq_nonneg ((q : ℤ)^m))]

/-- At field order three, the two nontrivial adjacency constituents leave
only one candidate degree for the form-fixed moment-three constituent. -/
theorem field_three_degree_of_line_spectrum {a d N D e s : ℤ}
    (ha : 9 ≤ a) (hd : 2*a ≤ d) (he : e=1 ∨ e = -1) (hs : s=1 ∨ s = -1)
    (hN : 8*N = 27*a^2+6*e*a-1) (hD : 2*(D+1)=d*(d+s))
    (hsp : 4*D=N-1+9*e*a ∨ 4*D=3*(N-1)-9*e*a) :
    4*d = 9*a-3*e-2*s := by
  have hdegree : 2*a*(2*a-1) ≤ d*(d+s) := by
    have h₁ : 2*a-1 ≤ d+s := by rcases hs with rfl | rfl <;> linarith
    exact mul_le_mul hd h₁ (by linarith) (by linarith)
  rcases hsp with h | h
  · exfalso
    have hdiff : 0 ≤ (a-9)*(37*a+219) :=
      mul_nonneg (by linarith) (by linarith)
    rcases he with rfl | rfl <;> nlinarith
  · have he2 : e^2=1 := by rcases he with rfl | rfl <;> norm_num
    have hs2 : s^2=1 := by rcases hs with rfl | rfl <;> norm_num
    have hsq : (4*d+2*s)^2 = (9*a-3*e)^2 := by nlinarith
    have hl : 0 < 4*d+2*s := by rcases hs with rfl | rfl <;> linarith
    have hr : 0 < 9*a-3*e := by rcases he with rfl | rfl <;> linarith
    have hsame : 4*d+2*s = 9*a-3*e := by
      rcases (mul_eq_zero.mp (show
          ((4*d+2*s)-(9*a-3*e))*((4*d+2*s)+(9*a-3*e))=0 by
            linear_combination hsq)) with hzero | hzero
      · linarith
      · linarith
    linarith

/-- The remaining odd-degree value at field order three cannot be a
degree in the odd unary sector. -/
theorem field_three_weil_shaped_degree_not_odd_unary {n k d : ℕ}
    (hn : 5 ≤ n) (hne : Odd n)
    (hd : 4*d = 3^n+1) (hsector : 3*d = 2^k+1) : False := by
  obtain ⟨r,hr⟩ : ∃ r : ℕ, n+1=2*r := by
    obtain ⟨u,hu⟩ := hne
    exact ⟨u+1,by omega⟩
  have hr3 : 3 ≤ r := by omega
  let x := 3^r
  have hx : 27 ≤ x := (by norm_num : (27 : ℕ) ≤ 3^3).trans
    (Nat.pow_le_pow_right (by decide) hr3)
  have hpower : x^2 = 3^n*3 := by
    dsimp [x]
    rw [← pow_mul,mul_comm r 2,← hr,pow_succ]
  have he : (x-1)*(x+1) = 2^(k+2) := by
    rw [pow_add]
    have hprod : (x-1)*(x+1)+1 = x^2 := by
      zify [show 1 ≤ x by omega]
      ring
    linarith
  have hfa : x-1 ∣ 2^(k+2) := he ▸ dvd_mul_right _ _
  have hfb : x+1 ∣ 2^(k+2) := he ▸ dvd_mul_left _ _
  obtain ⟨u,_,hu⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hfa
  obtain ⟨v,_,hv⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hfb
  have hu2 : 2 ≤ u := by
    by_contra! hu'
    interval_cases u <;> norm_num at hu <;> omega
  have hv2 : 2 ≤ v := by
    by_contra! hv'
    interval_cases v <;> norm_num at hv <;> omega
  have h₁ : 4 ∣ x-1 := by rw [hu]; exact pow_dvd_pow 2 hu2
  have h₂ : 4 ∣ x+1 := by rw [hv]; exact pow_dvd_pow 2 hv2
  have hh : 4 ∣ 2 := by
    have he := Nat.dvd_sub h₂ h₁
    rwa [show x+1-(x-1)=2 by omega] at he
  norm_num at hh

end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple.PSUOddHigher
