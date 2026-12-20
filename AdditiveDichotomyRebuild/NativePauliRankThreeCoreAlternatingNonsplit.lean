import AdditiveDichotomyRebuild.NativePauliRankThreeCoreAlternatingSplit

/-! At prime widths above five, the nonsplit orbit also has a prime
divisor too large for alternating models. -/
namespace AdditiveDichotomyRebuild.NativePauliRankThreeCore

open NativePauliTransitiveCore

noncomputable section
set_option backward.isDefEq.respectTransparency false
local instance factPrimeThreeAlternatingNonsplit : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- At prime exponents above five, the nonsplit orbit factor has a prime
divisor exceeding four times the exponent. -/
theorem exists_large_prime_divisor_prime_binary_plus {d : ℕ} (hp : d.Prime) (hd : 5 < d) :
    ∃ q : ℕ, q.Prime ∧ 4*d < q ∧ q ∣ 2^d+1 := by
  have hodd := hp.odd_of_ne_two (by omega)
  have h3 : 3 ∣ 2^d+1 := by
    apply (ZMod.natCast_eq_zero_iff _ 3).mp
    rw [Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,
      show (2 : ZMod 3) = -1 by decide,hodd.neg_one_pow,neg_add_cancel]
  have hd3 : ¬ 3 ∣ d := fun h => ((Nat.dvd_prime hp).mp h).elim (by decide) (by omega)
  have hval : padicValNat 3 (2^d+1) = 1 := by
    have h := padicValNat.pow_add_pow (p := 3) (x := 2) (y := 1) (by decide)
      (by decide) (by decide) hodd
    rw [one_pow,padicValNat.eq_zero_of_not_dvd hd3,show 2+1=3 by decide,
      padicValNat_self,add_zero] at h
    exact h
  let m := (2^d+1)/3
  have hm : 2^d+1 = 3*m := (Nat.mul_div_cancel' h3).symm
  have hm3 : ¬ 3 ∣ m := by
    intro h
    have h9 : 3^2 ∣ 2^d+1 := by
      rw [hm,pow_two]
      exact Nat.mul_dvd_mul_left _ h
    have hh := (padicValNat_dvd_iff_le (by positivity : 2^d+1 ≠ 0)).mp h9
    omega
  have hm1 : 1 < m := by
    have h := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega : 3 ≤ d)
    norm_num at h
    omega
  by_contra! h
  let b := 2*d+1
  have honly {q : ℕ} (hq : q.Prime) (hqd : q ∣ m) : q = b := by
    have hq3 : q ≠ 3 := fun h => hm3 (h ▸ hqd)
    have hqall : q ∣ 2^d+1 := hm.symm ▸ hqd.trans (dvd_mul_left m 3)
    obtain ⟨z,hz⟩ := prime_divisor_plus_period hp hq hq3 hqall
    have hq2 := hq.two_le
    have hz0 : z ≠ 0 := by intro hz0; simp [hz0] at hz; omega
    have hz2 : z < 2 := by
      by_contra! hzge
      have hle := Nat.mul_le_mul_left (2*d) hzge
      have hgt : 4*d < q := by omega
      exact h q hq hgt hqall
    have hz1 : z = 1 := by omega
    simp only [hz1,mul_one] at hz
    dsimp [b]
    omega
  obtain ⟨a,ha⟩ : ∃ a, m = b^a := ⟨_,Nat.eq_prime_pow_of_unique_prime_dvd (by omega) honly⟩
  have he : 2^d+1 = 3*b^a := hm.trans (congrArg (3*·) ha)
  have ha0 : a ≠ 0 := by intro hz; simp [hz] at ha; omega
  have hcast8 := congrArg (fun n : ℕ => (n : ZMod 8)) he
  push_cast at hcast8
  have hpow8 : (2 : ZMod 8)^d = 0 := by
    rw [show d = 3+(d-3) by omega,pow_add,show (2:ZMod 8)^3=0 by decide,zero_mul]
  have hsq8 : ((b : ℕ) : ZMod 8)^2 = 1 := by
    dsimp only [b]
    push_cast
    exact (show ∀ x : ZMod 8, (2*x+1)^2=1 by decide) _
  have haOdd : Odd a := by
    apply Nat.not_even_iff_odd.mp
    rintro ⟨c,hc⟩
    rw [hpow8,zero_add,hc,← two_mul,pow_mul,hsq8,one_pow] at hcast8
    exact (by decide : ¬ (1 : ZMod 8) = 3 * 1) hcast8
  have hbpow8 : ((b : ℕ) : ZMod 8)^a = (b : ZMod 8) := by
    obtain ⟨j,hj⟩ := haOdd
    rw [hj,pow_add,pow_mul,hsq8,one_pow,one_mul,pow_one]
  rw [hpow8,zero_add,hbpow8] at hcast8
  have hb8 : (b : ZMod 8) = (3 : ℕ) :=
    (show ∀ x : ZMod 8, 1 = 3*x → x = 3 by decide) _ hcast8
  have hbmod := (ZMod.natCast_eq_natCast_iff' b 3 8).mp hb8
  have hdmod : d = 4*(d/4)+1 := by
    dsimp only [b] at hbmod
    omega
  have hpow5 : (2 : ZMod 5)^d = 2 := by
    conv_lhs => rw [hdmod]
    rw [pow_add,pow_mul,show (2:ZMod 5)^4=1 by decide,one_pow,one_mul,pow_one]
  have hcast5 := congrArg (fun n : ℕ => (n : ZMod 5)) he
  push_cast at hcast5
  rw [hpow5] at hcast5
  have hb5pow : ((b : ℕ) : ZMod 5)^a = 1 :=
    (show ∀ x : ZMod 5, 2+1 = 3*x → x = 1 by decide) _ hcast5
  have hb5sq : ((b : ℕ) : ZMod 5)^2 = 1 := by
    have hh := congrArg (fun x : ZMod 5 => x^2) hb5pow
    rw [← pow_mul,mul_comm a 2,pow_mul,one_pow] at hh
    rcases (show ∀ x : ZMod 5, x^2=0 ∨ x^2=1 ∨ x^2= -1 by decide) (b : ZMod 5)
       with hz | ho | hn
    · rw [hz,zero_pow ha0] at hh
      exact ((by decide : (0 : ZMod 5) ≠ 1) hh).elim
    · exact ho
    · rw [hn,haOdd.neg_one_pow] at hh
      exact ((by decide : (-1 : ZMod 5) ≠ 1) hh).elim
  have hb5 : (b : ZMod 5) = (1 : ℕ) := by
    obtain ⟨j,hj⟩ := haOdd
    rwa [hj,pow_add,pow_mul,hb5sq,one_pow,one_mul,pow_one] at hb5pow
  have hbmod5 := (ZMod.natCast_eq_natCast_iff' b 1 5).mp hb5
  have h5 : 5 ∣ d := by
    dsimp only [b] at hbmod5
    omega
  exact ((Nat.dvd_prime hp).mp h5).elim (by decide) (by omega)

end
end AdditiveDichotomyRebuild.NativePauliRankThreeCore
