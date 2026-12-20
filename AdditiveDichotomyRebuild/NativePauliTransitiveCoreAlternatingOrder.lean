import AdditiveDichotomyRebuild.NativePauliTransitiveCoreSporadicOrder
import CFSG.LocalAnalysis.ComponentInitial.SymplecticFlagOrder
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.NumberTheory.Multiplicity

/-! Two primitive prime divisors force a large alternating degree, whereas
the exact 3-part of the ambient symplectic order forbids it. -/
namespace AdditiveDichotomyRebuild.NativePauliTransitiveCore

open Module CFSG.Assembly.LowTwoRank
open scoped BigOperators
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
local instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

private theorem mersenne_product (d : ℕ) :
    2^(2*d)-1 = (2^d-1)*(2^d+1) := by
  have hpos : 1 ≤ (2:ℕ)^d := Nat.one_le_pow _ _ (by decide)
  have hp : (2:ℕ)^(2*d) = 2^d * 2^d := by rw [Nat.mul_comm, pow_mul, pow_two]
  rw [hp]
  have hs : 1 ≤ (2:ℕ)^d * 2^d := (show 1 * 1 ≤ (2:ℕ)^d * 2^d from Nat.mul_le_mul hpos hpos)
  zify [hpos, hs]
  ring

private theorem exists_prime_dvd_plus_ne_three {d : ℕ} (hp : d.Prime) (hd : 3 < d) :
    ∃ q : ℕ, q.Prime ∧ q ≠ 3 ∧ q ∣ 2^d+1 := by
  have hodd := hp.odd_of_ne_two (by omega)
  have h3 : 3 ∣ 2^d+1 := by
    apply (ZMod.natCast_eq_zero_iff _ 3).mp
    rw [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one,
      show (2 : ZMod 3) = -1 by decide, hodd.neg_one_pow, neg_add_cancel]
  have hd3 : ¬ 3 ∣ d := fun h => ((Nat.dvd_prime hp).mp h).elim (by decide) (by omega)
  have hval : padicValNat 3 (2^d+1) = 1 := by
    have h := padicValNat.pow_add_pow (p := 3) (x := 2) (y := 1) (by decide)
      (by decide) (by decide) hodd
    rw [one_pow, padicValNat.eq_zero_of_not_dvd hd3, show 2+1=3 by decide,
      padicValNat_self, add_zero] at h
    exact h
  have he : 2^d+1 = 3*((2^d+1)/3) := (Nat.mul_div_cancel' h3).symm
  have hlarge : 1 < (2^d+1)/3 := by
    have h := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega : 3 ≤ d)
    norm_num at h
    omega
  obtain ⟨q,hq,hqdiv⟩ := Nat.exists_prime_and_dvd (by omega : (2^d+1)/3 ≠ 1)
  have hq3 : q ≠ 3 := by
    intro h
    subst q
    have h9 : 3^2 ∣ 2^d+1 := by
      rw [he, pow_two]
      exact Nat.mul_dvd_mul_left _ hqdiv
    have hh := (padicValNat_dvd_iff_le (by positivity : 2^d+1 ≠ 0)).mp h9
    omega
  refine ⟨q,hq,hq3,?_⟩
  rw [he]
  exact hqdiv.trans (dvd_mul_left _ _)

/-- A nontrivial prime divisor of the nonsplit binary factor has period dividing the prime minus one. -/
theorem prime_divisor_plus_period {d q : ℕ} (hp : d.Prime)
    (hq : q.Prime) (hq3 : q ≠ 3) (hqd : q ∣ 2^d+1) : 2*d ∣ q-1 := by
  let : Fact q.Prime := ⟨hq⟩
  let : NeZero q := ⟨hq.ne_zero⟩
  have hcast := (ZMod.natCast_eq_zero_iff (2^d+1) q).mpr hqd
  rw [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at hcast
  have hp₂ : (2 : ZMod q)^d = -1 := eq_neg_of_add_eq_zero_left hcast
  have h₂ : (2 : ZMod q) ≠ 0 := by
    intro h
    rw [h,zero_pow hp.ne_zero,zero_add] at hcast
    exact one_ne_zero hcast
  let a : (ZMod q)ˣ := Units.mk0 2 h₂
  have hpow : a^(2*d) = 1 := by
    apply Units.ext
    change (2:ZMod q)^(2*d) = 1
    rw [Nat.mul_comm, pow_mul, hp₂]
    norm_num
  have hsq : a^2 ≠ 1 := by
    intro h
    have he : (2:ZMod q)^2 = 1 := congrArg Units.val h
    have h3 : (3:ZMod q) = 0 := by linear_combination he
    have h := (Nat.dvd_prime Nat.prime_three).mp
      ((ZMod.natCast_eq_zero_iff 3 q).mp h3)
    exact h.elim hq.ne_one hq3
  have hpd : (a^2)^d = 1 := by rw [← pow_mul,hpow]
  have horder : orderOf (a^2) = d :=
    ((Nat.dvd_prime hp).mp (orderOf_dvd_of_pow_eq_one hpd)).resolve_left
      (fun h => hsq (orderOf_eq_one_iff.mp h))
  have hdiv : d ∣ orderOf a := horder ▸ orderOf_pow_dvd (x := a) 2
  obtain ⟨t,ht⟩ := hdiv
  have ht₂ := orderOf_dvd_of_pow_eq_one hpow
  rw [ht,Nat.mul_comm 2, Nat.mul_dvd_mul_iff_left hp.pos] at ht₂
  have htne : t ≠ 1 := by
    intro h
    have hn : orderOf a = d := by simpa [h] using ht
    have ha : a^d = 1 := hn ▸ pow_orderOf_eq_one a
    have hv : (2:ZMod q)^d = 1 := congrArg Units.val ha
    rw [hp₂] at hv
    exact h₂ (by linear_combination -hv)
  have htval := ((Nat.dvd_prime Nat.prime_two).mp ht₂).resolve_left htne
  have hcard := orderOf_dvd_natCard a
  rw [ht,htval,Nat.card_units,Nat.card_zmod,mul_comm d] at hcard
  exact hcard

/-- The punctured binary cardinal has a prime divisor at least `4*d+1`. -/
theorem exists_large_prime_divisor_punctured_binary {d : ℕ} (hp : d.Prime) (hd : 3 < d) :
    ∃ q : ℕ, q.Prime ∧ 4*d+1 ≤ q ∧ q ∣ 2^(2*d)-1 := by
  have hlarge : 1 < (2:ℕ)^d-1 := by
    have h := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega : 2 ≤ d)
    norm_num at h
    omega
  obtain ⟨p,hp',hpm⟩ := Nat.exists_prime_and_dvd (by omega : (2:ℕ)^d-1 ≠ 1)
  obtain ⟨q,hq,hq3,hqp⟩ := exists_prime_dvd_plus_ne_three hp hd
  have hm := prime_divisor_mersenne_mul_dvd_sub_one hp (by omega) hp' hpm
  have hq' := prime_divisor_plus_period hp hq hq3 hqp
  have hne : p ≠ q := by
    intro he
    subst p
    have hd2 : q ∣ 2 := by
      have hh := Nat.dvd_sub hqp hpm
      rwa [show (2^d+1)-(2^d-1)=2 by have := Nat.one_le_pow d 2 (by decide); omega] at hh
    have hq2 := ((Nat.dvd_prime Nat.prime_two).mp hd2).resolve_left hq.ne_one
    have hh := Nat.le_of_dvd (by omega : 0 < q-1) hq'
    omega
  have hlo (a : ℕ) (hprime : a.Prime) (ha : 2*d ∣ a-1) (ha' : a < 4*d+1) :
      a = 2*d+1 := by
    obtain ⟨t,ht⟩ := ha
    have htpos : t ≠ 0 := by intro h; simp [h] at ht; have := hprime.two_le; omega
    have htlt : t < 2 := by
      by_contra h
      have hh := Nat.mul_le_mul_left (2*d) (by omega : 2 ≤ t)
      omega
    have hT : t = 1 := by omega
    simp [hT] at ht
    omega
  by_cases hpq : 4*d+1 ≤ p
  · exact ⟨p,hp',hpq,hpm.trans ((mersenne_product d).symm ▸ dvd_mul_right _ _)⟩
  · have hqq : 4*d+1 ≤ q := by
      by_contra h
      exact hne ((hlo p hp' hm (by omega)).trans (hlo q hq hq' (by omega)).symm)
    exact ⟨q,hq,hqq,hqp.trans ((mersenne_product d).symm ▸ dvd_mul_left _ _)⟩

private theorem factorial_three_lower (n : ℕ) : n/3 + n/9 ≤ n.factorial.factorization 3 := by
  have hmon (a b : ℕ) (hab : a ≤ b) : a.factorial.factorization 3 ≤ b.factorial.factorization 3 :=
    ((Nat.factorization_le_iff_dvd a.factorial_ne_zero b.factorial_ne_zero).mpr
      (Nat.factorial_dvd_factorial hab)) 3
  have h₁ := hmon (3*(n/3)) n (by omega)
  have h₂ := hmon (3*(n/9)) (n/3) (by omega)
  rw [Nat.factorization_factorial_mul Nat.prime_three] at h₁ h₂
  omega

/-- The exact three-adic valuation of the binary symplectic order. -/
theorem symplectic_order_three_factorization (d : ℕ) :
    (Nat.card (StatedSp d (ZMod 2))).factorization 3 = d + d.factorial.factorization 3 := by
  rw [CFSG.LocalAnalysis.ComponentInitial.SymplecticFlag.card_statedSp, Nat.card_zmod]
  have hne (j : ℕ) (hj : j ∈ Finset.Icc 1 d) : (2:ℕ)^(2*j)-1 ≠ 0 := by
    have hp : 0 < j := by have := (Finset.mem_Icc.mp hj).1; omega
    have he := Nat.one_lt_two_pow (by omega : 2*j ≠ 0)
    omega
  have hprod : (∏ j ∈ Finset.Icc 1 d, ((2:ℕ)^(2*j)-1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr hne
  rw [Nat.factorization_mul (by positivity) hprod, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd
      (fun h => (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h)),
    zero_add, Nat.factorization_prod_apply hne]
  have hval (j : ℕ) (hj : j ∈ Finset.Icc 1 d) :
      ((2:ℕ)^(2*j)-1).factorization 3 = 1 + j.factorization 3 := by
    have hj0 : j ≠ 0 := by have := (Finset.mem_Icc.mp hj).1; omega
    rw [Nat.factorization_def _ Nat.prime_three, Nat.factorization_def _ Nat.prime_three]
    rw [pow_mul, show (2:ℕ)^2=4 by decide]
    have h := padicValNat.pow_sub_pow (p := 3) (x := 4) (y := 1) (by decide)
      (by decide) (by decide) (by decide) hj0
    simpa only [one_pow, show 4-1=3 by decide, padicValNat_self] using h
  rw [Finset.sum_congr rfl hval, Finset.sum_add_distrib, Finset.sum_const,
    Nat.card_Icc, nsmul_eq_mul, mul_one]
  have hIcc : Finset.Icc 1 d = Finset.Ico 1 (d+1) := by ext j; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [hIcc, ← Nat.factorization_prod_apply
    (fun j hj => by have := (Finset.mem_Ico.mp hj).1; omega), Finset.prod_Ico_id_eq_factorial]
  simp

private theorem alternating_degree_three_part_estimate {n d : ℕ}
    (h : (n.factorial / 2) ∣ Nat.card (StatedSp d (ZMod 2))) (hn : 2 ≤ n) :
    n/3 + n/9 ≤ d + d/2 := by
  have h2 : 2 ∣ n.factorial := (Nat.prime_two.dvd_factorial).mpr hn
  have he : n.factorial = 2*(n.factorial/2) := (Nat.mul_div_cancel' h2).symm
  have hne : n.factorial/2 ≠ 0 := by have := Nat.factorial_ne_zero n; omega
  have hc : Nat.card (StatedSp d (ZMod 2)) ≠ 0 := Nat.card_pos.ne'
  have hbound := ((Nat.factorization_le_iff_dvd hne hc).mpr h) 3
  rw [symplectic_order_three_factorization] at hbound
  have hfact : n.factorial.factorization 3 = (n.factorial/2).factorization 3 := by
    conv_lhs => rw [he]
    rw [Nat.factorization_mul (by decide) hne,Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬3 ∣ 2),zero_add]
  rw [← hfact] at hbound
  have hlo := factorial_three_lower n
  have hhi := Nat.factorization_factorial_le_div_pred Nat.prime_three d
  change d.factorial.factorization 3 ≤ d/2 at hhi
  omega

/-- The alternating socle's degree bound from its order inside the actual
binary symplectic ambient group. -/
theorem alternating_degree_le_four_half {n d : ℕ} (hd : 4 < d)
    (h : (n.factorial / 2) ∣ Nat.card (StatedSp d (ZMod 2))) (hn : 2 ≤ n) :
    n ≤ 4*d := by
  have := alternating_degree_three_part_estimate h hn
  omega

/-- At dyadic ranks the degree lies below the next possible primitive
prime of the singular orbit. -/
theorem alternating_degree_lt_dyadic_threshold {n d : ℕ} (hd : 16 ≤ d)
    (h : (n.factorial / 2) ∣ Nat.card (StatedSp d (ZMod 2))) (hn : 2 ≤ n) :
    n < 4*d-3 := by
  have := alternating_degree_three_part_estimate h hn
  omega

end
end AdditiveDichotomyRebuild.NativePauliTransitiveCore
