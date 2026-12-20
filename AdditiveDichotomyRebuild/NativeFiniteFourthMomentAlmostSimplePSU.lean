import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimpleProjective
import AdditiveDichotomyRebuild.NativeSocleCFSGOuter
import CFSG.Adapters.StatedClassicalUnitaryOrders
import CFSG.Timmesfeld.Orders.Distinct

/-! The actual PSU_n(2) socle in a moment-two representation of degree
2^j, j ≥ 4, must have n ≥ 2j.  The relevant cyclotomic factors are taken
from the CFSG library's proved prime profile of the standard group order. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open NativeResidualAlmostSimple NativeResidualAlmostSimpleOuter NativeSocleCFSGOuter
open CFSG.Blueprint CFSG.Open CFSG.Timmesfeld CFSG.Timmesfeld.Orders
noncomputable section
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

private theorem primitive_not_dvd_six {p k : ℕ} (hp : IsPrimitivePrimeDivisor p k)
    (hk : 4 ≤ k) : ¬ p ∣ 6 := by
  intro hd
  have he : p ∣ 2 ∨ p ∣ 3 := hp.prime.dvd_mul.mp (show p ∣ 2 * 3 from hd)
  rcases he with h | h
  · exact hp.ne_two (by omega) ((Nat.prime_dvd_prime_iff_eq hp.prime Nat.prime_two).mp h)
  · exact hp.2.2 2 (by decide) (by omega) (show p ∣ 2 ^ 2 - 1 from h)

theorem psu_two_card_eq_standard_order {K : Type} [Group K] {n : ℕ}
    (hn : 2 ≤ n) (hK : LieModel K .PSU n 2 1) :
    Nat.card K = ordTwistedA (n - 1) (2 ^ 1) := by
  have hcard := StatedAPI.card_of_statedClassicalModel_psu hn
    (hK.statedClassicalModel (by decide))
  have he : n - 1 + 1 = n := by omega
  rw [hcard, ordTwistedA, he, Nat.mul_comm (n - 1) n]

private theorem prime_dvd_psu_profile {p k n : ℕ} (hp : IsPrimitivePrimeDivisor p k)
    (hk : 0 < k) (hn : 4 ≤ n) {K : Type} [Group K] (hK : LieModel K .PSU n 2 1)
    (hd : p ∣ Nat.card K) : zU (n - 1) 1 k := by
  rw [psu_two_card_eq_standard_order (by omega) hK] at hd
  exact (profile_ordTwistedA (n := n - 1) (g := 1) (by omega) (by decide)).prim _ _ hp hk |>.mp hd

/-- A primitive divisor of the actual projective order occurs in the
standard unitary order profile whenever its period is at least four. -/
theorem psu_two_profile_of_projective_order {Q : Type*} {K : Type} [Group Q] [Finite Q] [Group K]
    {p k n : ℕ} (hp : IsPrimitivePrimeDivisor p k) (hk : 4 ≤ k)
    (A : AlmostSimpleData Q) (e : A.simpleSubgroup ≃* K)
    (hn : 4 ≤ n) (hK : LieModel K .PSU n 2 1)
    (hd : p ∣ Nat.card Q) : zU (n - 1) 1 k := by
  have hout : Nat.card (Outer A.simpleSubgroup) ∣ 6 := by
    change Nat.card (CFSG.ComponentClassification.OuterAutomorphisms.Outer A.simpleSubgroup) ∣ 6
    rw [outer_card_of_psu_model e hK (by omega) (by omega)]
    simp only [mul_one, pow_one]
    exact Nat.mul_dvd_mul_left 2 (Nat.gcd_dvd_right n 3)
  have horder : p ∣ Nat.card A.simpleSubgroup * Nat.card (Outer A.simpleSubgroup) := by
    have hi := index_dvd_card_outer A
    rw [← A.simpleSubgroup.card_mul_index] at hd
    exact hd.trans (Nat.mul_dvd_mul_left _ hi)
  rcases hp.prime.dvd_mul.mp horder with h | h
  · rw [Nat.card_congr e.toEquiv] at h
    exact prime_dvd_psu_profile hp (by omega) hn hK h
  · exact (primitive_not_dvd_six hp hk (h.trans hout)).elim

variable {G ι : Type*} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]

/-- A unitary fourth-moment-two action of dyadic degree `2^j` cannot have
the actual PSU_n(2) socle with `n < 2j`.  Both the group order and the
full outer order are used with their actual CFSG model identifications. -/
theorem twice_width_le_psu_two_rank_of_moment_two
    (ρ : G →* Matrix.unitaryGroup ι ℂ)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2)
    {j : ℕ} (hj : 4 ≤ j) (hd : Fintype.card ι = 2 ^ j)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    {K : Type} [Group K] (e : A.simpleSubgroup ≃* K)
    {n : ℕ} (hn : 4 ≤ n) (hK : LieModel K .PSU n 2 1) : 2 * j ≤ n := by
  have hdim : 2 ≤ Fintype.card ι := by
    rw [hd]
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ j by omega)
  have hdeg := degree_sq_sub_one_dvd_projective_order ρ hdim hm
  have hprime (k : ℕ) (hk : 4 ≤ k) (hk6 : k ≠ 6) (hkd : k ∣ j * 2) :
      zU (n - 1) 1 k := by
    obtain ⟨p, hp⟩ := exists_isPrimitivePrimeDivisor (k := k) (by omega) hk6
    have hpdeg : p ∣ Fintype.card ι ^ 2 - 1 := by
      rw [hd, ← pow_mul]
      exact hp.dvd.trans (Nat.pow_sub_one_dvd_pow_sub_one 2 hkd)
    exact psu_two_profile_of_projective_order hp hk A e hn hK (hpdeg.trans hdeg)
  rcases Nat.even_or_odd j with hej | hoj
  · obtain ⟨i, hi, h⟩ := hprime (2 * j) (by omega) (by omega)
      (by rw [Nat.mul_comm])
    have hin : i ≤ n := by
      have := (Finset.mem_Icc.mp hi).2
      omega
    rcases h with ⟨_, h⟩ | ⟨hoi, h, _⟩
    · rw [one_mul] at h
      exact (Nat.le_of_dvd (by have := (Finset.mem_Icc.mp hi).1; omega) h).trans hin
    · rw [one_mul] at h
      have hji : j ∣ i := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp h
      exact False.elim ((Nat.not_even_iff_odd.mpr hoi) (even_iff_two_dvd.mpr (hej.two_dvd.trans hji)))
  · obtain ⟨i, hi, h⟩ := hprime j hj (by have := Nat.odd_iff.mp hoj; omega) (dvd_mul_right j 2)
    have hip : 0 < i := by have := (Finset.mem_Icc.mp hi).1; omega
    have hin : i ≤ n := by have := (Finset.mem_Icc.mp hi).2; omega
    rcases h with ⟨hei, h⟩ | ⟨_, h, hni⟩
    · rw [one_mul] at h
      exact (Nat.le_of_dvd hip ((Nat.coprime_two_left.mpr hoj).mul_dvd_of_dvd_of_dvd hei.two_dvd h)).trans hin
    · rw [one_mul] at h hni
      exact False.elim (hni ((Nat.coprime_two_right.mpr hoj).dvd_of_dvd_mul_left h))

/-- In particular, no PSU_n(2) socle with n from four through seven can
occur at a dyadic degree of at least sixteen in the unitary case. -/
theorem no_small_psu_two_socle_of_moment_two
    (ρ : G →* Matrix.unitaryGroup ι ℂ)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2)
    {j : ℕ} (hj : 4 ≤ j) (hd : Fintype.card ι = 2 ^ j)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    {K : Type} [Group K] (e : A.simpleSubgroup ≃* K)
    {n : ℕ} (hn : 4 ≤ n) (hsmall : n ≤ 7) (hK : LieModel K .PSU n 2 1) : False := by
  have := twice_width_le_psu_two_rank_of_moment_two ρ hm hj hd A e hn hK
  omega

/-- The small standard unitary models have a uniform bound for every
faithful projective image with fourth moment below four. -/
theorem no_small_psu_two_socle_of_small_fourth_moment
    (ρ : G →* Matrix.unitaryGroup ι ℂ)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) < 4)
    (hd : 2^14 ≤ Fintype.card ι)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {K : Type} [Group K]
    (e : A.simpleSubgroup ≃* K) {n : ℕ} (hn : 4 ≤ n) (hn' : n ≤ 7)
    (hK : LieModel K .PSU n 2 1) : False := by
  let : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  let Q := G ⧸ Subgroup.center G
  have hS : Nat.card A.simpleSubgroup ≤ 2^48 := by
    rw [Nat.card_congr e.toEquiv,psu_two_card_eq_standard_order (by omega) hK]
    interval_cases n <;> decide
  have hOut : Nat.card (Outer A.simpleSubgroup) = 2 * Nat.gcd n 3 := by
    change Nat.card (CFSG.ComponentClassification.OuterAutomorphisms.Outer A.simpleSubgroup) = _
    rw [outer_card_of_psu_model e hK (by omega) (by omega)]
    simp
  have ho : 0 < Nat.card (Outer A.simpleSubgroup) := by
    rw [hOut]
    exact Nat.mul_pos (by decide) (Nat.gcd_pos_of_pos_right _ (by decide))
  have hi := Nat.le_of_dvd ho (index_dvd_card_outer A)
  have hQ : Nat.card Q ≤ 2^51 := by
    rw [← A.simpleSubgroup.card_mul_index]
    have hO : Nat.card (Outer A.simpleSubgroup) ≤ 6 := by
      rw [hOut]
      have := Nat.gcd_le_right n (by decide : 0 < 3)
      omega
    exact (Nat.mul_le_mul hS (hi.trans hO)).trans (by decide)
  have hm' := degree_pow_four_le_moment_mul_projective_order ρ hm
  have hqd : (Nat.card Q : ℝ) ≤ (2:ℝ)^51 := by exact_mod_cast hQ
  have hdp : (2:ℝ)^(14*4) ≤ (Fintype.card ι : ℝ)^4 := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hd) _
  have hupper : FiniteMoment.fourthMoment (fun g => (ρ g).val) * (Nat.card Q : ℝ) ≤
      4 * (2:ℝ)^51 :=
    (mul_le_mul_of_nonneg_right hm.le (by positivity)).trans
      (mul_le_mul_of_nonneg_left hqd (by positivity))
  have hfin := hdp.trans (hm'.trans hupper)
  norm_num at hfin

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
