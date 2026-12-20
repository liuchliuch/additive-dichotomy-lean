import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSUExclusion
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSp4Form

/-! The exact form-fixed traceless degree controls the possible unitary
socle in the original dyadic fourth-moment-three action. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open CFSG.Blueprint CFSG.Timmesfeld CFSG.Timmesfeld.Orders CFSG.Timmesfeld.Bang
open NativeResidualAlmostSimple NativeExtraspecialOperatorBasis
open NativeClassTwoOperatorSystemRepresentatives Module
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {G ι : Type} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]

theorem twice_rank_formFixedTraceless (B : MatUnit ι) [Nonempty ι]
    {j : ℕ} (hj : 4 ≤ j) (hd : Fintype.card ι = 2 ^ j) {s : ℂ}
    (hs : s = 1 ∨ s = -1) (hsB : (B : Mat ι).transpose = s • (B : Mat ι)) :
    2 * finrank ℂ (formFixedTraceless B) =
      if s = 1 then (2 ^ j - 1) * (2 ^ j + 2) else (2 ^ j + 1) * (2 ^ j - 2) := by
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hfin := finrank_formFixedTraceless B hs2 hsB
  rw [hd] at hfin
  push_cast at hfin
  have h1 : 1 ≤ (2 : ℕ) ^ j := Nat.one_le_two_pow
  have h2 : 2 ≤ (2 : ℕ) ^ j := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ j by omega)
  apply Nat.cast_injective (R := ℂ)
  rcases hs with rfl | rfl
  · push_cast [Nat.cast_sub h1]
    rw [hfin]
    simp only [ite_true]
    ring
  · simp only [show (-1 : ℂ) ≠ 1 by norm_num, ite_false]
    push_cast [Nat.cast_sub h2]
    rw [hfin]
    ring

private theorem twice_width_le_psu_two_rank_of_form
    {Q : Type*} {K : Type} [Group Q] [Finite Q] [Group K] (A : AlmostSimpleData Q)
    {n j : ℕ} (e : A.simpleSubgroup ≃* K) (hn : 4 ≤ n) (hK : LieModel K .PSU n 2 1)
    (hj : 4 ≤ j) {s : ℂ}
    (hs : (Odd j ∧ s = 1) ∨ (Even j ∧ s = -1))
    {D : ℕ} (hD : D ∣ Nat.card Q)
    (hcard : 2 * D =
      if s = 1 then (2 ^ j - 1) * (2 ^ j + 2) else (2 ^ j + 1) * (2 ^ j - 2)) :
    2 * j ≤ n := by
  have hprofile {q k : ℕ} (hq : IsPrimitivePrimeDivisor q k) (hk : 4 ≤ k)
      (hdiv : q ∣ 2 * D) : zU (n - 1) 1 k := by
    have hq2 : ¬ q ∣ 2 := fun hd =>
      hq.ne_two (by omega) ((Nat.prime_dvd_prime_iff_eq hq.prime Nat.prime_two).mp hd)
    exact psu_two_profile_of_projective_order hq hk A e hn hK
      (((hq.prime.dvd_mul.mp hdiv).resolve_left hq2).trans hD)
  have hib {i : ℕ} (hi : i ∈ Finset.Icc 2 (n - 1 + 1)) : 0 < i ∧ i ≤ n := by
    have := Finset.mem_Icc.mp hi
    omega
  rcases hs with ⟨hodd, rfl⟩ | ⟨heven, rfl⟩
  · have hj6 : j ≠ 6 := by have := Nat.odd_iff.mp hodd; omega
    obtain ⟨q, hq⟩ := exists_isPrimitivePrimeDivisor (k := j) (by omega) hj6
    simp at hcard
    have hdiv : q ∣ 2 * D := by rw [hcard]; exact dvd_mul_of_dvd_left hq.dvd _
    obtain ⟨i, hi, hp⟩ := hprofile hq hj hdiv
    obtain ⟨hip, hin⟩ := hib hi
    rcases hp with ⟨hei, hv⟩ | ⟨_, hv, hnv⟩
    · rw [one_mul] at hv
      exact (Nat.le_of_dvd hip ((Nat.coprime_two_left.mpr hodd).mul_dvd_of_dvd_of_dvd
        hei.two_dvd hv)).trans hin
    · rw [one_mul] at hv hnv
      exact (hnv ((Nat.coprime_two_right.mpr hodd).dvd_of_dvd_mul_left hv)).elim
  · obtain ⟨q, hq⟩ := exists_isPrimitivePrimeDivisor (k := 2 * j) (by omega) (by omega)
    simp only [show (-1 : ℂ) ≠ 1 by norm_num, ite_false] at hcard
    have hplus := (hq.dvd_add_one_iff (by omega) j).mpr ⟨dvd_refl _, Nat.not_dvd_of_pos_of_lt (by omega) (by omega)⟩
    have hdiv : q ∣ 2 * D := by rw [hcard]; exact dvd_mul_of_dvd_left hplus _
    obtain ⟨i, hi, hp⟩ := hprofile hq (by omega) hdiv
    obtain ⟨hip, hin⟩ := hib hi
    rcases hp with ⟨_, hv⟩ | ⟨hoi, hv, _⟩
    · rw [one_mul] at hv
      exact (Nat.le_of_dvd hip hv).trans hin
    · rw [one_mul] at hv
      have hjdiv : j ∣ i := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hv
      exact ((Nat.not_even_iff_odd.mpr hoi) (even_iff_two_dvd.mpr (heven.two_dvd.trans hjdiv))).elim

/-- The literal symmetric form in odd dyadic exponent and the literal
alternating form in even exponent each exclude the PSU_n(2) socle. -/
theorem no_psu_two_socle_of_moment_three_dyadic
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (B : Mat ι) (hB : B ≠ 0)
    (hpres : ∀ g, (ρ g).val * B * (ρ g).val.transpose = B)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3)
    {j : ℕ} (hj : 4 ≤ j) (hd : Fintype.card ι = 2 ^ j)
    (hSign : (Odd j ∧ B.transpose = B) ∨ (Even j ∧ B.transpose = -B))
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {K : Type} [Group K]
    (e : A.simpleSubgroup ≃* K) {n : ℕ} (hn : 4 ≤ n) (hK : LieModel K .PSU n 2 1) :
    False := by
  have hbig : 3 ≤ Fintype.card ι := by
    rw [hd]
    exact (by decide : 3 ≤ 2^4).trans
      (Nat.pow_le_pow_right (by decide : 0 < 2) hj)
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨hU, _⟩ := moment_three_actual_form_unit_and_sign ρ (by omega) B hB hpres hm
  let U := hU.unit
  have hUB : (U : Mat ι) = B := hU.unit_spec
  have hpres' : ∀ g, (ρ g).val * (U : Mat ι) * (ρ g).val.transpose = (U : Mat ι) := by
    simpa only [hUB] using hpres
  obtain ⟨s, hs, hsB⟩ : ∃ s : ℂ,
      ((Odd j ∧ s = 1) ∨ (Even j ∧ s = -1)) ∧ (U : Mat ι).transpose = s • (U : Mat ι) := by
    rw [hUB]
    rcases hSign with ⟨ho, h⟩ | ⟨he, h⟩
    · exact ⟨1, Or.inl ⟨ho,rfl⟩, by simpa only [one_smul] using h⟩
    · exact ⟨-1, Or.inr ⟨he,rfl⟩, by simpa only [neg_smul,one_smul] using h⟩
  have hs' : s = 1 ∨ s = -1 := hs.imp And.right And.right
  have hD := formFixedTraceless_degree_dvd_projective_order ρ hbig U hs' hsB hpres' hm
  have hcard := twice_rank_formFixedTraceless U hj hd hs' hsB
  have hrank := twice_width_le_psu_two_rank_of_form A e hn hK hj hs hD hcard
  have hdeg := psu_two_original_faithful_degree_lower ρ hρ A e (by omega) hK
  rw [hd] at hdeg
  have hle := (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp hdeg
  omega

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
