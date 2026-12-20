import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimpleBinaryLinear
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSUFormDyadic

/-! The form-fixed traceless constituent gives a binary primitive prime
whose period forces a binary linear socle past the actual dyadic degree. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open CFSG.Blueprint CFSG.Timmesfeld CFSG.Timmesfeld.Bang
open NativeResidualAlmostSimple NativeExtraspecialOperatorBasis
open NativeClassTwoOperatorSystemRepresentatives Module

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {G ι : Type} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]

/-- The actual form-fixed traceless constituent of a dyadic action puts
a primitive divisor of binary period at least `2 * (j - 1)` in its
projective group order, for either form sign. -/
theorem dyadic_form_moment_three_projective_period
    (ρ : G →* Matrix.unitaryGroup ι ℂ)
    (B : Mat ι) (hB : B ≠ 0)
    (hpres : ∀ g, (ρ g).val * B * (ρ g).val.transpose = B)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3)
    {j : ℕ} (hj : 5 ≤ j) (hd : Fintype.card ι = 2 ^ j) :
    ∃ k, 2*(j-1) ≤ k ∧ ∃ r, IsPrimitivePrimeDivisor r k ∧
      r ∣ Nat.card (G ⧸ Subgroup.center G) := by
  have hd3 : 3 ≤ Fintype.card ι := by
    rw [hd]
    exact (by decide : 3 ≤ 2^5).trans (Nat.pow_le_pow_right (by decide) hj)
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨hU, hs⟩ := moment_three_actual_form_unit_and_sign ρ (by omega) B hB hpres hm
  let U := hU.unit
  have hUB : (U : Mat ι) = B := hU.unit_spec
  have hpres' : ∀ g, (ρ g).val * (U : Mat ι) * (ρ g).val.transpose = (U : Mat ι) := by
    simpa only [hUB] using hpres
  obtain ⟨s, hs, hsB⟩ : ∃ s : ℂ, (s = 1 ∨ s = -1) ∧
      (U : Mat ι).transpose = s • (U : Mat ι) := by
    rw [hUB]
    rcases hs with hs | hs
    · exact ⟨1, Or.inl rfl, by simpa only [one_smul] using hs⟩
    · exact ⟨-1, Or.inr rfl, by simpa only [neg_smul,one_smul] using hs⟩
  have hD := formFixedTraceless_degree_dvd_projective_order ρ hd3 U hs hsB hpres' hm
  have hcard := twice_rank_formFixedTraceless U (by omega) hd hs hsB
  let D := finrank ℂ (formFixedTraceless U)
  have hperiod : ∃ k, 2 * (j - 1) ≤ k ∧ ∃ r, IsPrimitivePrimeDivisor r k ∧ r ∣ 2 * D := by
    rcases hs with rfl | rfl
    · let b := j - 1
      have hb : 4 ≤ b := by dsimp [b]; omega
      obtain ⟨r, hr⟩ := exists_isPrimitivePrimeDivisor (k := 2*b) (by omega) (by omega)
      have hplus : r ∣ 2^b + 1 :=
        (hr.dvd_add_one_iff (by omega) b).mpr
          ⟨dvd_refl _, Nat.not_dvd_of_pos_of_lt (by omega) (by omega)⟩
      have hjb : j = b + 1 := by dsimp [b]; omega
      have hq : 2^j + 2 = 2 * (2^b + 1) := by rw [hjb, pow_succ]; ring
      refine ⟨2*b, le_rfl, r, hr, ?_⟩
      change r ∣ 2 * finrank ℂ (formFixedTraceless U)
      rw [hcard, ite_eq_left rfl, hq]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hplus 2) _
    · obtain ⟨r, hr⟩ := exists_isPrimitivePrimeDivisor (k := 2*j) (by omega) (by omega)
      have hplus : r ∣ 2^j + 1 :=
        (hr.dvd_add_one_iff (by omega) j).mpr
          ⟨dvd_refl _, Nat.not_dvd_of_pos_of_lt (by omega) (by omega)⟩
      refine ⟨2*j, Nat.mul_le_mul_left 2 (Nat.sub_le _ _), r, hr, ?_⟩
      change r ∣ 2 * finrank ℂ (formFixedTraceless U)
      rw [hcard, ite_eq_right (by norm_num : (-1 : ℂ) ≠ 1)]
      exact dvd_mul_of_dvd_left hplus _
  rcases hperiod with ⟨k, hk, r, hr, hrd⟩
  have hk0 : 0 < k := by omega
  have hnot : ¬ r ∣ 2 := fun hn =>
    hr.ne_two hk0 ((Nat.prime_dvd_prime_iff_eq hr.prime Nat.prime_two).mp hn)
  have hrQ := ((hr.prime.dvd_mul.mp hrd).resolve_left hnot).trans hD
  exact ⟨k,hk,r,hr,hrQ⟩

/-- A binary projective linear socle is impossible in the actual degree-\(2^j\)
fourth-moment-three action for either sign of the preserved form. -/
theorem no_binary_linear_socle_of_dyadic_moment_three
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (B : Mat ι) (hB : B ≠ 0)
    (hpres : ∀ g, (ρ g).val * B * (ρ g).val.transpose = B)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {m j : ℕ}
    (hj : 5 ≤ j) (hd : Fintype.card ι = 2 ^ j)
    (hModel : LieModel A.simpleSubgroup .PSL m 2 1) : False := by
  obtain ⟨k,hk,r,hr,hrQ⟩ := dyadic_form_moment_three_projective_period ρ B hB hpres hm hj hd
  have hk0 : 0 < k := by omega
  have hm3 : 3 ≤ m := by
    obtain ⟨_, _, hm2, hneq, _⟩ := hModel.admissible
    by_contra! hh
    exact hneq (Prod.ext (by omega) rfl)
  have hM := primitive_binary_linear_socle_rank A hm3 hk0 hModel hr hrQ
  have hlo := degree_lower_binary_linear ρ hρ A (by omega) hModel
  rw [hd] at hlo
  have hpow : (2:ℕ)^(j+1) ≤ 2^(m-1) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [pow_succ] at hpow
  have := Nat.one_lt_two_pow (by omega : j ≠ 0)
  omega

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
