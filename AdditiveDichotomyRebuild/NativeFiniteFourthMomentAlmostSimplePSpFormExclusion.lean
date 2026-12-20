import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSpFormSpectrum
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSpFormTraceArithmetic

/-! Fourth moment three for the actual invariant bilinear form and higher
odd-prime symplectic socles in dyadic degree. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open CFSG.Open CFSG.Blueprint NativeResidualAlmostSimple NativePauliMomentOrbits
open NativeExtraspecialOperatorBasis NativeClassTwoOperatorSystemRepresentatives
open scoped Matrix
noncomputable section
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

variable {G ι : Type*} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]

/-- The literal invariant tensor in the dyadic moment-three branch forces
defining prime five, alternating type and the displayed degree. -/
theorem psp_higher_dyadic_moment_three_reduction
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (B : Mat ι) (hB0 : B ≠ 0)
    (hB : ∀ g, (ρ g).val * B * (ρ g).val.transpose = B)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3)
    {j : ℕ} (hj : 4 ≤ j) (hd : Fintype.card ι = 2 ^ j)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {K : Type} [Group K]
    (e : A.simpleSubgroup ≃* K) {a p : ℕ} (ha : 3 ≤ a) (hp : p = 3 ∨ p = 5)
    (hK : LieModel K .PSp a p 1) :
    p = 5 ∧ B.transpose = -B ∧ 2 * (2 : ℤ) ^ j = (5 : ℤ) ^ a + 3 := by
  have hlarge : 16 ≤ Fintype.card ι := by
    rw [hd]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) hj
  have hp' : p.Prime := by rcases hp with rfl | rfl <;> decide
  have hnd : ¬ p ∣ Fintype.card ι := by
    rw [hd]
    intro h
    have he := (Nat.prime_dvd_prime_iff_eq hp' Nat.prime_two).mp (hp'.dvd_of_dvd_pow h)
    omega
  obtain ⟨⟨u, rfl⟩, hsign⟩ := moment_three_actual_form_unit_and_sign ρ (by omega) B hB0 hB hm
  obtain ⟨s, hs, hsu⟩ : ∃ s : ℂ, (s = 1 ∨ s = -1) ∧
      (u : Mat ι).transpose = s • (u : Mat ι) := by
    rcases hsign with h | h
    · exact ⟨1, Or.inl rfl, by simpa only [one_smul] using h⟩
    · exact ⟨-1, Or.inr rfl, by simpa only [neg_one_smul] using h⟩
  have hcases := psp_higher_moment_three_form_trace_cases ρ hρ (by omega) u hB hs hsu
    hm A e ha hp hK hnd
  dsimp only at hcases
  rw [hd, Nat.cast_pow, Nat.cast_ofNat] at hcases
  rcases hp with rfl | rfl
  · exact False.elim (no_dyadic_psp_three_form_trace_cases ha hj hs
      (by simpa only [Nat.cast_ofNat, show (3 : ℂ) - 1 = 2 by norm_num] using hcases))
  · obtain ⟨he, hj'⟩ := dyadic_psp_five_form_trace_cases_reduce ha hj hs
      (by simpa only [Nat.cast_ofNat, show (5 : ℂ) - 1 = 4 by norm_num] using hcases)
    exact ⟨rfl, by simpa only [he, neg_one_smul] using hsu, hj'⟩

/-- Higher-rank projective symplectic socles over three are excluded for
the literal moment-three invariant form in dyadic degree. -/
theorem no_psp_three_higher_dyadic_socle_of_moment_three
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (B : Mat ι) (hB0 : B ≠ 0)
    (hB : ∀ g, (ρ g).val * B * (ρ g).val.transpose = B)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3)
    {j : ℕ} (hj : 4 ≤ j) (hd : Fintype.card ι = 2 ^ j)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {K : Type} [Group K]
    (e : A.simpleSubgroup ≃* K) {a : ℕ} (ha : 3 ≤ a)
    (hK : LieModel K .PSp a 3 1) : False := by
  have h := psp_higher_dyadic_moment_three_reduction ρ hρ B hB0 hB hm hj hd A e ha
    (Or.inl rfl) hK
  exact (by decide : (3 : ℕ) ≠ 5) h.1

/-- A symmetric invariant form also excludes the higher-rank socles over
five in dyadic degree at moment three. -/
theorem no_psp_five_symmetric_higher_dyadic_socle_of_moment_three
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (B : Mat ι) (hB0 : B ≠ 0) (hs : B.transpose = B)
    (hB : ∀ g, (ρ g).val * B * (ρ g).val.transpose = B)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3)
    {j : ℕ} (hj : 4 ≤ j) (hd : Fintype.card ι = 2 ^ j)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {K : Type} [Group K]
    (e : A.simpleSubgroup ≃* K) {a : ℕ} (ha : 3 ≤ a)
    (hK : LieModel K .PSp a 5 1) : False := by
  have h := psp_higher_dyadic_moment_three_reduction ρ hρ B hB0 hB hm hj hd A e ha
    (Or.inr rfl) hK
  have he : B + B = 0 := (eq_neg_iff_add_eq_zero).mp (hs.symm.trans h.2.1)
  rw [← two_smul ℂ] at he
  exact hB0 ((smul_eq_zero.mp he).resolve_left two_ne_zero)

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
