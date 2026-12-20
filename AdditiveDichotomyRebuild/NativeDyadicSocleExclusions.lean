import AdditiveDichotomyRebuild.NativeFiniteFourthMomentPSLEvenLowDyadic
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSpDyadic
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentPSUThreeEvenDyadic
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentPSUThreePrimeToDegree
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSUOddHigher
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSUOddHigherActualSpectrum
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentEvenOrthogonalExclusion
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentPSpCharacteristicTwoDyadic
import AdditiveDichotomyRebuild.NativeDihedralAlmostSimpleFamilyExclusions
import AdditiveDichotomyRebuild.NativeParityActualSocleExclusions

/-! Uniform reductions on a dyadic actual moment image. Full physical
widths and original parity sectors use the same faithful-image theorem. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open GateSemantics CFSG.Blueprint NativeResidualAlmostSimple
open CFSG.Blueprint.NativeSporadic (SporadicRep)
open NativeExtraspecialOperatorBasis NativeDihedralSocleExtraction

noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- Families already eliminated from the actual unitary and normalized
form images at sufficiently large dyadic degree. -/
structure DyadicSocleExclusions (S : Type) [Group S] : Prop where
  alternating : ∀ n, ¬ Nonempty (S ≃* AltGroup n)
  binaryLinear : ∀ n, ¬ LieModel S .PSL n 2 1
  rankOneLinear : ∀ p f, ¬ LieModel S .PSL 2 p f
  evenLinear : ∀ n f, ¬ LieModel S .PSL n 2 f
  binaryUnitary : ∀ n, ¬ LieModel S .PSU n 2 1
  rankTwoUnitary : ∀ p f, ¬ LieModel S .PSU 3 p f
  oddSymplectic : ∀ a p f, p ≠ 2 → ¬ LieModel S .PSp a p f
  suzuki : ∀ f, ¬ LieModel S .twistedB2 0 2 f
  sporadic : ¬ SporadicRep S
  tits : ∀ p f, ¬ ReeTitsModel S .Tits p f
  oddHigherUnitary : ∀ m p f, 2 ≤ m → p ≠ 2 → 5 ≤ p^f → ¬ LieModel S .PSU (m+2) p f
  evenOrthogonal : ∀ (split : Bool) a f,
    ¬ LieModel S (if split then .POmegaPlus else .POmegaMinus) a 2 f
  evenSymplectic : ∀ a f, ¬ LieModel S .PSp a 2 f

/-- Compatibility with callers that only need the higher linear ranks. -/
theorem DyadicSocleExclusions.largeEvenLinear {S : Type} [Group S]
    (h : DyadicSocleExclusions S) (n f : ℕ) (_ : 5 ≤ n) : ¬ LieModel S .PSL n 2 f :=
  h.evenLinear n f

private theorem psu_binary_rank_at_least_four {S : Type} [Group S] {n : ℕ}
    (h : LieModel S .PSU n 2 1) : 4 ≤ n := by
  obtain ⟨_,_,hn,he⟩ := h.admissible
  by_contra! hlt
  exact he (Prod.ext (by omega) rfl)

variable {G ι : Type} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]

/-- The actual ordinary action or normalized form action in dyadic
degree excludes these socles uniformly in rank and field. -/
theorem dyadic_socle_exclusions (ρ : G →* Matrix.unitaryGroup ι ℂ)
    (hρ : Function.Injective ρ) {j : ℕ} (hj : 78 ≤ j) (hd : Fintype.card ι = 2^j)
    (hspor : 4*sporadicProjectiveOrderBound < Fintype.card ι)
    (htits : 4*titsProjectiveOrderBound < Fintype.card ι)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2 ∨
      ∃ T : Mat ι, T ≠ 0 ∧ (∀ g, (ρ g).val*T*(ρ g).val.transpose = T) ∧
        FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) : DyadicSocleExclusions A.simpleSubgroup := by
  have hlarge : (2:ℕ)^78 ≤ Fintype.card ι := by
    rw [hd]
    exact Nat.pow_le_pow_right (by decide) hj
  have h18 : 262144 ≤ Fintype.card ι := (by decide : 262144 ≤ (2:ℕ)^78).trans hlarge
  haveI : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have h4 : 4 ∣ Fintype.card ι := by
    rw [hd,show (4:ℕ) = 2^2 by decide]
    exact pow_dvd_pow 2 (by omega)
  have hlt : FiniteMoment.fourthMoment (fun g => (ρ g).val) < 4 := by
    rcases hm with h | ⟨T,hT,hPres,h⟩ <;> rw [h] <;> norm_num
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rintro n ⟨e⟩
    rcases hm with h | ⟨T,hT,hPres,h⟩
    · exact no_alternating_socle_of_large_moment_two ρ hρ h hlarge A e
    · exact no_alternating_socle_of_large_moment_three_of_tensor ρ hρ h hlarge T hT hPres A e
  · intro n h
    rcases hm with h₂ | ⟨T,hT,hPres,h₃⟩
    · exact no_binary_linear_socle_of_dyadic_moment_two ρ hρ h₂ A (by omega) hd h
    · exact no_binary_linear_socle_of_dyadic_moment_three ρ hρ T hT hPres h₃ A (by omega) hd h
  · intro p f h
    exact no_psl_two_socle_of_small_fourth_moment ρ hρ hlt (by omega) A h
  · intro n f h
    have hn := h.admissible.2.2.1
    have hf := h.admissible.2.1
    by_cases hn₂ : n = 2
    · subst n
      exact no_psl_two_socle_of_small_fourth_moment ρ hρ hlt (by omega) A h
    by_cases hf₁ : f = 1
    · subst f
      rcases hm with h₂ | ⟨T,hT,hPres,h₃⟩
      · exact no_binary_linear_socle_of_dyadic_moment_two ρ hρ h₂ A (by omega) hd h
      · exact no_binary_linear_socle_of_dyadic_moment_three ρ hρ T hT hPres h₃ A (by omega) hd h
    by_cases hn₅ : 5 ≤ n
    · rcases hm with h₂ | ⟨T,hT,hPres,h₃⟩
      · exact no_even_linear_socle_of_dyadic_moment_two_large_rank ρ hρ h₂ A hn₅ (by omega) hd h
      · exact no_even_linear_socle_of_dyadic_moment_three_large_rank ρ hρ T hT hPres h₃
          A hn₅ (by omega) hd h
    · rcases hm with h₂ | ⟨T,hT,hPres,h₃⟩
      · exact no_even_linear_low_socle_of_dyadic_moment_two ρ hρ h₂ A (by omega)
          (by omega) (by omega) hd h
      · exact no_even_linear_low_socle_of_dyadic_moment_three ρ hρ T hT hPres h₃ A (by omega)
          (by omega) (by omega) hd h
  · intro n h
    have hn := psu_binary_rank_at_least_four h
    rcases hm with h₂ | ⟨T,hT,hPres,h₃⟩
    · exact no_psu_two_socle_of_moment_two ρ hρ h₂ (by omega) hd A (MulEquiv.refl _) hn h
    · exact no_psu_two_socle_of_moment_three_large_degree ρ hρ (by omega) h4 T hT hPres h₃
        A (MulEquiv.refl _) hn h
  · intro p f h
    by_cases hp : p = 2
    · subst p
      rcases hm with h₂ | ⟨T,hT,hPres,h₃⟩
      · exact no_even_psu_three_socle_of_dyadic_moment_two ρ hρ h₂ (by omega) hd A h
      · exact no_even_psu_three_socle_of_dyadic_moment_three ρ hρ h₃ (by omega) hd T hT hPres A h
    · rcases hm with h₂ | ⟨T,hT,hPres,h₃⟩
      · exact no_odd_psu_three_socle_of_dyadic_moment_two ρ hρ h₂ (by omega) hd A hp h
      · exact no_odd_psu_three_socle_of_dyadic_moment_three ρ hρ h₃ (by omega) hd T hT hPres A hp h
  · intro a p f hp h
    exact no_psp_odd_field_dyadic_socle ρ hρ (by omega) hd A (MulEquiv.refl _) hp h hm
  · intro f h
    exact no_suzuki_socle_of_small_fourth_moment ρ hρ hlt h18 A h
  · exact no_sporadic_socle_of_small_fourth_moment ρ hlt hspor A (MulEquiv.refl _)
  · intro p f h
    exact no_tits_socle_of_small_fourth_moment ρ hlt htits A (MulEquiv.refl _) h
  · intro m p f hm₂ hp hq h
    have hExc : (m+2,p^f) ≠ (4,3) := by
      intro hEq
      have hbad := congrArg Prod.snd hEq
      change p^f = 3 at hbad
      omega
    exact PSUOddHigher.no_odd_psu_higher_socle_of_dyadic_moment ρ hρ (by omega) hd A hm₂ hp hExc h
      (hm.imp id (fun hF => ⟨hq,hF⟩))
  · intro split a f h
    exact no_even_orthogonal_socle_of_dyadic_moment ρ hρ A (by omega) hd h hm
  · intro a f h
    rcases hm with h₂ | ⟨T,hT,hPr,h₃⟩
    · exact no_psp_characteristic_two_socle_of_moment_two_dyadic ρ hρ (by omega) hd h₂ A h
    · exact no_psp_characteristic_two_socle_of_moment_three_dyadic ρ hρ (by omega) hd T hT hPr h₃ A h

/-- The original ordinary or symmetric-form dyadic image excludes higher
odd unitary socles. Symmetry is needed for the field-three moment-three case. -/
theorem dyadic_odd_higher_unitary_socle_exclusion
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    {j : ℕ} (hj : 7 ≤ j) (hd : Fintype.card ι = 2^j)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2 ∨
      ∃ T : Mat ι, T ≠ 0 ∧ (∀ g, (ρ g).val*T*(ρ g).val.transpose=T) ∧
        T.transpose = T ∧ FiniteMoment.fourthMoment (fun g => (ρ g).val)=3)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    {n p f : ℕ} (hn : 4 ≤ n) (hp : p ≠ 2)
    (h : LieModel A.simpleSubgroup .PSU n p f) : False := by
  rcases hm with h₂ | ⟨T,hT,hPres,hSym,h₃⟩
  · exact PSUOddHigher.no_odd_psu_higher_socle_of_large_dyadic_moment ρ hρ hj hd A
      hn hp h (Or.inl h₂)
  by_cases hq : 5 ≤ p^f
  · exact PSUOddHigher.no_odd_psu_higher_socle_of_large_dyadic_moment ρ hρ hj hd A
      hn hp h (Or.inr ⟨hq,T,hT,hPres,h₃⟩)
  have hp' := h.admissible.1
  have hf := h.admissible.2.1
  have hq₀ : 3 ≤ p^f := (show 3 ≤ p by have := hp'.two_le; omega).trans
    (by simpa only [pow_one] using Nat.pow_le_pow_right hp'.pos hf)
  have ho : Odd (p^f) := (hp'.odd_of_ne_two hp).pow
  obtain ⟨k,hOdd⟩ := ho
  have hq₃ : p^f=3 := by omega
  by_cases hn4 : n=4
  · have hd₀ : 102 ≤ Fintype.card ι := by
      rw [hd]
      exact (by decide : 102 ≤ (2:ℕ)^7).trans (Nat.pow_le_pow_right (by decide) hj)
    exact PSUOddHigher.no_psu_four_three_of_degree_ge_102 ρ hd₀ (by rw [h₃]; norm_num)
      A hq₃ (by simpa only [hn4] using h)
  obtain ⟨m,rfl⟩ : ∃ m : ℕ, n=m+2 := ⟨n-2,by omega⟩
  exact PSUOddHigher.no_psu_field_three_symmetric_dyadic ρ hρ (by omega) hd T hT hPres hSym h₃
    A (by omega) hp hq₃ h

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
