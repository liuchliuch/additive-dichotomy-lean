import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSpFieldExclusion
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSp4Form
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSpSignedExclusion

/-! Every symplectic socle over three or five in the paper's dyadic
width range is excluded directly on the actual moment image. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open NativeResidualAlmostSimple NativeExtraspecialOperatorBasis CFSG.Blueprint
noncomputable section

/-- Exclude all ranks at least two in the two symplectic families
for actual ordinary or form-normalized fourth moments. -/
theorem no_psp_small_field_dyadic_socle
    {G ι : Type} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    {j : ℕ} (hj : 5 ≤ j) (hd : Fintype.card ι = 2 ^ j)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    {K : Type} [Group K] (e : A.simpleSubgroup ≃* K)
    {a p : ℕ} (ha : 2 ≤ a) (hp : p = 3 ∨ p = 5) (hK : LieModel K .PSp a p 1)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2 ∨
      ∃ B : Mat ι, B ≠ 0 ∧ (∀ g, (ρ g).val * B * (ρ g).val.transpose = B) ∧
        FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3) : False := by
  rcases hm with hm | ⟨B,hB,hpres,hm⟩
  · rcases eq_or_lt_of_le ha with rfl | ha
    · exact no_psp_four_small_socle_of_moment_two ρ hm (by omega) hd A e hp hK
    · exact no_psp_higher_dyadic_socle_of_moment_two ρ hρ hm (by omega) hd A e ha hp hK
  · rcases eq_or_lt_of_le ha with rfl | ha
    · exact no_psp_four_small_socle_of_moment_three ρ B hB hpres hm hj hd A e hp hK
    · exact no_psp_higher_dyadic_socle_of_moment_three ρ hρ B hB hpres hm (by omega) hd A e ha hp hK

/-- The actual dyadic ordinary or form-normalized moment excludes every
odd-characteristic symplectic socle at the stated width. -/
theorem no_psp_odd_field_dyadic_socle
    {G ι : Type} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    {j : ℕ} (hj : 5 ≤ j) (hd : Fintype.card ι = 2 ^ j)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    {K : Type} [Group K] (e : A.simpleSubgroup ≃* K)
    {a p f : ℕ} (hp2 : p ≠ 2) (hK : LieModel K .PSp a p f)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2 ∨
      ∃ B : Mat ι, B ≠ 0 ∧ (∀ g, (ρ g).val * B * (ρ g).val.transpose = B) ∧
        FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3) : False := by
  have hp := hK.admissible.1
  have hf := hK.admissible.2.1
  have ha := hK.admissible.2.2.1
  rcases psp_odd_field_order_cases hp hp2 hf with ⟨rfl,hsmall⟩ | hlarge
  · exact no_psp_small_field_dyadic_socle ρ hρ hj hd A e ha hsmall hK hm
  · have hdim : 3 ≤ Fintype.card ι := by
      rw [hd]
      exact (by decide : 3 ≤ (2 : ℕ)^5).trans (Nat.pow_le_pow_right (by decide) hj)
    rcases hm with hm | ⟨B,hB,hpres,hm⟩
    · exact no_psp_odd_field_socle_of_moment_two ρ hρ (by omega) hm A e
        ha hp hp2 hf hlarge hK
    · exact no_psp_odd_field_socle_of_moment_three ρ hρ hdim B hB hpres hm A e
        ha hp hp2 hf hlarge hK

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
