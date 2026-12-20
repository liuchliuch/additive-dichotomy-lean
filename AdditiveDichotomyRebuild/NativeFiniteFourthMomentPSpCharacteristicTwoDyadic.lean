import AdditiveDichotomyRebuild.NativeFiniteFourthMomentPSpEvenDyadicExclusion
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentPSpBinarySignedDyadic

/-! The actual finite dyadic images exclude every characteristic-two
symplectic socle in the ordinary and form-preserving moment cases. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open CFSG.Blueprint NativeResidualAlmostSimple NativeExtraspecialOperatorBasis
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {G : Type} {ι : Type*} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]

theorem no_psp_characteristic_two_socle_of_moment_two_dyadic
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    {j : ℕ} (hj : 4 ≤ j) (hd : Fintype.card ι=2^j)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val)=2)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    {a f : ℕ} (hK : LieModel A.simpleSubgroup .PSp a 2 f) : False := by
  have hf := hK.admissible.2.1
  have ha := hK.admissible.2.2.1
  by_cases he : f=1
  · subst f
    exact no_psp_binary_socle_of_moment_two_dyadic ρ hρ hj hd hm A hK
  · exact no_psp_even_extension_socle_of_moment_two_dyadic (j := j) ρ hρ
      (by omega : 1 ≤ j) hd hm A (MulEquiv.refl _) (a := a) (f := f)
      ha (by omega : 2 ≤ f) hK

theorem no_psp_characteristic_two_socle_of_moment_three_dyadic
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    {j : ℕ} (hj : 6 ≤ j) (hd : Fintype.card ι=2^j)
    (B : Mat ι) (hB0 : B ≠ 0)
    (hB : ∀ g, (ρ g).val*B*(ρ g).val.transpose=B)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val)=3)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    {a f : ℕ} (hK : LieModel A.simpleSubgroup .PSp a 2 f) : False := by
  have hf := hK.admissible.2.1
  have ha := hK.admissible.2.2.1
  by_cases he : f=1
  · subst f
    exact no_psp_binary_socle_of_moment_three_dyadic ρ hρ hj hd B hB0 hB hm A hK
  · exact no_psp_even_extension_socle_of_moment_three_dyadic (j := j) ρ hρ
      (by omega : 3 ≤ j) hd B hB0 hB hm A (MulEquiv.refl _) (a := a) (f := f)
      ha (by omega : 2 ≤ f) hK

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
