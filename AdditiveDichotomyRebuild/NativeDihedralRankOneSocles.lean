import AdditiveDichotomyRebuild.NativeDihedralOddPSL2
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSL2Exclusion

/-! The even- and odd-field rank-one linear exclusions give a common
conclusion for the actual ordinary and normalized D3 images. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open CFSG.Blueprint NativeResidualAlmostSimple

/-- A faithful finite representation of sufficiently large degree and
fourth moment below four has no rank-one linear simple socle. -/
theorem no_psl_two_socle_of_small_fourth_moment
    {G ι : Type} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) < 4)
    (hd : 1024 ≤ Fintype.card ι) (B : AlmostSimpleData (G ⧸ Subgroup.center G))
    {p f : ℕ} (h : LieModel B.simpleSubgroup .PSL 2 p f) : False := by
  by_cases hp : p = 2
  · subst p
    obtain ⟨-,hf,-,hne,-⟩ := h.admissible
    have hf₂ : 2 ≤ f := by
      by_contra! hs
      have hf₁ : f = 1 := by omega
      subst f
      exact hne (by decide)
    exact no_psl_two_even_socle_of_small_fourth_moment ρ hρ hm (by omega) B
      (MulEquiv.refl _) hf₂ h
  · exact no_psl_two_odd_socle_of_small_fourth_moment ρ hρ hm hd B
      (MulEquiv.refl _) h.admissible.1 hp h

end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

namespace AdditiveDichotomyRebuild.NativeDihedralSocleExtraction

open NativeFiniteFourthMomentAlmostSimple NativeResidualAlmostSimple
open NativeMultiplicityMoments CFSG.Blueprint SourceFormNormalization

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {Γ : Type} [Group Γ] [Fintype Γ] {d : ℕ}

/-- The actual ordinary moment-two image excludes every linear rank-one
socle at the uniform sufficiently large degree cutoff. -/
theorem no_psl_two_in_ordinary_sector_image
    (A : Γ →* Matrix.unitaryGroup (Fin d) ℂ) (hd : 1024 ≤ d)
    (hm : FiniteMoment.fourthMoment (fun g => (A g).val) = 2)
    (B : AlmostSimpleData (A.range ⧸ Subgroup.center A.range)) :
    ∀ p f : ℕ, ¬ LieModel B.simpleSubgroup .PSL 2 p f := by
  let : Fintype A.range := Fintype.ofSurjective A.rangeRestrict A.rangeRestrict_surjective
  let ρ := A.range.subtype
  have hM : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2 :=
    (FiniteMoment.fourthMoment_surjective_hom A.rangeRestrict A.rangeRestrict_surjective
      (fun g : A.range => g.val.val)).symm.trans hm
  have hlt : FiniteMoment.fourthMoment (fun g => (ρ g).val) < 4 := by rw [hM]; norm_num
  intro p f h
  exact no_psl_two_socle_of_small_fourth_moment ρ Subtype.val_injective hlt
    (by simpa only [Fintype.card_fin] using hd) B h

/-- The same conclusion holds in the actual normalized orthogonal
moment-three image. -/
theorem no_psl_two_in_normalized_sector_image
    (A : Γ →* Matrix.unitaryGroup (Fin d) ℂ) (hd : 1024 ≤ d)
    (hm : FiniteMoment.fourthMoment (fun g => (A g).val) = 3)
    (s : SourceData Γ (Fin d)) (hs : s.representation = matrixUnits A)
    (B : AlmostSimpleData (Image s ⧸ Subgroup.center (Image s))) :
    ∀ p f : ℕ, ¬ LieModel B.simpleSubgroup .PSL 2 p f := by
  let ρ := normalizedFormUnitary s
  have hM := image_fourthMoment s
  rw [hs] at hM
  have hM' : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3 := hM.trans hm
  have hlt : FiniteMoment.fourthMoment (fun g => (ρ g).val) < 4 := by rw [hM']; norm_num
  intro p f h
  exact no_psl_two_socle_of_small_fourth_moment ρ (normalizedFormUnitary_injective s) hlt
    (by simpa only [Fintype.card_fin] using hd) B h

end
end AdditiveDichotomyRebuild.NativeDihedralSocleExtraction
