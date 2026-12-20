import AdditiveDichotomyRebuild.NativeDihedralRankOneSocles
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentPSUThreeOrder
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentPSUThreeOdd
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentPSUThreePrimeToDegree
import AdditiveDichotomyRebuild.NativeDihedralPSUForm

/-! The exact projective order bound excludes unitary rank-one socles
over small fields in the original ordinary and orthogonal D3 images. -/
namespace AdditiveDichotomyRebuild.NativeDihedralSocleExtraction

open CFSG.Blueprint NativeFiniteFourthMomentAlmostSimple NativeResidualAlmostSimple
open NativeMultiplicityMoments SourceFormNormalization

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {Γ : Type} [Group Γ] [Fintype Γ] {d : ℕ}

/-- The actual faithful ordinary moment-two image has no PSU₃ socle
over a field of size at most 64 in the cutoff range. -/
theorem no_small_field_psu_three_in_ordinary_sector_image
    (A : Γ →* Matrix.unitaryGroup (Fin d) ℂ) (hd : 2^14 ≤ d)
    (hm : FiniteMoment.fourthMoment (fun g => (A g).val) = 2)
    (B : AlmostSimpleData (A.range ⧸ Subgroup.center A.range)) :
    ∀ p f : ℕ, p^f ≤ 64 → ¬ LieModel B.simpleSubgroup .PSU 3 p f := by
  let : Fintype A.range := Fintype.ofSurjective A.rangeRestrict A.rangeRestrict_surjective
  let ρ := A.range.subtype
  have hM : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2 :=
    (FiniteMoment.fourthMoment_surjective_hom A.rangeRestrict A.rangeRestrict_surjective
      (fun g : A.range => g.val.val)).symm.trans hm
  have hlt : FiniteMoment.fourthMoment (fun g => (ρ g).val) < 4 := by rw [hM]; norm_num
  intro p f hq h
  exact no_small_field_psu_three_socle_of_small_fourth_moment ρ hlt
    (by simpa only [Fintype.card_fin] using hd) B hq h

/-- The same small-field exclusion in the actual normalized orthogonal
moment-three image of the source sector. -/
theorem no_small_field_psu_three_in_normalized_sector_image
    (A : Γ →* Matrix.unitaryGroup (Fin d) ℂ) (hd : 2^14 ≤ d)
    (hm : FiniteMoment.fourthMoment (fun g => (A g).val) = 3)
    (s : SourceData Γ (Fin d)) (hs : s.representation = matrixUnits A)
    (B : AlmostSimpleData (Image s ⧸ Subgroup.center (Image s))) :
    ∀ p f : ℕ, p^f ≤ 64 → ¬ LieModel B.simpleSubgroup .PSU 3 p f := by
  let ρ := normalizedFormUnitary s
  have hM := image_fourthMoment s
  rw [hs] at hM
  have hM' : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3 := hM.trans hm
  have hlt : FiniteMoment.fourthMoment (fun g => (ρ g).val) < 4 := by rw [hM']; norm_num
  intro p f hq h
  exact no_small_field_psu_three_socle_of_small_fourth_moment ρ hlt
    (by simpa only [Fintype.card_fin] using hd) B hq h

/-- The original odd ordinary sector excludes unitary rank one over
every odd field. Its coprime local lift does not impose a degree-prime condition. -/
theorem no_odd_psu_three_in_ordinary_sector_image
    (A : Γ →* Matrix.unitaryGroup (Fin d) ℂ) (ho : Odd d) (hd : 5 ≤ d)
    (hm : FiniteMoment.fourthMoment (fun g => (A g).val) = 2)
    (B : AlmostSimpleData (A.range ⧸ Subgroup.center A.range)) :
    ∀ p f : ℕ, p ≠ 2 → ¬ LieModel B.simpleSubgroup .PSU 3 p f := by
  let : Fintype A.range := Fintype.ofSurjective A.rangeRestrict A.rangeRestrict_surjective
  let ρ := A.range.subtype
  have hM : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2 :=
    (FiniteMoment.fourthMoment_surjective_hom A.rangeRestrict A.rangeRestrict_surjective
      (fun g : A.range => g.val.val)).symm.trans hm
  intro p f hp₂ h
  exact no_odd_psu_three_socle_of_odd_moment_two ρ Subtype.val_injective hM
    (by simpa only [Fintype.card_fin] using ho) (by simpa only [Fintype.card_fin] using hd) B hp₂ h

/-- The symmetric normalized sector excludes unitary rank one over
every odd field by its actual invariant tensor. -/
theorem no_odd_psu_three_in_normalized_sector_image
    (A : Γ →* Matrix.unitaryGroup (Fin d) ℂ) (ho : Odd d) (hd : 8 ≤ d)
    (hm : FiniteMoment.fourthMoment (fun g => (A g).val) = 3)
    (s : SourceData Γ (Fin d)) (hs : s.representation = matrixUnits A)
    (hSym : FiniteMoment.IsSymmetricForm s.form)
    (B : AlmostSimpleData (Image s ⧸ Subgroup.center (Image s))) :
    ∀ p f : ℕ, p ≠ 2 → ¬ LieModel B.simpleSubgroup .PSU 3 p f := by
  let : Nonempty (Fin d) := index_nonempty s
  let ρ := normalizedFormUnitary s
  have hM := image_fourthMoment s
  rw [hs] at hM
  have hM' : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3 := hM.trans hm
  have hlt : FiniteMoment.fourthMoment (fun g => (ρ g).val) < 4 := by rw [hM']; norm_num
  obtain ⟨T,hTS,hPres⟩ := normalized_symmetric_inverse_tensor s hSym hlt
  intro p f hp₂ h
  exact no_odd_psu_three_socle_of_odd_symmetric_moment_three ρ (normalizedFormUnitary_injective s)
    hM' (by simpa only [Fintype.card_fin] using ho) (by simpa only [Fintype.card_fin] using hd)
    T hTS hPres B hp₂ h

/-- Actual odd degree excludes every unitary rank-one socle in the
ordinary D3 image, in all defining characteristics. -/
theorem no_psu_three_in_ordinary_sector_image
    (A : Γ →* Matrix.unitaryGroup (Fin d) ℂ) (ho : Odd d) (hd : 5 ≤ d)
    (hm : FiniteMoment.fourthMoment (fun g => (A g).val) = 2)
    (B : AlmostSimpleData (A.range ⧸ Subgroup.center A.range)) :
    ∀ p f : ℕ, ¬ LieModel B.simpleSubgroup .PSU 3 p f := by
  intro p f h
  by_cases h₂ : p = 2
  · subst p
    let : Fintype A.range := Fintype.ofSurjective A.rangeRestrict A.rangeRestrict_surjective
    let ρ := A.range.subtype
    have hM : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2 :=
      (FiniteMoment.fourthMoment_surjective_hom A.rangeRestrict A.rangeRestrict_surjective
        (fun g : A.range => g.val.val)).symm.trans hm
    exact no_psu_three_socle_of_prime_to_degree_moment_two ρ Subtype.val_injective hM
      (by simpa only [Fintype.card_fin] using hd) B
      (by simpa only [Fintype.card_fin] using ho.not_two_dvd_nat) h
  · exact no_odd_psu_three_in_ordinary_sector_image A ho hd hm B p f h₂ h

/-- The actual symmetric normalized D3 image likewise excludes the
entire unitary rank-one family. -/
theorem no_psu_three_in_normalized_sector_image
    (A : Γ →* Matrix.unitaryGroup (Fin d) ℂ) (ho : Odd d) (hd : 9 ≤ d)
    (hm : FiniteMoment.fourthMoment (fun g => (A g).val) = 3)
    (s : SourceData Γ (Fin d)) (hs : s.representation = matrixUnits A)
    (hSym : FiniteMoment.IsSymmetricForm s.form)
    (B : AlmostSimpleData (Image s ⧸ Subgroup.center (Image s))) :
    ∀ p f : ℕ, ¬ LieModel B.simpleSubgroup .PSU 3 p f := by
  intro p f h
  by_cases h₂ : p = 2
  · subst p
    let : Nonempty (Fin d) := index_nonempty s
    let ρ := normalizedFormUnitary s
    have hM := image_fourthMoment s
    rw [hs] at hM
    have hM' : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3 := hM.trans hm
    have hlt : FiniteMoment.fourthMoment (fun g => (ρ g).val) < 4 := by rw [hM']; norm_num
    obtain ⟨T,_,hPres⟩ := normalized_symmetric_inverse_tensor s hSym hlt
    exact no_psu_three_socle_of_prime_to_degree_moment_three ρ (normalizedFormUnitary_injective s)
      hM' (by simpa only [Fintype.card_fin] using hd) T T.ne_zero hPres B
      (by simpa only [Fintype.card_fin] using ho.not_two_dvd_nat) h
  · exact no_odd_psu_three_in_normalized_sector_image A ho (by omega) hm s hs hSym B p f h₂ h

end
end AdditiveDichotomyRebuild.NativeDihedralSocleExtraction
