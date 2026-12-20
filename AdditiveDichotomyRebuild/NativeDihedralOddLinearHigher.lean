import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSLOddHigher
import AdditiveDichotomyRebuild.NativeDihedralPSUForm

/-! Higher odd linear socles in the literal ordinary and normalized
form-preserving dihedral images. -/
namespace AdditiveDichotomyRebuild.NativeDihedralSocleExtraction

open CFSG.Blueprint NativeFiniteFourthMomentAlmostSimple NativeResidualAlmostSimple
open NativeMultiplicityMoments SourceFormNormalization

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {Γ : Type} [Group Γ] [Fintype Γ] {d : ℕ}

/-- Exclusion in the actual ordinary odd-degree moment-two image. -/
theorem no_odd_linear_higher_in_ordinary_sector_image
    (A : Γ →* Matrix.unitaryGroup (Fin d) ℂ) (hd : 15 ≤ d) (ho : Odd d)
    (hm : FiniteMoment.fourthMoment (fun g => (A g).val) = 2)
    (B : AlmostSimpleData (A.range ⧸ Subgroup.center A.range))
    {n p f : ℕ} (hn : 3 ≤ n) (hp2 : p ≠ 2)
    (h : LieModel B.simpleSubgroup .PSL n p f) : False := by
  let : Fintype A.range := Fintype.ofSurjective A.rangeRestrict A.rangeRestrict_surjective
  let ρ := A.range.subtype
  have hM : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2 :=
    (FiniteMoment.fourthMoment_surjective_hom A.rangeRestrict A.rangeRestrict_surjective
      (fun g : A.range => g.val.val)).symm.trans hm
  exact no_odd_linear_higher_socle_of_odd_moment_two ρ Subtype.val_injective
    (by simpa only [Fintype.card_fin] using hd) (by simpa only [Fintype.card_fin] using ho)
    hM B hn hp2 h

/-- Exclusion in the normalized odd-degree moment-three image of the
original sector, using its actual symmetric tensor. -/
theorem no_odd_linear_higher_in_normalized_sector_image
    (A : Γ →* Matrix.unitaryGroup (Fin d) ℂ) (hd : 15 ≤ d) (ho : Odd d)
    (hm : FiniteMoment.fourthMoment (fun g => (A g).val) = 3)
    (s : SourceData Γ (Fin d)) (hs : s.representation = matrixUnits A)
    (hSym : FiniteMoment.IsSymmetricForm s.form)
    (B : AlmostSimpleData (Image s ⧸ Subgroup.center (Image s)))
    {n p f : ℕ} (hn : 3 ≤ n) (hp2 : p ≠ 2)
    (h : LieModel B.simpleSubgroup .PSL n p f) : False := by
  let : Nonempty (Fin d) := index_nonempty s
  let ρ := normalizedFormUnitary s
  have hM := image_fourthMoment s
  rw [hs] at hM
  have hM' : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3 := hM.trans hm
  have hlt : FiniteMoment.fourthMoment (fun g => (ρ g).val) < 4 := by rw [hM']; norm_num
  obtain ⟨T,_,hPres⟩ := normalized_symmetric_inverse_tensor s hSym hlt
  exact no_odd_linear_higher_socle_of_odd_moment_three ρ (normalizedFormUnitary_injective s)
    (by simpa only [Fintype.card_fin] using hd) (by simpa only [Fintype.card_fin] using ho)
    T T.ne_zero hPres hM' B hn hp2 h

end
end AdditiveDichotomyRebuild.NativeDihedralSocleExtraction
