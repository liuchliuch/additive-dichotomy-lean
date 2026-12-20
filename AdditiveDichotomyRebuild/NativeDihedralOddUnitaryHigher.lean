import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSUOddHigher
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSUFourThreeOrder
import AdditiveDichotomyRebuild.NativeDihedralPSUForm

/-! Higher odd unitary socles in the literal dihedral sector images. -/
namespace AdditiveDichotomyRebuild.NativeDihedralSocleExtraction

open CFSG.Blueprint NativeFiniteFourthMomentAlmostSimple.PSUOddHigher NativeResidualAlmostSimple
open NativeMultiplicityMoments SourceFormNormalization

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {Γ : Type} [Group Γ] [Fintype Γ] {d : ℕ}

theorem no_odd_unitary_higher_in_ordinary_sector_image
    (A : Γ →* Matrix.unitaryGroup (Fin d) ℂ) (hd : 2 ≤ d) (ho : Odd d)
    (hm : FiniteMoment.fourthMoment (fun g => (A g).val) = 2)
    (B : AlmostSimpleData (A.range ⧸ Subgroup.center A.range))
    {m p f : ℕ} (hn : 2 ≤ m) (hp2 : p ≠ 2) (hexc : (m+2,p^f) ≠ (4,3))
    (h : LieModel B.simpleSubgroup .PSU (m+2) p f) : False := by
  let : Fintype A.range := Fintype.ofSurjective A.rangeRestrict A.rangeRestrict_surjective
  let ρ := A.range.subtype
  have hM : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2 :=
    (FiniteMoment.fourthMoment_surjective_hom A.rangeRestrict A.rangeRestrict_surjective
      (fun g : A.range => g.val.val)).symm.trans hm
  exact no_odd_psu_higher_socle_of_moment_two ρ Subtype.val_injective
    (by simpa only [Fintype.card_fin] using hd) hM B hn hp2 hexc h
    (Or.inl (by simpa only [Fintype.card_fin] using ho))

theorem no_odd_unitary_higher_in_normalized_sector_image
    (A : Γ →* Matrix.unitaryGroup (Fin d) ℂ) (hd : 3 ≤ d) (ho : Odd d)
    (hm : FiniteMoment.fourthMoment (fun g => (A g).val) = 3)
    (s : SourceData Γ (Fin d)) (hs : s.representation = matrixUnits A)
    (hSym : FiniteMoment.IsSymmetricForm s.form)
    (B : AlmostSimpleData (Image s ⧸ Subgroup.center (Image s)))
    {m p f : ℕ} (hn : 2 ≤ m) (hp2 : p ≠ 2) (hq : 5 ≤ p^f)
    (h : LieModel B.simpleSubgroup .PSU (m+2) p f) : False := by
  let : Nonempty (Fin d) := index_nonempty s
  let ρ := normalizedFormUnitary s
  have hM := image_fourthMoment s
  rw [hs] at hM
  have hM' : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3 := hM.trans hm
  have hlt : FiniteMoment.fourthMoment (fun g => (ρ g).val) < 4 := by rw [hM']; norm_num
  obtain ⟨T,_,hPres⟩ := normalized_symmetric_inverse_tensor s hSym hlt
  exact no_odd_psu_higher_socle_of_moment_three ρ (normalizedFormUnitary_injective s)
    (by simpa only [Fintype.card_fin] using hd) T T.ne_zero hPres hM' B hn hp2 hq h
    (Or.inl (by simpa only [Fintype.card_fin] using ho))

/-- Including PSU(4,3), every odd higher unitary socle is excluded from
the actual ordinary dihedral sector once the degree is at least 102. -/
theorem no_odd_unitary_in_ordinary_sector_of_degree_ge_102
    (A : Γ →* Matrix.unitaryGroup (Fin d) ℂ) (hd : 102 ≤ d) (ho : Odd d)
    (hm : FiniteMoment.fourthMoment (fun g => (A g).val) = 2)
    (B : AlmostSimpleData (A.range ⧸ Subgroup.center A.range))
    {n p f : ℕ} (hn : 4 ≤ n) (hp2 : p ≠ 2)
    (h : LieModel B.simpleSubgroup .PSU n p f) : False := by
  by_cases hexc : (n,p^f) = (4,3)
  · have hn4 : n=4 := congrArg Prod.fst hexc
    have hq : p^f=3 := congrArg Prod.snd hexc
    let : Fintype A.range := Fintype.ofSurjective A.rangeRestrict A.rangeRestrict_surjective
    let ρ := A.range.subtype
    have hM : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2 :=
      (FiniteMoment.fourthMoment_surjective_hom A.rangeRestrict A.rangeRestrict_surjective
        (fun g : A.range => g.val.val)).symm.trans hm
    exact no_psu_four_three_of_degree_ge_102 ρ (by simpa only [Fintype.card_fin] using hd)
      (by rw [hM]; norm_num) B hq (by simpa only [hn4] using h)
  · obtain ⟨m,rfl⟩ : ∃ m : ℕ, n=m+2 := ⟨n-2,by omega⟩
    exact no_odd_unitary_higher_in_ordinary_sector_image A (by omega) ho hm B
      (by omega) hp2 hexc h

end
end AdditiveDichotomyRebuild.NativeDihedralSocleExtraction
