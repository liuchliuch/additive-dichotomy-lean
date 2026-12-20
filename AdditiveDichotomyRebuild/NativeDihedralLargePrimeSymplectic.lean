import AdditiveDichotomyRebuild.NativeDihedralPSUForm
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSpPrimitiveExclusion

/-! Transfer the large odd-field symplectic exclusions to the literal
ordinary and normalized orthogonal dihedral images. -/
namespace AdditiveDichotomyRebuild.NativeDihedralSocleExtraction

open NativeFiniteFourthMomentAlmostSimple NativeResidualAlmostSimple
open NativeMultiplicityMoments CFSG.Blueprint SourceFormNormalization

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {Γ : Type} [Group Γ] [Fintype Γ] {d : ℕ}

/-- A symplectic simple socle over an odd field of size at least seven
cannot occur in the actual ordinary moment-two image. -/
theorem no_large_odd_field_psp_in_ordinary_sector_image
    (A : Γ →* Matrix.unitaryGroup (Fin d) ℂ) (hd : 2 ≤ d)
    (hm : FiniteMoment.fourthMoment (fun g => (A g).val) = 2)
    (B : AlmostSimpleData (A.range ⧸ Subgroup.center A.range))
    {a p f : ℕ} (hp2 : p ≠ 2) (h7 : 7 ≤ p^f)
    (h : LieModel B.simpleSubgroup .PSp a p f) : False := by
  let : Fintype A.range := Fintype.ofSurjective A.rangeRestrict A.rangeRestrict_surjective
  let ρ := A.range.subtype
  have hM : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2 :=
    (FiniteMoment.fourthMoment_surjective_hom A.rangeRestrict A.rangeRestrict_surjective
      (fun g : A.range => g.val.val)).symm.trans hm
  have hd₂ : 2 ≤ Fintype.card (Fin d) := by simpa only [Fintype.card_fin] using hd
  exact no_psp_odd_field_socle_of_moment_two ρ Subtype.val_injective hd₂ hM B
    (MulEquiv.refl _) h.admissible.2.2.1 h.admissible.1 hp2 h.admissible.2.1 h7 h

/-- The normalized orthogonal moment-three image carries the literal
invariant tensor needed for the same large odd-field exclusion. -/
theorem no_large_odd_field_psp_in_normalized_sector_image
    (A : Γ →* Matrix.unitaryGroup (Fin d) ℂ) (hd : 3 ≤ d)
    (hm : FiniteMoment.fourthMoment (fun g => (A g).val) = 3)
    (s : SourceData Γ (Fin d)) (hs : s.representation = matrixUnits A)
    (hSym : FiniteMoment.IsSymmetricForm s.form)
    (B : AlmostSimpleData (Image s ⧸ Subgroup.center (Image s)))
    {a p f : ℕ} (hp2 : p ≠ 2) (h7 : 7 ≤ p^f)
    (h : LieModel B.simpleSubgroup .PSp a p f) : False := by
  let : Nonempty (Fin d) := index_nonempty s
  let ρ := normalizedFormUnitary s
  have hM := image_fourthMoment s
  rw [hs] at hM
  have hM' : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3 := hM.trans hm
  have hlt : FiniteMoment.fourthMoment (fun g => (ρ g).val) < 4 := by rw [hM']; norm_num
  obtain ⟨T,_,hPres⟩ := normalized_symmetric_inverse_tensor s hSym hlt
  have hd₃ : 3 ≤ Fintype.card (Fin d) := by simpa only [Fintype.card_fin] using hd
  exact no_psp_odd_field_socle_of_moment_three ρ (normalizedFormUnitary_injective s) hd₃
    T T.ne_zero hPres hM' B (MulEquiv.refl _) h.admissible.2.2.1 h.admissible.1 hp2 h.admissible.2.1 h7 h

/-- The prime-field specialization for the ordinary sector. -/
theorem no_large_prime_psp_in_ordinary_sector_image
    (A : Γ →* Matrix.unitaryGroup (Fin d) ℂ) (hd : 2 ≤ d)
    (hm : FiniteMoment.fourthMoment (fun g => (A g).val) = 2)
    (B : AlmostSimpleData (A.range ⧸ Subgroup.center A.range))
    {a p : ℕ} (h7 : 7 ≤ p)
    (h : LieModel B.simpleSubgroup .PSp a p 1) : False :=
  no_large_odd_field_psp_in_ordinary_sector_image (f := 1) A hd hm B (by omega)
    (by simpa only [pow_one] using h7) h

/-- The prime-field specialization for the normalized sector. -/
theorem no_large_prime_psp_in_normalized_sector_image
    (A : Γ →* Matrix.unitaryGroup (Fin d) ℂ) (hd : 3 ≤ d)
    (hm : FiniteMoment.fourthMoment (fun g => (A g).val) = 3)
    (s : SourceData Γ (Fin d)) (hs : s.representation = matrixUnits A)
    (hSym : FiniteMoment.IsSymmetricForm s.form)
    (B : AlmostSimpleData (Image s ⧸ Subgroup.center (Image s)))
    {a p : ℕ} (h7 : 7 ≤ p)
    (h : LieModel B.simpleSubgroup .PSp a p 1) : False :=
  no_large_odd_field_psp_in_normalized_sector_image (f := 1) A hd hm s hs hSym B (by omega)
    (by simpa only [pow_one] using h7) h

end
end AdditiveDichotomyRebuild.NativeDihedralSocleExtraction
