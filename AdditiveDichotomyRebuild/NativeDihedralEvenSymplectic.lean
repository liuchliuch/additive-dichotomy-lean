import AdditiveDichotomyRebuild.NativeDihedralBinarySymplectic
import AdditiveDichotomyRebuild.NativeDihedralEvenExtensionSymplectic
import AdditiveDichotomyRebuild.NativeDihedralEvenRankTwoSymplectic

/-! Every even-field symplectic socle is excluded in the actual ordinary
and normalized dihedral sector images. -/
namespace AdditiveDichotomyRebuild.NativeDihedralSocleExtraction

open CFSG.Blueprint SourceFormNormalization NativeResidualAlmostSimple
open NativeMultiplicityMoments
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {Γ : Type} [Group Γ] [Fintype Γ] {d w : ℕ}

/-- Full characteristic-two symplectic exclusion for the literal
ordinary image. -/
theorem no_even_psp_in_ordinary_sector_image
    (A : Γ →* Matrix.unitaryGroup (Fin d) ℂ) (hd : 2^14 ≤ d) (hOdd : Odd d)
    (hw : 7 ≤ w) (hD : 3*(d:ℤ) = (2:ℤ)^w-1 ∨ 3*(d:ℤ) = (2:ℤ)^(w-1)+1)
    (hm : FiniteMoment.fourthMoment (fun g => (A g).val) = 2)
    (B : AlmostSimpleData (A.range ⧸ Subgroup.center A.range))
    {a f : ℕ} (h : LieModel B.simpleSubgroup .PSp a 2 f) : False := by
  have ha := h.admissible.2.2.1
  have hf := h.admissible.2.1
  by_cases hbinary : f=1
  · subst f
    exact no_binary_psp_in_ordinary_sector_image A hd hOdd hm B h
  by_cases hsmall : a=2
  · subst a
    exact no_four_even_psp_in_ordinary_sector_image A (by omega) hOdd hw hD hm B (by omega) h
  · exact no_even_extension_psp_in_ordinary_sector_image A (by omega) hOdd hw hD hm B
      (by omega) (by omega) h

/-- Full characteristic-two symplectic exclusion for the literal
normalized orthogonal image. -/
theorem no_even_psp_in_normalized_sector_image
    (A : Γ →* Matrix.unitaryGroup (Fin d) ℂ) (hd : 2^14 ≤ d) (hOdd : Odd d)
    (hm : FiniteMoment.fourthMoment (fun g => (A g).val) = 3)
    (s : SourceData Γ (Fin d)) (hs : s.representation = matrixUnits A)
    (hSym : FiniteMoment.IsSymmetricForm s.form)
    (hw : 7 ≤ w) (hD : 3*(d:ℤ) = (2:ℤ)^w-1 ∨ 3*(d:ℤ) = (2:ℤ)^(w-1)+1)
    (B : AlmostSimpleData (Image s ⧸ Subgroup.center (Image s)))
    {a f : ℕ} (h : LieModel B.simpleSubgroup .PSp a 2 f) : False := by
  have ha := h.admissible.2.2.1
  have hf := h.admissible.2.1
  by_cases hbinary : f=1
  · subst f
    exact no_binary_psp_in_normalized_sector_image A hd hm s hs hSym (by omega) hD B h
  by_cases hsmall : a=2
  · subst a
    exact no_four_even_psp_in_normalized_sector_image A (by omega) hOdd hm s hs hSym hw hD B
      (by omega) h
  · exact no_even_extension_psp_in_normalized_sector_image A (by omega) hOdd hm s hs hSym hw hD B
      (by omega) (by omega) h

end
end AdditiveDichotomyRebuild.NativeDihedralSocleExtraction
