import AdditiveDichotomyRebuild.NativeDihedralOddUnitaryHigher
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSUOddHigherActualSpectrum

/-! The exact field-three degree in the literal symmetric dihedral image. -/
namespace AdditiveDichotomyRebuild.NativeDihedralSocleExtraction

open CFSG.Blueprint NativeFiniteFourthMomentAlmostSimple.PSUOddHigher NativeResidualAlmostSimple
open NativeMultiplicityMoments SourceFormNormalization

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {Γ : Type} [Group Γ] [Fintype Γ] {d : ℕ}

theorem normalized_psu_field_three_degree
    (A : Γ →* Matrix.unitaryGroup (Fin d) ℂ) (hd : 3 ≤ d) (ho : Odd d)
    (hm : FiniteMoment.fourthMoment (fun g => (A g).val) = 3)
    (s : SourceData Γ (Fin d)) (hs : s.representation = matrixUnits A)
    (hSym : FiniteMoment.IsSymmetricForm s.form)
    (B : AlmostSimpleData (Image s ⧸ Subgroup.center (Image s)))
    {n p f : ℕ} (hn : 5 ≤ n) (hp : p≠2) (hq : p^f=3)
    (h : LieModel B.simpleSubgroup .PSU n p f) :
    (4 : ℤ)*(d : ℤ)=3^n-3*(-1)^n-2 := by
  let : Nonempty (Fin d) := index_nonempty s
  let ρ := normalizedFormUnitary s
  have hM := image_fourthMoment s
  rw [hs] at hM
  have hM' : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3 := hM.trans hm
  have hlt : FiniteMoment.fourthMoment (fun g => (ρ g).val) < 4 := by rw [hM']; norm_num
  obtain ⟨T,hT,hPres⟩ := normalized_symmetric_inverse_tensor s hSym hlt
  obtain ⟨m,rfl⟩ : ∃ m : ℕ, n=m+2 := ⟨n-2,by omega⟩
  have he := actual_psu_field_three_symmetric_degree ρ (normalizedFormUnitary_injective s)
    (by simpa only [Fintype.card_fin] using hd) T T.ne_zero hPres hT hM' B
    (by omega) hp hq h (Or.inl (by simpa only [Fintype.card_fin] using ho))
  simpa only [Fintype.card_fin] using he

/-- The field-three candidate of odd natural dimension clashes with the
actual odd unary-sector residue (3d=2^k+1). -/
theorem no_psu_field_three_in_normalized_odd_rank_unary_sector
    (A : Γ →* Matrix.unitaryGroup (Fin d) ℂ) (hd : 3 ≤ d) (ho : Odd d)
    (hm : FiniteMoment.fourthMoment (fun g => (A g).val) = 3)
    (s : SourceData Γ (Fin d)) (hs : s.representation = matrixUnits A)
    (hSym : FiniteMoment.IsSymmetricForm s.form)
    (B : AlmostSimpleData (Image s ⧸ Subgroup.center (Image s)))
    {n p f k : ℕ} (hn : 5 ≤ n) (hOdd : Odd n) (hp : p≠2) (hq : p^f=3)
    (h : LieModel B.simpleSubgroup .PSU n p f)
    (hsector : 3*d=2^k+1) : False := by
  have he := normalized_psu_field_three_degree A hd ho hm s hs hSym B hn hp hq h
  rw [hOdd.neg_one_pow] at he
  have hd' : (4 : ℤ)*(d : ℤ)=3^n+1 := by linarith
  exact field_three_weil_shaped_degree_not_odd_unary hn hOdd (by exact_mod_cast hd') hsector

end
end AdditiveDichotomyRebuild.NativeDihedralSocleExtraction
