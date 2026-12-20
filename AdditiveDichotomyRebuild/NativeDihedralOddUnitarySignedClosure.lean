import AdditiveDichotomyRebuild.NativeDihedralOddUnitaryThreeField
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSUOddHigherSignedSpectrum

/-! The signed field-three condition closes the remaining dyadic and dihedral degree residues. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple.PSUOddHigher

open CFSG.Blueprint NativeResidualAlmostSimple Matrix
open NativeExtraspecialOperatorBasis (Mat)

noncomputable section
set_option backward.isDefEq.respectTransparency false

private theorem odd_field_three_or_ge_five {p f : ℕ} (hp : p.Prime) (hp₂ : p≠2) (hf : 1≤f) :
    p^f=3 ∨ 5≤p^f := by
  have hp₃ : 3≤p := by have := hp.two_le; omega
  have hq : 3≤p^f := hp₃.trans (by simpa only [pow_one] using Nat.pow_le_pow_right hp.pos hf)
  have ho : Odd (p^f) := (hp.odd_of_ne_two hp₂).pow
  obtain ⟨k,hk⟩ := ho
  omega

/-- The original dyadic action admits no higher odd unitary socle in
either fourth moment, with either actual form sign. -/
theorem no_odd_higher_unitary_dyadic_both_moments
    {G : Type} {ι : Type*} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    {j : ℕ} (hj : 7≤j) (hd : Fintype.card ι=2^j)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {n p f : ℕ} (hn : 4≤n) (hp : p≠2)
    (h : LieModel A.simpleSubgroup .PSU n p f)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val)=2 ∨
      ∃ B : Mat ι, B≠0 ∧ (∀ g, (ρ g).val*B*(ρ g).val.transpose=B) ∧
        FiniteMoment.fourthMoment (fun g => (ρ g).val)=3) : False := by
  rcases hm with h₂ | ⟨B,hB0,hB,h₃⟩
  · exact no_odd_psu_higher_socle_of_large_dyadic_moment ρ hρ hj hd A hn hp h (Or.inl h₂)
  rcases odd_field_three_or_ge_five h.admissible.1 hp h.admissible.2.1 with hq | hq
  · by_cases he : n=4
    · have hd₀ : 102≤Fintype.card ι := by
        rw [hd]
        exact (by decide : 102≤(2:ℕ)^7).trans (Nat.pow_le_pow_right (by decide) hj)
      have hlt : FiniteMoment.fourthMoment (fun g => (ρ g).val) < 4 := by
        rw [h₃]
        norm_num
      exact no_psu_four_three_of_degree_ge_102 ρ hd₀ hlt A hq
        (by simpa only [he] using h)
    · obtain ⟨m,rfl⟩ : ∃ m : ℕ, n=m+2 := ⟨n-2,by omega⟩
      have hj₂ : (2 : ℕ) ≤ j := by omega
      have hm₃ : (3 : ℕ) ≤ m := by omega
      exact no_psu_field_three_of_dyadic_moment_three ρ hρ hj₂ hd B hB0 hB h₃ A
        hm₃ hp hq h
  · exact no_odd_psu_higher_socle_of_large_dyadic_moment ρ hρ hj hd A hn hp h
      (Or.inr ⟨hq,B,hB0,hB,h₃⟩)

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple.PSUOddHigher

namespace AdditiveDichotomyRebuild.NativeDihedralSocleExtraction

open CFSG.Blueprint NativeFiniteFourthMomentAlmostSimple.PSUOddHigher NativeResidualAlmostSimple
open NativeMultiplicityMoments SourceFormNormalization

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {Γ : Type} [Group Γ] [Fintype Γ] {d : ℕ}

/-- No higher odd unitary socle occurs in the actual symmetric dihedral
normalization at either physical degree residue. -/
theorem no_odd_unitary_in_normalized_dihedral_sector_of_degree_ge_102
    (A : Γ →* Matrix.unitaryGroup (Fin d) ℂ) (hd : 102≤d) (ho : Odd d)
    (hm : FiniteMoment.fourthMoment (fun g => (A g).val)=3)
    (s : SourceData Γ (Fin d)) (hs : s.representation=matrixUnits A)
    (hSym : FiniteMoment.IsSymmetricForm s.form)
    (B : AlmostSimpleData (Image s ⧸ Subgroup.center (Image s)))
    {n p f k : ℕ} (hn : 4≤n) (hp : p≠2)
    (h : LieModel B.simpleSubgroup .PSU n p f)
    (hsector : 3*d=2^k+1 ∨ 3*d+1=2^k) : False := by
  by_cases hq : 5≤p^f
  · obtain ⟨m,rfl⟩ : ∃ m : ℕ, n=m+2 := ⟨n-2,by omega⟩
    exact no_odd_unitary_higher_in_normalized_sector_image A (by omega) ho hm s hs hSym B
      (by omega) hp hq h
  have hp₃ : 3≤p := by have := h.admissible.1.two_le; omega
  have hq₀ : 3≤p^f := hp₃.trans
    (by simpa only [pow_one] using Nat.pow_le_pow_right h.admissible.1.pos h.admissible.2.1)
  have hOdd : Odd (p^f) := (h.admissible.1.odd_of_ne_two hp).pow
  obtain ⟨q,hqeq⟩ := hOdd
  have hq₃ : p^f=3 := by omega
  let : Nonempty (Fin d) := index_nonempty s
  let ρ := normalizedFormUnitary s
  have hM := image_fourthMoment s
  rw [hs] at hM
  have hM' : FiniteMoment.fourthMoment (fun g => (ρ g).val)=3 := hM.trans hm
  have hlt : FiniteMoment.fourthMoment (fun g => (ρ g).val)<4 := by rw [hM']; norm_num
  by_cases he : n=4
  · exact no_psu_four_three_of_degree_ge_102 ρ (by simpa only [Fintype.card_fin] using hd)
      hlt B hq₃ (by simpa only [he] using h)
  obtain ⟨m,rfl⟩ : ∃ m : ℕ, n=m+2 := ⟨n-2,by omega⟩
  obtain ⟨T,hT,hPres⟩ := normalized_symmetric_inverse_tensor s hSym hlt
  exact no_psu_field_three_symmetric_of_dihedral_degree ρ (normalizedFormUnitary_injective s)
    (by simpa only [Fintype.card_fin] using (show 3≤d by omega))
    (by simpa only [Fintype.card_fin] using ho)
    (by simpa only [Fintype.card_fin] using hsector) T T.ne_zero hPres hT hM'
    B (by omega) hp hq₃ h

end
end AdditiveDichotomyRebuild.NativeDihedralSocleExtraction
