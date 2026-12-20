import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimpleBinaryLinear

/-! Exclude the binary linear model for the actual ordinary dihedral
sector degrees. -/
namespace AdditiveDichotomyRebuild.NativeDihedralSocleExtraction

open NativeFiniteFourthMomentAlmostSimple NativeResidualAlmostSimple CFSG.Blueprint

noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem no_binary_linear_in_ordinary_dihedral_sector
    {Γ : Type} [Group Γ] [Fintype Γ] {d w m : ℕ}
    (A : Γ →* Matrix.unitaryGroup (Fin d) ℂ) (hw : 7 ≤ w) (hd : 2 ≤ d)
    (hm : FiniteMoment.fourthMoment (fun g => (A g).val) = 2)
    (hD : 3*(d:ℤ) = (2:ℤ)^w-1 ∨ 3*(d:ℤ) = (2:ℤ)^(w-1)+1)
    (B : AlmostSimpleData (A.range ⧸ Subgroup.center A.range))
    (h : LieModel B.simpleSubgroup .PSL m 2 1) : False := by
  let : Fintype A.range := Fintype.ofSurjective A.rangeRestrict A.rangeRestrict_surjective
  let ρ := A.range.subtype
  have hM : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2 :=
    (FiniteMoment.fourthMoment_surjective_hom A.rangeRestrict A.rangeRestrict_surjective
      (fun g : A.range => g.val.val)).symm.trans hm
  have hExclude {s : ℕ} (hs : 4 ≤ s) (hBound : d ≤ 2^(s+2)) (hPlus : 2^s+1 ∣ 3*(d+1)) :
      False := by
    apply no_binary_linear_socle_of_moment_two_degree_add_one ρ Subtype.val_injective hM B hs
    · simpa only [Fintype.card_fin] using hd
    · simpa only [Fintype.card_fin] using hBound
    · simpa only [Fintype.card_fin] using hPlus
    · exact h
  rcases hD with hD | hD
  · let s := w-1
    have hs : 4 ≤ s := by omega
    have hws : w = s+1 := by omega
    rw [hws,pow_succ] at hD
    have hEq : 3*((d:ℤ)+1) = 2*(2^s+1) := by linarith
    have hEqN : 3*(d+1) = 2*(2^s+1) := by exact_mod_cast hEq
    have hD₀ : 3*d+1 = 2^s*2 := by
      have he : 3*(d:ℤ)+1 = 2^s*2 := by linarith
      exact_mod_cast he
    have hsmall : d ≤ 2^s+2^s := by omega
    have hb : 2^s+2^s ≤ (2:ℕ)^(s+2) := by rw [pow_succ,pow_succ]; omega
    exact hExclude hs (hsmall.trans hb) (hEqN ▸ dvd_mul_left _ _)
  · let s := w-3
    have hs : 4 ≤ s := by omega
    have hws : w-1 = s+2 := by omega
    rw [hws,pow_succ,pow_succ] at hD
    have hEq : 3*((d:ℤ)+1) = 4*(2^s+1) := by linarith
    have hEqN : 3*(d+1) = 4*(2^s+1) := by exact_mod_cast hEq
    have hD₀ : 3*d = 2^s*2*2+1 := by exact_mod_cast hD
    have hb : d ≤ (2:ℕ)^(s+2) := by rw [pow_succ,pow_succ]; omega
    exact hExclude hs hb (hEqN ▸ dvd_mul_left _ _)

end
end AdditiveDichotomyRebuild.NativeDihedralSocleExtraction
