import AdditiveDichotomyRebuild.NativeDihedralAlmostSimpleFamilyExclusions
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimpleOddAlternating

/-! Apply the alternating-socle exclusion to the original local and
paired dihedral moment-two images. -/
namespace AdditiveDichotomyRebuild.NativeDihedralSocleExtraction

open GateSemantics ProjectiveTower
open NativeUnaryBootstrapAssembly NativeBulkMultiplicityRigidity FiniteTowerPreparation
open NativeFiniteFourthMomentAlmostSimple NativeResidualAlmostSimple Representation

noncomputable section
set_option backward.isDefEq.respectTransparency false

private theorem degree_ge_32_of_width_ge_eight {n d : ℕ}
    (hn : 8 ≤ n) (hd : 2 ^ n ≤ 6 * d) : 32 ≤ d := by
  have h : 256 ≤ 2 ^ n := by
    rw [show (256 : ℕ) = 2 ^ (8 : ℕ) by decide]
    exact Nat.pow_le_pow_right (by decide) hn
  omega

/-- The exclusion for the literal faithful range of an ordinary
dihedral action. -/
theorem no_alternating_in_ordinary_sector_image
    {Γ : Type} [Group Γ] [Fintype Γ] {d : ℕ}
    (A : Γ →* Matrix.unitaryGroup (Fin d) ℂ) (hOdd : Odd d)
    (hd : 32 ≤ d) (hm : FiniteMoment.fourthMoment (fun g => (A g).val) = 2)
    (B : AlmostSimpleData (A.range ⧸ Subgroup.center A.range)) :
    ∀ m : ℕ, ¬ Nonempty (B.simpleSubgroup ≃* AltGroup m) := by
  let : Fintype A.range := Fintype.ofSurjective A.rangeRestrict A.rangeRestrict_surjective
  let : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  let ρ := A.range.subtype
  have hM : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2 :=
    (FiniteMoment.fourthMoment_surjective_hom A.rangeRestrict A.rangeRestrict_surjective
      (fun g : A.range => g.val.val)).symm.trans hm
  intro m h
  obtain ⟨e⟩ := h
  exact no_alternating_socle_of_moment_two_odd ρ Subtype.val_injective hM
    (by simpa only [Fintype.card_fin] using hOdd)
    (by simpa only [Fintype.card_fin] using hd) B e

variable (G : GateLibrary) (hf : AllWidthsProjectivelyFinite G)
variable (hm : ¬ SatisfiesMonomialCondition G)

theorem preparedDihedralLocal_ordinary_alternating_excluded
    (e : UnarySymmetryGroups.K (preparedLibrary G) ≃* D3Perm)
    {n : ℕ} (hn : 8 ≤ n) (he : Even n) (i : Fin 3) {d : ℕ}
    [Fintype (widthGroup (preparedLibrary G) n)]
    (A : widthGroup (preparedLibrary G) n →* Matrix.unitaryGroup (Fin d) ℂ)
    (E : Representation.Equiv (preparedDihedralLocalAction G hf hm e n i)
      (MultiplicityBellForms.representation A))
    (hM : FiniteMoment.fourthMoment (fun g => (A g).val) = 2)
    (B : AlmostSimpleData (A.range ⧸ Subgroup.center A.range)) :
    ∀ m : ℕ, ¬ Nonempty (B.simpleSubgroup ≃* AltGroup m) := by
  obtain ⟨hOdd,hdegree⟩ := preparedDihedralLocal_odd_degree_bound G hf hm e (by omega) he i A E
  exact no_alternating_in_ordinary_sector_image A hOdd (degree_ge_32_of_width_ge_eight hn hdegree) hM B

theorem preparedDihedralPaired_ordinary_alternating_excluded
    (e : UnarySymmetryGroups.K (preparedLibrary G) ≃* D3Perm)
    {k : ℕ} (hk : 8 ≤ k + k) (i : Fin 3) {d : ℕ}
    [Fintype (widthGroup (preparedLibrary G) (k + k))]
    (A : widthGroup (preparedLibrary G) (k + k) →* Matrix.unitaryGroup (Fin d) ℂ)
    (E : Representation.Equiv (preparedDihedralPairedAction G hf hm e k i)
      (MultiplicityBellForms.representation A))
    (hM : FiniteMoment.fourthMoment (fun g => (A g).val) = 2)
    (B : AlmostSimpleData (A.range ⧸ Subgroup.center A.range)) :
    ∀ m : ℕ, ¬ Nonempty (B.simpleSubgroup ≃* AltGroup m) := by
  obtain ⟨hOdd,hdegree⟩ := preparedDihedralPaired_odd_degree_bound G hf hm e (by omega) i A E
  exact no_alternating_in_ordinary_sector_image A hOdd (degree_ge_32_of_width_ge_eight hk hdegree) hM B

end
end AdditiveDichotomyRebuild.NativeDihedralSocleExtraction
