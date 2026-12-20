import AdditiveDichotomyRebuild.NativeDihedralOddAlternating
import AdditiveDichotomyRebuild.NativeDihedralPSUForm
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlternatingSignedDegrees

/-! The actual orthogonal normalization of the D3 local and paired
sectors excludes all alternating simple socles. -/
namespace AdditiveDichotomyRebuild.NativeDihedralSocleExtraction

open GateSemantics ProjectiveTower
open NativeUnaryBootstrapAssembly NativeBulkMultiplicityRigidity FiniteTowerPreparation
open NativeFiniteFourthMomentAlmostSimple NativeResidualAlmostSimple
open NativeMultiplicityMoments Representation SourceFormNormalization

noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- Transfer the orthogonal alternating exclusion to the normalized
fourth-moment image of an original finite sector. -/
theorem no_alternating_in_normalized_sector_image
    {Γ : Type} [Group Γ] [Fintype Γ] {d : ℕ}
    (A : Γ →* Matrix.unitaryGroup (Fin d) ℂ) (hOdd : Odd d)
    (hd : 32 ≤ d) (hm : FiniteMoment.fourthMoment (fun g => (A g).val) = 3)
    (s : SourceData Γ (Fin d)) (hs : s.representation = matrixUnits A)
    (hSym : FiniteMoment.IsSymmetricForm s.form)
    (B : AlmostSimpleData (Image s ⧸ Subgroup.center (Image s))) :
    ∀ m : ℕ, ¬ Nonempty (B.simpleSubgroup ≃* AltGroup m) := by
  let : Nonempty (Fin d) := ⟨⟨0,by omega⟩⟩
  let ρ := normalizedFormUnitary s
  have hM := image_fourthMoment s
  rw [hs] at hM
  have hM' : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3 := hM.trans hm
  have hlt : FiniteMoment.fourthMoment (fun g => (ρ g).val) < 4 := by rw [hM']; norm_num
  obtain ⟨T,hTS,hpT⟩ := normalized_symmetric_inverse_tensor s hSym hlt
  intro m h
  obtain ⟨e⟩ := h
  exact no_alternating_socle_of_moment_three_odd ρ (normalizedFormUnitary_injective s) hM'
    (by simpa only [Fintype.card_fin] using hOdd) (by simpa only [Fintype.card_fin] using hd)
    T hTS hpT B e

private theorem d3_alternating_large_dimension {n d : ℕ} (hn : 8 ≤ n) (hd : 2 ^ n ≤ 6 * d) :
    32 ≤ d := by
  have h : 256 ≤ 2 ^ n := by
    rw [show (256 : ℕ) = 2 ^ (8 : ℕ) by decide]
    exact Nat.pow_le_pow_right (by decide) hn
  omega

variable (G : GateLibrary) (hf : AllWidthsProjectivelyFinite G)
variable (hm : ¬ SatisfiesMonomialCondition G)

theorem preparedDihedralLocal_orthogonal_alternating_excluded
    (e : UnarySymmetryGroups.K (preparedLibrary G) ≃* D3Perm)
    {n : ℕ} (hn : 8 ≤ n) (he : Even n) (i : Fin 3) {d : ℕ}
    [Fintype (widthGroup (preparedLibrary G) n)]
    (A : widthGroup (preparedLibrary G) n →* Matrix.unitaryGroup (Fin d) ℂ)
    (E : Representation.Equiv (preparedDihedralLocalAction G hf hm e n i)
      (MultiplicityBellForms.representation A))
    (hM : FiniteMoment.fourthMoment (fun g => (A g).val) = 3)
    (s : SourceData (widthGroup (preparedLibrary G) n) (Fin d))
    (hs : s.representation = matrixUnits A) (hSym : FiniteMoment.IsSymmetricForm s.form)
    (B : AlmostSimpleData (Image s ⧸ Subgroup.center (Image s))) :
    ∀ m : ℕ, ¬ Nonempty (B.simpleSubgroup ≃* AltGroup m) := by
  obtain ⟨ho,hd⟩ := preparedDihedralLocal_odd_degree_bound G hf hm e (by omega) he i A E
  exact no_alternating_in_normalized_sector_image A ho (d3_alternating_large_dimension hn hd) hM s hs hSym B

theorem preparedDihedralPaired_orthogonal_alternating_excluded
    (e : UnarySymmetryGroups.K (preparedLibrary G) ≃* D3Perm)
    {k : ℕ} (hk : 8 ≤ k + k) (i : Fin 3) {d : ℕ}
    [Fintype (widthGroup (preparedLibrary G) (k + k))]
    (A : widthGroup (preparedLibrary G) (k + k) →* Matrix.unitaryGroup (Fin d) ℂ)
    (E : Representation.Equiv (preparedDihedralPairedAction G hf hm e k i)
      (MultiplicityBellForms.representation A))
    (hM : FiniteMoment.fourthMoment (fun g => (A g).val) = 3)
    (s : SourceData (widthGroup (preparedLibrary G) (k + k)) (Fin d))
    (hs : s.representation = matrixUnits A) (hSym : FiniteMoment.IsSymmetricForm s.form)
    (B : AlmostSimpleData (Image s ⧸ Subgroup.center (Image s))) :
    ∀ m : ℕ, ¬ Nonempty (B.simpleSubgroup ≃* AltGroup m) := by
  obtain ⟨ho,hd⟩ := preparedDihedralPaired_odd_degree_bound G hf hm e (by omega) i A E
  exact no_alternating_in_normalized_sector_image A ho (d3_alternating_large_dimension hk hd) hM s hs hSym B

end
end AdditiveDichotomyRebuild.NativeDihedralSocleExtraction
