import AdditiveDichotomyRebuild.NativeDihedralAlmostSimpleObstruction
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimpleOddPSL2

/-! The exact dihedral degrees put both physical widths above the
uniform odd-PSL₂ cutoff. The exclusion transfers to both literal moment
images, including the normalized form-preserving image. -/
namespace AdditiveDichotomyRebuild.NativeDihedralSocleExtraction

open GateSemantics ProjectiveTower TensorSquareReduction
open NativeUnaryBootstrapAssembly NativeBulkMultiplicityRigidity FiniteTowerPreparation
open FiniteCharacterMultiplicity Representation
open NativeFiniteFourthMomentAlmostSimple NativeResidualAlmostSimple
open NativeMultiplicityMoments
open CFSG.Blueprint

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable (G : GateLibrary) (hf : AllWidthsProjectivelyFinite G)
variable (hm : ¬ SatisfiesMonomialCondition G)

/-- The exact even-width degree exceeds the uniform bound needed
for the odd-field rank-one exclusion in each local sector. -/
theorem preparedDihedralLocal_coordinates_ge_1024
    (e : UnarySymmetryGroups.K (preparedLibrary G) ≃* D3Perm)
    {n : ℕ} (hn : 13 ≤ n) (he : Even n) (i : Fin 3) {d : ℕ}
    (A : widthGroup (preparedLibrary G) n →* Matrix.unitaryGroup (Fin d) ℂ)
    (E : Representation.Equiv (preparedDihedralLocalAction G hf hm e n i)
      (MultiplicityBellForms.representation A)) :
    1024 ≤ d := by
  let G' := preparedLibrary G
  let hf' := preparedFinite G hf
  let hm' := preparedNonmonomial G hm
  let he' := preparedLibrary_hasExactUnaryCharacters G
  let τ := nativeDihedralGaugeType G' hf' hm' he' e i
  have hh : Module.finrank ℂ (multiplicitySpace τ n) = d := by
    simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using E.toLinearEquiv.finrank_eq
  have hdim := nativeDihedralMultiplicityDegree_real G' hf' hm' he' e (by omega) he i
  change (Module.finrank ℂ (multiplicitySpace τ n) : ℝ) = _ at hdim
  rw [hh] at hdim
  have hpow : (8192 : ℝ) ≤ (2 : ℝ) ^ n := by
    rw [show (8192 : ℝ) = 2 ^ (13 : ℕ) by norm_num]
    exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn
  have hd : (1024 : ℝ) ≤ (d : ℝ) := by
    cases hi : decide (i = 2) <;>
      simp only [hi, dihedralDegree, Bool.false_eq_true, ite_false, ite_true] at hdim <;>
      linarith
  exact_mod_cast hd

/-- The same cutoff holds for the actual paired action at width k+k. -/
theorem preparedDihedralPaired_coordinates_ge_1024
    (e : UnarySymmetryGroups.K (preparedLibrary G) ≃* D3Perm)
    {k : ℕ} (hk : 13 ≤ k + k) (i : Fin 3) {d : ℕ}
    (A : widthGroup (preparedLibrary G) (k + k) →* Matrix.unitaryGroup (Fin d) ℂ)
    (E : Representation.Equiv (preparedDihedralPairedAction G hf hm e k i)
      (MultiplicityBellForms.representation A)) :
    1024 ≤ d := by
  let τ := nativeDihedralGaugeType (preparedLibrary G) (preparedFinite G hf)
    (preparedNonmonomial G hm) (preparedLibrary_hasExactUnaryCharacters G) e i
  let T := pairedMultiplicityEquiv (preparedLibrary G) (preparedFinite G hf)
    (preparedNonmonomial G hm) (preparedLibrary_hasExactUnaryCharacters G) τ k
  exact preparedDihedralLocal_coordinates_ge_1024 G hf hm e hk ⟨k, rfl⟩ i A (T.symm.trans E)

section Images

variable {Γ : Type} [Group Γ] [Fintype Γ] {d : ℕ}

/-- Apply the family exclusion to the faithful ordinary image of the
actual moment-two sector. -/
theorem no_odd_psl_two_in_ordinary_sector_image
    (A : Γ →* Matrix.unitaryGroup (Fin d) ℂ) (hd : 1024 ≤ d)
    (hm : FiniteMoment.fourthMoment (fun g => (A g).val) = 2)
    (B : AlmostSimpleData (A.range ⧸ Subgroup.center A.range))
    {p f : ℕ} (hp : p.Prime) (hp₂ : p ≠ 2)
    (h : LieModel B.simpleSubgroup .PSL 2 p f) : False := by
  let : Fintype A.range := Fintype.ofSurjective A.rangeRestrict A.rangeRestrict_surjective
  have hM : FiniteMoment.fourthMoment (fun g : A.range => g.val.val) = 2 :=
    (FiniteMoment.fourthMoment_surjective_hom A.rangeRestrict A.rangeRestrict_surjective
      (fun g : A.range => g.val.val)).symm.trans hm
  apply no_psl_two_odd_socle_of_small_fourth_moment A.range.subtype Subtype.val_injective
    ?_ (by simpa only [Fintype.card_fin] using hd) B (MulEquiv.refl _) hp hp₂ h
  rw [show FiniteMoment.fourthMoment (fun g => (A.range.subtype g).val) = 2 from hM]
  norm_num

/-- In the form branch the faithful normalized image has the same
source moment. The same family exclusion applies to its actual socle. -/
theorem no_odd_psl_two_in_normalized_sector_image
    (A : Γ →* Matrix.unitaryGroup (Fin d) ℂ) (hd : 1024 ≤ d)
    (hm : FiniteMoment.fourthMoment (fun g => (A g).val) = 3)
    (s : SourceFormNormalization.SourceData Γ (Fin d)) (hs : s.representation = matrixUnits A)
    (B : AlmostSimpleData (SourceFormNormalization.Image s ⧸
      Subgroup.center (SourceFormNormalization.Image s)))
    {p f : ℕ} (hp : p.Prime) (hp₂ : p ≠ 2)
    (h : LieModel B.simpleSubgroup .PSL 2 p f) : False := by
  let ρ := normalizedFormUnitary s
  have hM := SourceFormNormalization.image_fourthMoment s
  rw [hs] at hM
  have hM' : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3 :=
    hM.trans hm
  apply no_psl_two_odd_socle_of_small_fourth_moment ρ (normalizedFormUnitary_injective s)
    ?_ (by simpa only [Fintype.card_fin] using hd) B (MulEquiv.refl _) hp hp₂ h
  rw [hM']
  norm_num

end Images

end

end AdditiveDichotomyRebuild.NativeDihedralSocleExtraction
