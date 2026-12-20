import AdditiveDichotomyRebuild.NativeDihedralAlmostSimpleReducedClassification
import AdditiveDichotomyRebuild.NativeDihedralAlternatingForm
import AdditiveDichotomyRebuild.NativeDihedralLargePrimeSymplectic
import AdditiveDichotomyRebuild.NativeDihedralRankOneSocles
import AdditiveDichotomyRebuild.NativeDihedralUnitaryRankOne
import AdditiveDichotomyRebuild.NativeDihedralSymplecticSocles
import AdditiveDichotomyRebuild.NativeDihedralEvenLinear
import AdditiveDichotomyRebuild.NativeDihedralEvenLinearForm
import AdditiveDichotomyRebuild.NativeDihedralBinaryUnitaryClassified
import AdditiveDichotomyRebuild.NativeDihedralOddLinearHigher
import AdditiveDichotomyRebuild.NativeDihedralEvenSymplectic
import AdditiveDichotomyRebuild.NativeDihedralOddUnitaryHigher

/-! Incorporate the actual alternating, binary unitary and prime-field
symplectic socle results into the classification of the original dihedral sectors. -/
namespace AdditiveDichotomyRebuild.NativeDihedralSocleExtraction

open GateSemantics ProjectiveTower TensorSquareReduction
open NativeUnaryBootstrapAssembly NativeBulkMultiplicityRigidity FiniteTowerPreparation
open NativeFiniteFourthMomentAlmostSimple NativeResidualAlmostSimple
open NativeMultiplicityMoments Representation FiniteCharacterMultiplicity
open CFSG.Blueprint
open scoped TensorProduct

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {Γ M : Type} [Group Γ] [Fintype Γ] [AddCommGroup M] [Module ℂ M]

/-- Exclusions retained by either of the actual dihedral moment images. -/
structure DihedralSocleExclusions (S : Type) [Group S] : Prop where
  boundedFamilies : NoSuzukiSporadicTits S
  alternating : ∀ m : ℕ, ¬ Nonempty (S ≃* AltGroup m)
  rankOneLinear : ∀ p f, ¬ LieModel S .PSL 2 p f
  oddLinear : ∀ n p f, 3 ≤ n → p ≠ 2 → ¬ LieModel S .PSL n p f
  rankTwoUnitary : ∀ p f, ¬ LieModel S .PSU 3 p f
  evenLinear : ∀ m f, ¬ LieModel S .PSL m 2 f
  binaryUnitary : ∀ n, ¬ LieModel S .PSU n 2 1
  oddSymplectic : ∀ a p f, p ≠ 2 → ¬ LieModel S .PSp a p f
  evenSymplectic : ∀ a f, ¬ LieModel S .PSp a 2 f
  oddHigherUnitary : ∀ m p f, 2 ≤ m → p ≠ 2 → 5 ≤ p^f → ¬ LieModel S .PSU (m+2) p f

/-- The binary field projection remains available to existing users. -/
theorem DihedralSocleExclusions.binaryLinear {S : Type} [Group S]
    (h : DihedralSocleExclusions S) (m : ℕ) : ¬ LieModel S .PSL m 2 1 :=
  h.evenLinear m 1

theorem DihedralSocleExclusions.binarySymplectic {S : Type} [Group S]
    (h : DihedralSocleExclusions S) (a : ℕ) : ¬ LieModel S .PSp a 2 1 :=
  h.evenSymplectic a 1

/-- Remaining actual source images after the socle exclusions, with
each image expressed in the original sector's matrix coordinates. -/
def DihedralSectorAfterSocleExclusions (ρ : Representation ℂ Γ M) : Prop :=
  ∃ d : ℕ, 5 ≤ d ∧ ∃ A : Γ →* Matrix.unitaryGroup (Fin d) ℂ,
    Nonempty (Representation.Equiv ρ (MultiplicityBellForms.representation A)) ∧
    ((FiniteMoment.fourthMoment (fun g => (A g).val) = 2 ∧
      ∃ B : AlmostSimpleMomentImage A.range.subtype,
        DihedralSocleExclusions B.projectiveGroup.simpleSubgroup) ∨
    (FiniteMoment.fourthMoment (fun g => (A g).val) = 3 ∧
      ∃ s : SourceFormNormalization.SourceData Γ (Fin d), s.representation = matrixUnits A ∧
        FiniteMoment.IsSymmetricForm s.form ∧
        Set.range (fun a : SourceFormNormalization.Image s =>
          FiniteFormExtension.projectiveClass (SourceFormNormalization.imageRepresentation s a)) =
          Set.range (fun g : Γ => FiniteFormExtension.projectiveClass (matrixUnits A g)) ∧
        ∃ B : AlmostSimpleMomentImage (normalizedFormUnitary s),
          DihedralSocleExclusions B.projectiveGroup.simpleSubgroup))

private theorem ordinary_sector_psu_degree {d : ℕ}
    (A : Γ →* Matrix.unitaryGroup (Fin d) ℂ) (hd : 2^14 ≤ d)
    (hm : FiniteMoment.fourthMoment (fun g => (A g).val) = 2)
    (B : AlmostSimpleData (A.range ⧸ Subgroup.center A.range)) {n : ℕ}
    (h : LieModel B.simpleSubgroup .PSU n 2 1) :
    8 ≤ n ∧ 3 * (d : ℤ) = (2 : ℤ)^n - (-1 : ℤ)^n := by
  let : Fintype A.range := Fintype.ofSurjective A.rangeRestrict A.rangeRestrict_surjective
  let ρ := A.range.subtype
  have hM : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2 :=
    (FiniteMoment.fourthMoment_surjective_hom A.rangeRestrict A.rangeRestrict_surjective
      (fun g : A.range => g.val.val)).symm.trans hm
  have hn : 4 ≤ n := by
    obtain ⟨-, -, hn, hneq⟩ := h.admissible
    by_contra! hw
    exact hneq (Prod.ext (by omega) rfl)
  have h8 : 8 ≤ n := by
    by_contra! hh
    exact no_small_psu_two_socle_of_small_fourth_moment ρ (by rw [hM]; norm_num)
      (by simpa only [Fintype.card_fin] using hd) B (MulEquiv.refl _) hn (by omega) h
  exact ⟨h8, by
    simpa only [Fintype.card_fin] using psu_two_moment_two_exact_degree ρ Subtype.val_injective
      (by rw [Fintype.card_fin]; omega) hM B (MulEquiv.refl _) h8 h⟩

private theorem DihedralSectorAfterSocleExclusions.of_bound {F : Type} [Field F] [Finite F]
    (hF : Nat.card F = 4) (bound : ℝ) {ρ : Representation ℂ Γ M}
    (h : AlmostSimpleSectorOutsideSuzukiSporadicTits ρ) {w : ℕ} (hw : 10 ≤ w) (he : Even w)
    (hd : ∀ d (A : Γ →* Matrix.unitaryGroup (Fin d) ℂ),
      Representation.Equiv ρ (MultiplicityBellForms.representation A) →
      Odd d ∧ 2^14 ≤ d ∧
        (3*(d:ℤ) = (2:ℤ)^w-1 ∨ 3*(d:ℤ) = (2:ℤ)^(w-1)+1)) :
    DihedralSectorAlternatives F (NativeWeilFusionCapacity.projectivize ρ) ∅ bound
      (Module.finrank ℂ M : ℝ) ∨ DihedralSectorAfterSocleExclusions ρ := by
  obtain ⟨d, h₅, A, ⟨E⟩, hM⟩ := h
  have ⟨hOdd, hd₀, hD⟩ := hd d A E
  rcases hM with ⟨h₂, B, hB⟩ | ⟨h₃,s,hs,hSym,hclasses,B,hB⟩
  · by_cases hSp : ∃ a p : ℕ, (p = 3 ∨ p = 5) ∧
        LieModel B.projectiveGroup.simpleSubgroup .PSp a p 1
    · obtain ⟨a,p,hp,hmodel⟩ := hSp
      obtain ⟨_,_,hDegree⟩ := ordinary_dihedral_psp_small_field_degree A hd₀ h₂ B.projectiveGroup hp hmodel
      have hDim : Module.finrank ℂ M = d := by
        simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using E.toLinearEquiv.finrank_eq
      refine Or.inl (Or.inr (Or.inr (Or.inl ⟨a, ?_⟩)))
      rw [hDim]
      rcases hDegree with hPlus | hMinus
      · have hEq : 2 * (d : ℝ) = (3 : ℝ)^a + 1 := by exact_mod_cast hPlus
        exact Or.inr (by linarith)
      · have hEq : 2 * (d : ℝ) = (3 : ℝ)^a - 1 := by exact_mod_cast hMinus
        exact Or.inl (by linarith)
    · by_cases hU : ∃ n : ℕ, LieModel B.projectiveGroup.simpleSubgroup .PSU n 2 1
      · obtain ⟨n,hModel⟩ := hU
        obtain ⟨hn,hDegree⟩ := ordinary_sector_psu_degree A hd₀ h₂ B.projectiveGroup hModel
        exact Or.inl (ordinary_dihedral_unitary_alternative hF bound (by omega) hn A E h₂
          B.projectiveGroup hModel hDegree)
      · refine Or.inr ⟨d, h₅, A, ⟨E⟩, Or.inl ⟨h₂, B, ⟨hB,
          no_alternating_in_ordinary_sector_image A hOdd (by omega) h₂ B.projectiveGroup,
          no_psl_two_in_ordinary_sector_image A (by omega) h₂ B.projectiveGroup,
          (fun _ _ _ hn hp h => no_odd_linear_higher_in_ordinary_sector_image A (by omega)
            hOdd h₂ B.projectiveGroup hn hp h),
          no_psu_three_in_ordinary_sector_image A hOdd (by omega) h₂ B.projectiveGroup,
          (fun m f h => by
            by_cases hm : m = 2
            · subst m
              exact no_psl_two_in_ordinary_sector_image A (by omega) h₂ B.projectiveGroup 2 f h
            · have hn := h.admissible.2.2.1
              exact no_even_linear_higher_in_ordinary_dihedral_sector A hw (by omega)
                h₂ hD B.projectiveGroup (by omega) h),
          fun n hn => hU ⟨n,hn⟩,?_,
          (fun _ _ => no_even_psp_in_ordinary_sector_image A hd₀ hOdd (by omega : 7 ≤ w) hD h₂ B.projectiveGroup),
          (fun _ _ _ hn hp _ => no_odd_unitary_in_ordinary_sector_of_degree_ge_102 A (by omega) hOdd h₂
            B.projectiveGroup (by omega) hp)⟩⟩⟩
        intro a p f hp h
        rcases psp_odd_field_order_cases h.admissible.1 hp h.admissible.2.1 with ⟨rfl,hsmall⟩ | hlarge
        · exact hSp ⟨a,p,hsmall,h⟩
        · exact no_large_odd_field_psp_in_ordinary_sector_image A (by omega) h₂
            B.projectiveGroup hp hlarge h
  · refine Or.inr ⟨d, h₅, A, ⟨E⟩, Or.inr ⟨h₃,s,hs,hSym,hclasses,B,⟨hB,
      no_alternating_in_normalized_sector_image A hOdd (by omega) h₃ s hs hSym B.projectiveGroup,
      no_psl_two_in_normalized_sector_image A (by omega) h₃ s hs B.projectiveGroup,
      (fun _ _ _ hn hp h => no_odd_linear_higher_in_normalized_sector_image A (by omega) hOdd
        h₃ s hs hSym B.projectiveGroup hn hp h),
      no_psu_three_in_normalized_sector_image A hOdd (by omega) h₃ s hs hSym B.projectiveGroup,
      (fun m f h => by
        by_cases hm : m = 2
        · subst m
          exact no_psl_two_in_normalized_sector_image A (by omega) h₃ s hs B.projectiveGroup 2 f h
        · have hn := h.admissible.2.2.1
          exact no_even_linear_higher_in_normalized_dihedral_sector A hw (by omega) hOdd h₃
            s hs hSym hD B.projectiveGroup (by omega) h),
      no_psu_two_in_dihedral_normalized_form A s hs hSym h₃ hd₀ (by omega) hD B.projectiveGroup,
      ?_,(fun _ _ => no_even_psp_in_normalized_sector_image A hd₀ hOdd h₃ s hs hSym (by omega : 7 ≤ w) hD
        B.projectiveGroup),
      (fun _ _ _ hn hp hq => no_odd_unitary_higher_in_normalized_sector_image A (by omega) hOdd
        h₃ s hs hSym B.projectiveGroup hn hp hq)⟩⟩⟩
    intro a p f hp h
    rcases psp_odd_field_order_cases h.admissible.1 hp h.admissible.2.1 with ⟨rfl,hsmall⟩ | hlarge
    · exact no_psp_small_fields_in_dihedral_normalized_form A s hs hSym h₃ hd₀
        (by omega) he hD B.projectiveGroup hsmall h
    · exact no_large_odd_field_psp_in_normalized_sector_image A (by omega) h₃ s hs hSym
        B.projectiveGroup hp hlarge h

private theorem degree_ge_large {n d : ℕ} (hn : 6 * 2^14 ≤ n) (h : 2 ^ n ≤ 6 * d) :
    2^14 ≤ d := by
  have := n.lt_two_pow_self
  omega

variable (G : GateLibrary) (hf : AllWidthsProjectivelyFinite G)
variable (hm : ¬ SatisfiesMonomialCondition G)

private abbrev gaugeType (e : UnarySymmetryGroups.K (preparedLibrary G) ≃* D3Perm) (i : Fin 3) :=
  nativeDihedralGaugeType (preparedLibrary G) (preparedFinite G hf) (preparedNonmonomial G hm)
    (preparedLibrary_hasExactUnaryCharacters G) e i

/-- Local and paired classification of the actual D3 images after the
alternating, unitary and symplectic conclusions. -/
structure PreparedDihedralClassificationAfterSocleExclusions (F : Type) [Field F]
    (e : UnarySymmetryGroups.K (preparedLibrary G) ≃* D3Perm) (bound : ℝ) (cutoff : ℕ) : Prop where
  localAlternatives : ∀ n ≥ cutoff, n % 6 = 4 →
    letI : Finite (widthGroup (preparedLibrary G) n) := prepared_widthGroup_finite G hf n
    letI : Fintype (widthGroup (preparedLibrary G) n) := Fintype.ofFinite _
    ∀ i : Fin 3,
      DihedralSectorAfterSocleExclusions (preparedDihedralLocalAction G hf hm e n i) →
      DihedralSectorAlternatives F
        (NativeWeilFusionCapacity.projectivize (preparedDihedralLocalAction G hf hm e n i)) ∅ bound
        (Module.finrank ℂ (multiplicitySpace (gaugeType G hf hm e i) n) : ℝ)
  ambientAlternative : ∀ k ≥ cutoff, k % 6 = 4 →
    letI : Finite (widthGroup (preparedLibrary G) (k + k)) := prepared_widthGroup_finite G hf (k + k)
    letI : Fintype (widthGroup (preparedLibrary G) (k + k)) := Fintype.ofFinite _
    DihedralSectorAfterSocleExclusions (Γ := widthGroup (preparedLibrary G) (k + k))
      (M := dihedralPairedCarrier G hf hm e k 0) (preparedDihedralPairedAction G hf hm e k 0) →
    DihedralSectorAlternatives F
      (NativeWeilFusionCapacity.projectivize
       (M := dihedralPairedCarrier G hf hm e k 0) (preparedDihedralPairedAction G hf hm e k 0)) ∅ bound
      (Module.finrank ℂ (dihedralPairedCarrier G hf hm e k 0) : ℝ)

/-- Apply the remaining classification to the actual D3 sectors after
using the actual small-field symplectic alternatives and the remaining socle exclusions. -/
theorem no_native_dihedral_of_classification_after_socle_exclusions
    {F : Type} [Field F] [Finite F] [CharP F 2]
    (hp : ¬ SatisfiesProductCondition G)
    (hr : HomogeneousRayReflection.homogeneousRaySet G = ∅)
    (hF : Nat.card F = 4) (e : UnarySymmetryGroups.H G ≃* D3Perm) (bound : ℝ) (cutoff : ℕ)
    (hc : PreparedDihedralClassificationAfterSocleExclusions G hf hm F
      (preparedDihedralEquiv G e) bound cutoff) : False := by
  let q := preparedDihedralEquiv G e
  apply no_native_dihedral_of_remaining_classification G hf hm hp hr hF e bound (max cutoff (6 * 2^14))
  constructor
  · intro n hn hmod
    let : Finite (widthGroup (preparedLibrary G) n) := prepared_widthGroup_finite G hf n
    let : Fintype (widthGroup (preparedLibrary G) n) := Fintype.ofFinite _
    intro i h
    have he : Even n := ⟨n / 2, by omega⟩
    have hCase := DihedralSectorAfterSocleExclusions.of_bound hF bound h (w := n) (by omega) he (fun d A E => by
      obtain ⟨ho, hb⟩ := preparedDihedralLocal_odd_degree_bound G hf hm q (by omega) he i A E
      exact ⟨ho, degree_ge_large ((le_max_right _ _).trans hn) hb,
        preparedDihedralLocal_exact_degree G hf hm q (by omega) he i A E⟩)
    rcases hCase with hDegree | hRemaining
    · exact hDegree
    · exact hc.localAlternatives n ((le_max_left _ _).trans hn) hmod i hRemaining
  · intro k hk hmod
    let : Finite (widthGroup (preparedLibrary G) (k + k)) := prepared_widthGroup_finite G hf (k + k)
    let : Fintype (widthGroup (preparedLibrary G) (k + k)) := Fintype.ofFinite _
    intro h
    have hCase := DihedralSectorAfterSocleExclusions.of_bound hF bound h (w := k + k) (by omega) ⟨k,rfl⟩
      (fun d A E => by
        obtain ⟨ho, hb⟩ := preparedDihedralPaired_odd_degree_bound G hf hm q (by omega) 0 A E
        exact ⟨ho, degree_ge_large (by omega) hb,
          preparedDihedralPaired_exact_degree G hf hm q (by omega) 0 A E⟩)
    rcases hCase with hDegree | hRemaining
    · exact hDegree
    · exact hc.ambientAlternative k ((le_max_left _ _).trans hk) hmod hRemaining

end
end AdditiveDichotomyRebuild.NativeDihedralSocleExtraction
