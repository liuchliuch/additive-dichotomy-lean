import AdditiveDichotomyRebuild.NativeParityAlmostSimpleBinaryLinear
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentBinaryLinearDyadicForm
import AdditiveDichotomyRebuild.NativeAlternatingSpinMomentExclusion
import AdditiveDichotomyRebuild.NativeDihedralRankOneSocles
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentPSUThreePrimeToDegree
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentPSUThreeEvenDyadic
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSUFormSpectrum
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSpDyadic
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSpPrimitiveExclusion

/-! The ordinary and Bell-normalized original parity sectors have their
actual Pauli system or a simple socle outside the excluded families. -/
namespace AdditiveDichotomyRebuild.NativePauliEvenToUnary

open GateSemantics ProjectiveTower NativeParityTranspositionTrace NativeParitySectorWireAction
open NativeExtraspecialOperatorBasis NativeClassTwoOperatorSystemRepresentatives
open NativeResidualAlmostSimple NativeDihedralSocleExtraction NativeFiniteFourthMomentAlmostSimple
open NativeMultiplicityMoments NativeParityOrthogonalGraph NativeParitySubdirect
open SourceFormNormalization (SourceData Image image_fourthMoment image_preserves_inverse_tensor)
open NativeBellCharacterBridge UnarySymmetryGroups UnaryCharacterExactification
open TensorSquareReduction HomogeneousRayReflection Filter CFSG.Blueprint
open CFSG.GH74.Uniqueness.SU.SU13.TA
open OneSitePauliAlgebra (pauliZ)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

def ParitySocleExclusions {L : Type} [Group L]
    (B : AlmostSimpleData (L ⧸ Subgroup.center L)) : Prop :=
  (∀ n : ℕ, ¬ Nonempty (B.simpleSubgroup ≃* AltGroup n)) ∧
  (∀ m : ℕ, ¬ LieModel B.simpleSubgroup .PSL m 2 1) ∧
  (∀ p f : ℕ, ¬ LieModel B.simpleSubgroup .PSL 2 p f) ∧
  (∀ n : ℕ, ¬ LieModel B.simpleSubgroup .PSU n 2 1) ∧
  (∀ p f : ℕ, ¬ LieModel B.simpleSubgroup .PSU 3 p f) ∧
  (∀ a p : ℕ, p ≠ 2 → ¬ LieModel B.simpleSubgroup .PSp a p 1)

private theorem psu_two_admissible_four_le {S : Type} [Group S] {n : ℕ}
    (h : LieModel S .PSU n 2 1) : 4 ≤ n := by
  obtain ⟨_, _, hn, hne⟩ := h.admissible
  by_contra! hlt
  exact hne (Prod.ext (by omega) rfl)

private theorem odd_prime_field_cases {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) :
    (p = 3 ∨ p = 5) ∨ 7 ≤ p := by
  by_cases h : 7 ≤ p
  · exact Or.inr h
  · interval_cases p <;> norm_num at *

private theorem parity_ordinary_socle_exclusions (G : GateLibrary) {d : ℕ} {e : Bit}
    [Fintype (widthGroup G (d+1))]
    (hP : ∀ g : widthGroup G (d+1), PreservesPhysicalParity (g.val.val : QubitMatrix (d+1)))
    (hd : 14 ≤ d) (hCut : (2 : ℕ)^78 ≤ (2 : ℕ)^d)
    (hm : FiniteMoment.fourthMoment (fun g => (paritySectorUnitary G (d+1) e hP g).val) = 2)
    (B : AlmostSimpleMomentImage (paritySectorUnitary G (d+1) e hP).range.subtype) :
    ParitySocleExclusions B.projectiveGroup := by
  let σ := paritySectorUnitary G (d+1) e hP
  let L := σ.range
  let : Fintype L := Fintype.ofSurjective σ.rangeRestrict σ.rangeRestrict_surjective
  have hc : (2 : ℕ)^78 ≤ Fintype.card (parityLabels (d+1) e) := by
    rwa [card_parityLabels]
  let : Nonempty (parityLabels (d+1) e) := Fintype.card_pos_iff.mp (by omega)
  let ρ := L.subtype
  have hρ : Function.Injective ρ := Subtype.val_injective
  have hM : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2 :=
    (paritySectorUnitary_range_fourthMoment (e := e) G hP).trans hm
  have hlt : FiniteMoment.fourthMoment (fun g => (ρ g).val) < 4 := by rw [hM]; norm_num
  have hcard := card_parityLabels d e
  have hlarge : 2^14 ≤ Fintype.card (parityLabels (d+1) e) := by
    rw [hcard]
    exact Nat.pow_le_pow_right (by decide) hd
  have h1024 := (by decide : 1024 ≤ 2^14).trans hlarge
  refine ⟨?_, (fun _ => no_binary_linear_in_actual_parity_sector G hP (by omega) hm B), ?_, ?_, ?_, ?_⟩
  · rintro n ⟨E⟩
    exact no_alternating_socle_of_large_moment_two ρ hρ hM hc B.projectiveGroup E
  · intro p f h
    exact no_psl_two_socle_of_small_fourth_moment ρ hρ hlt h1024 B.projectiveGroup h
  · intro n h
    exact no_psu_two_socle_of_moment_two ρ hρ hM (by omega) hcard B.projectiveGroup
      (MulEquiv.refl _) (psu_two_admissible_four_le h) h
  · intro p f h
    by_cases hp₂ : p = 2
    · subst p
      exact no_even_psu_three_socle_of_dyadic_moment_two ρ hρ hM (by omega) hcard B.projectiveGroup h
    · exact no_odd_psu_three_socle_of_dyadic_moment_two ρ hρ hM (by omega) hcard B.projectiveGroup hp₂ h
  · intro a p hp h
    rcases odd_prime_field_cases h.admissible.1 hp with hsmall | hbig
    · exact no_psp_small_field_dyadic_socle ρ hρ (by omega) hcard B.projectiveGroup
        (MulEquiv.refl _) h.admissible.2.2.1 hsmall h (Or.inl hM)
    · exact no_psp_large_odd_prime_field_socle_of_moment_two ρ hρ ((by decide : 2 ≤ 1024).trans h1024) hM
        B.projectiveGroup (MulEquiv.refl _) h.admissible.2.2.1 h.admissible.1 hbig h

private theorem parity_normalized_socle_exclusions (G : GateLibrary) {d : ℕ} {e : Bit}
    [Fintype (widthGroup G (d+1))]
    (hP : ∀ g : widthGroup G (d+1), PreservesPhysicalParity (g.val.val : QubitMatrix (d+1)))
    (hd : 14 ≤ d) (hCut : (2 : ℕ)^78 ≤ (2 : ℕ)^d)
    (hm : FiniteMoment.fourthMoment (fun g => (paritySectorUnitary G (d+1) e hP g).val) = 3)
    (s : SourceData (widthGroup G (d+1)) (parityLabels (d+1) e))
    (hs : s.representation = matrixUnits (paritySectorUnitary G (d+1) e hP))
    (hn : FiniteMoment.IsNondegenerateForm s.form)
    (B : AlmostSimpleMomentImage (normalizedFormUnitary s)) :
    ParitySocleExclusions B.projectiveGroup := by
  let ρ := normalizedFormUnitary s
  have hρ := normalizedFormUnitary_injective s
  have hc : (2 : ℕ)^78 ≤ Fintype.card (parityLabels (d+1) e) := by
    rwa [card_parityLabels]
  let : Nonempty (parityLabels (d+1) e) := Fintype.card_pos_iff.mp (by omega)
  have hM₀ := image_fourthMoment s
  rw [hs] at hM₀
  have hM : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3 := hM₀.trans hm
  have hU : IsUnit s.form := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hn)
  let U := hU.unit
  have hT : ∀ g : Image s, (ρ g).val * (↑U⁻¹ : Mat (parityLabels (d+1) e)) *
      (ρ g).val.transpose = ↑U⁻¹ := image_preserves_inverse_tensor s U hU.unit_spec
  let T : MatUnit (parityLabels (d+1) e) := U⁻¹
  have hlt : FiniteMoment.fourthMoment (fun g => (ρ g).val) < 4 := by rw [hM]; norm_num
  have hcard := card_parityLabels d e
  have hlarge : 2^14 ≤ Fintype.card (parityLabels (d+1) e) := by
    rw [hcard]
    exact Nat.pow_le_pow_right (by decide) hd
  have h1024 := (by decide : 1024 ≤ 2^14).trans hlarge
  have hd3 : 3 ≤ Fintype.card (parityLabels (d+1) e) := (by decide : 3 ≤ 1024).trans h1024
  refine ⟨?_, (fun _ => no_binary_linear_socle_of_dyadic_moment_three ρ hρ _ T.ne_zero
    hT hM B.projectiveGroup (by omega) hcard), ?_, ?_, ?_, ?_⟩
  · rintro n ⟨E⟩
    exact no_alternating_socle_of_large_moment_three_of_tensor ρ hρ hM hc
      T T.ne_zero hT B.projectiveGroup E
  · intro p f h
    exact no_psl_two_socle_of_small_fourth_moment ρ hρ hlt h1024 B.projectiveGroup h
  · intro n h
    have h4 : 4 ∣ Fintype.card (parityLabels (d+1) e) := by
      rw [hcard]
      exact pow_dvd_pow (2:ℕ) (show 2 ≤ d by omega)
    exact no_psu_two_socle_of_moment_three_large_degree ρ hρ hlarge h4
      T T.ne_zero hT hM B.projectiveGroup (MulEquiv.refl _) (psu_two_admissible_four_le h) h
  · intro p f h
    by_cases hp₂ : p = 2
    · subst p
      exact no_even_psu_three_socle_of_dyadic_moment_three ρ hρ hM (by omega) hcard
        T T.ne_zero hT B.projectiveGroup h
    · exact no_odd_psu_three_socle_of_dyadic_moment_three ρ hρ hM (by omega) hcard
        T T.ne_zero hT B.projectiveGroup hp₂ h
  · intro a p hp h
    rcases odd_prime_field_cases h.admissible.1 hp with hsmall | hbig
    · exact no_psp_small_field_dyadic_socle ρ hρ (by omega) hcard B.projectiveGroup
        (MulEquiv.refl _) h.admissible.2.2.1 hsmall h (Or.inr ⟨T, T.ne_zero, hT, hM⟩)
    · exact no_psp_large_odd_prime_field_socle_of_moment_three ρ hρ hd3 T T.ne_zero hT hM
        B.projectiveGroup (MulEquiv.refl _) h.admissible.2.2.1 h.admissible.1 hbig h

/-- For all large original even widths, the non-Pauli side is an actual
projective socle with the actual finite fourth-moment exclusions. -/
theorem eventually_one_axis_actual_paulis_or_remaining_socle (G : GateLibrary)
    (hf : AllWidthsProjectivelyFinite G) (hp : ¬ SatisfiesProductCondition G)
    (hm : ¬ SatisfiesMonomialCondition G) (hexact : HasExactUnaryCharacters G)
    (hno : homogeneousRaySet G = ∅)
    (hG : ∀ g : Fin G.size, Commute (G.matrix g) (tensorPower pauliZ (G.arity g)))
    (hAxis : ∀ a ∈ H G, a = 1 ∨ a = projectivize (ofFrame physicalZFrame)) :
    ∀ᶠ d in atTop, Even (d+1) → ∀ [Fintype (widthGroup G (d+1))] (e : Bit),
      let hP := widthGroup_preservesPhysicalParity_of_totalZ G hG (d+1)
      let u := parityWidthRepresentation G (d+1) e hP
      let A := paritySectorUnitary G (d+1) e hP
      ((¬ Nonempty (NativeBellForm G)) →
        HasLiteralPauliSystem d u ∨ ∃ B : AlmostSimpleMomentImage A.range.subtype,
          ParitySocleExclusions B.projectiveGroup) ∧
      (Nonempty (NativeBellForm G) →
        HasLiteralPauliSystem d u ∨
          ∃ s : SourceData (widthGroup G (d+1)) (parityLabels (d+1) e),
            s.representation = u ∧ FiniteMoment.IsNondegenerateForm s.form ∧
            (FiniteMoment.IsSymmetricForm s.form ∨ FiniteMoment.IsSkewSymmetricForm s.form) ∧
            sectorImage u = sectorImage (matrixUnitHom (normalizedFormUnitary s)) ∧
            ∃ B : AlmostSimpleMomentImage (normalizedFormUnitary s),
              ParitySocleExclusions B.projectiveGroup) := by
  obtain ⟨K, hK⟩ := eventually_atTop.mp
    (eventually_one_axis_sector_moments_by_nativeBell G hf hp hm hexact hno hG hAxis)
  filter_upwards [eventually_one_axis_actual_paulis_or_almostSimple G hf hp hm hexact hno hG hAxis,
    eventually_ge_atTop (max K 78)] with d hCases hd he _ e
  dsimp only
  let hP := widthGroup_preservesPhysicalParity_of_totalZ G hG (d+1)
  have h₁₄ : 14 ≤ d := by omega
  have hCut : (2 : ℕ)^78 ≤ (2 : ℕ)^d := Nat.pow_le_pow_right (by decide) (by omega)
  have hcard : 3 ≤ Fintype.card (parityLabels (d+1) e) := by
    rw [card_parityLabels]
    exact (by decide : 3 ≤ 2^5).trans (Nat.pow_le_pow_right (by decide) (h₁₄.trans' (by decide : 5 ≤ 14)))
  have hMoment := hK (d+1) (by omega) he e hP hcard
  have h := hCases he e
  refine ⟨fun hb => ?_, fun hb => ?_⟩
  · rcases h.1 hb with hPau | hB
    · exact Or.inl hPau
    · obtain ⟨B⟩ := hB
      exact Or.inr ⟨B, parity_ordinary_socle_exclusions G hP h₁₄ hCut (hMoment.1 hb) B⟩
  · rcases h.2 hb with hPau | ⟨s, hs, hn, ht, hproj, ⟨B⟩⟩
    · exact Or.inl hPau
    · have hu : matrixUnits (paritySectorUnitary G (d+1) e hP) =
          parityWidthRepresentation G (d+1) e hP := by
        ext g : 1
        exact paritySectorUnitary_toUnits G hP g
      exact Or.inr ⟨s, hs, hn, ht, hproj, B,
        parity_normalized_socle_exclusions G hP h₁₄ hCut (hMoment.2 hb).1 s (hs.trans hu.symm) hn B⟩

end
end AdditiveDichotomyRebuild.NativePauliEvenToUnary
