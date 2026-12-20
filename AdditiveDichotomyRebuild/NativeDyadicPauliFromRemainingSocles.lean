import AdditiveDichotomyRebuild.NativeDyadicSocleExclusions
import AdditiveDichotomyRebuild.NativeDyadicActualMomentAlternatives
import AdditiveDichotomyRebuild.NativeFiniteLocalMomentReduction
import AdditiveDichotomyRebuild.NativeFiniteLocalMomentWireAlternating

/-! A single exclusion on the remaining faithful dyadic socles suffices
for all original ordinary and form-normalized dyadic images. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open GateSemantics NativeExtraspecialOperatorBasis
open NativeResidualAlmostSimple NativeDihedralSocleExtraction NativeParitySubdirect
open NativeParityOrthogonalGraph (sectorImage)
open NativeClassTwoOperatorSystemRepresentatives (matrixUnitHom)
open NativeMultiplicityMoments
open SourceFormNormalization hiding Mat MatUnit
open NativeFiniteLocalMomentDegreesWithPairing NativeDyadicMomentDegrees

noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- Only the complex fourth-moment families surviving the proved dyadic
exclusions are an input here. The actual faithful matrix images and
their represented almost-simple groups are retained. -/
def DyadicRemainingSoclesExcluded (cutoff : ℕ) : Prop :=
  ∀ {G ι : Type} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]
    (ρ : G →* Matrix.unitaryGroup ι ℂ), Function.Injective ρ →
      ∀ {j : ℕ}, cutoff ≤ j → Fintype.card ι = 2^j →
      BigWireAlternating (sectorImage (matrixUnitHom ρ)) →
      (FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2 ∨
        ∃ T : Mat ι, T ≠ 0 ∧ (∀ g, (ρ g).val*T*(ρ g).val.transpose = T) ∧
          FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3) →
      ∀ A : AlmostSimpleMomentImage ρ,
        DyadicSocleExclusions A.projectiveGroup.simpleSubgroup → False

/-- The numerical almost-simple classification already excludes every
dyadic degree. No representation-type matching is needed here. -/
theorem DyadicRemainingSoclesExcluded.of_local_moment_classification {cutoff : ℕ}
    (C : LocalAlmostSimpleMomentClassificationAbove cutoff) :
    DyadicRemainingSoclesExcluded (max cutoff 4) := by
  intro G ι _ _ _ _ ρ hρ j hj hd hAlt hm A _
  have hcut : cutoff ≤ Fintype.card ι := by
    rw [hd]
    exact ((le_max_left _ _).trans hj).trans (Nat.lt_two_pow_self (n := j)).le
  have h4 : 4 ≤ j := (le_max_right _ _).trans hj
  rcases hm with hm | ⟨T,hT,hPr,hm⟩
  · have h := C.unitary ρ hρ hcut hAlt hm A
    rw [hd] at h
    exact no_nonextraspecial_degree .unitary h4 h
  · have h := C.form ρ hρ hcut hAlt hm T hT hPr A
    rw [hd] at h
    exact h.elim (no_nonextraspecial_degree .orthogonal h4) (no_nonextraspecial_degree .symplectic h4)

/-- A width beyond these fixed bounds applies all unbounded and bounded
socle exclusions, with no lookup in the physical group. -/
def dyadicSocleCutoff (cutoff : ℕ) : ℕ :=
  max wireAlternatingCutoff
    (max (max cutoff 78) (max (4*sporadicProjectiveOrderBound+1) (4*titsProjectiveOrderBound+1)))

theorem wireAlternatingCutoff_le_of_dyadicSocleCutoff {cutoff j : ℕ}
    (h : dyadicSocleCutoff cutoff ≤ j) : wireAlternatingCutoff ≤ j :=
  (le_max_left _ _).trans h

theorem false_of_dyadic_almostSimple_of_remaining {G ι : Type}
    [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]
    {cutoff j : ℕ} (hsoc : DyadicRemainingSoclesExcluded cutoff) (hj : dyadicSocleCutoff cutoff ≤ j)
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (hd : Fintype.card ι = 2^j)
    (hAlt : BigWireAlternating (sectorImage (matrixUnitHom ρ)))
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2 ∨
      ∃ T : Mat ι, T ≠ 0 ∧ (∀ g, (ρ g).val*T*(ρ g).val.transpose = T) ∧
        FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3)
    (A : AlmostSimpleMomentImage ρ) : False := by
  have hwide : j < Fintype.card ι := by
    rw [hd]
    exact Nat.lt_two_pow_self
  unfold dyadicSocleCutoff at hj
  exact hsoc ρ hρ (by omega) hd hAlt hm A
    (dyadic_socle_exclusions ρ hρ (by omega) hd (by omega) (by omega) hm A.projectiveGroup)

variable {Γ ι : Type} [Group Γ] [Fintype Γ] [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem no_dyadic_ordinary_almostSimple_of_remaining {cutoff j : ℕ}
    (hsoc : DyadicRemainingSoclesExcluded cutoff) (hj : dyadicSocleCutoff cutoff ≤ j)
    (A : Γ →* Matrix.unitaryGroup ι ℂ) (hd : Fintype.card ι = 2^j)
    (hAlt : BigWireAlternating (sectorImage (matrixUnitHom A)))
    (hm : FiniteMoment.fourthMoment (fun g => (A g).val) = 2) :
    ¬ Nonempty (AlmostSimpleMomentImage A.range.subtype) := by
  rintro ⟨B⟩
  letI : Fintype A.range := Fintype.ofSurjective A.rangeRestrict A.rangeRestrict_surjective
  have hM : FiniteMoment.fourthMoment (fun g : A.range => g.val.val) = 2 :=
    (FiniteMoment.fourthMoment_surjective_hom A.rangeRestrict A.rangeRestrict_surjective
      (fun g : A.range => g.val.val)).symm.trans hm
  exact false_of_dyadic_almostSimple_of_remaining hsoc hj A.range.subtype Subtype.val_injective hd
    (unitaryMoment_bigAlternating_range A hAlt) (Or.inl hM) B

theorem no_dyadic_form_almostSimple_of_remaining {cutoff j : ℕ}
    (hsoc : DyadicRemainingSoclesExcluded cutoff) (hj : dyadicSocleCutoff cutoff ≤ j)
    (A : Γ →* Matrix.unitaryGroup ι ℂ) (hd : Fintype.card ι = 2^j)
    (hAlt : BigWireAlternating (sectorImage (matrixUnitHom A)))
    (hm : FiniteMoment.fourthMoment (fun g => (A g).val) = 3)
    (s : SourceData Γ ι) (hs : s.representation = matrixUnits A)
    (hnd : FiniteMoment.IsNondegenerateForm s.form) :
    ¬ Nonempty (AlmostSimpleMomentImage (normalizedFormUnitary s)) := by
  rintro ⟨B⟩
  let ρ := normalizedFormUnitary s
  have hM := image_fourthMoment s
  rw [hs] at hM
  have hM' : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3 := hM.trans hm
  let T : MatUnit ι := ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hnd)).unit
  have hT : (T : Mat ι) = s.form := IsUnit.unit_spec _
  have hPres : ∀ g : Image s, (ρ g).val * (T⁻¹ : MatUnit ι).val * (ρ g).val.transpose =
      (T⁻¹ : MatUnit ι).val := image_preserves_inverse_tensor s T hT
  have hSourceAlt : BigWireAlternating (sectorImage s.representation) := by
    rw [hs]
    exact hAlt
  exact false_of_dyadic_almostSimple_of_remaining hsoc hj ρ (normalizedFormUnitary_injective s) hd
    (normalizedForm_bigAlternating s hSourceAlt)
    (Or.inr ⟨(T⁻¹ : MatUnit ι).val,(T⁻¹).ne_zero,hPres,hM'⟩) B

theorem dyadic_literal_pauli_of_form_of_remaining {cutoff j : ℕ}
    (hsoc : DyadicRemainingSoclesExcluded cutoff) (hj : dyadicSocleCutoff cutoff ≤ j)
    (A : Γ →* Matrix.unitaryGroup ι ℂ) (a : ι ≃ Bits j) (hd : 5 ≤ Fintype.card ι)
    (hAlt : BigWireAlternating (sectorImage (matrixUnitHom A)))
    (hm : FiniteMoment.fourthMoment (fun g => (A g).val) = 3)
    (hF : NormalizedFiniteFormImage A) : HasLiteralPauliSystem j (matrixUnits A) := by
  rcases dyadic_moment_three_literal_paulis_or_almostSimple A a hd hF with h | ⟨s,hs,hnd,_,_,h⟩
  · exact h
  · have hd' : Fintype.card ι = 2^j := by rw [Fintype.card_congr a]; simp [Bits,Bit]
    exact (no_dyadic_form_almostSimple_of_remaining hsoc hj A hd' hAlt hm s hs hnd h).elim

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
