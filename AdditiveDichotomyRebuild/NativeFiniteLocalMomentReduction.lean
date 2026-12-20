import AdditiveDichotomyRebuild.NativeFiniteLocalMomentExtraspecial
import AdditiveDichotomyRebuild.NativeDihedralResidualAlmostSimple

/-! The necessary numerical classification reduces to the actual
almost-simple representations. The prime-power cases are constructed
from the original noncentral prime core and its matrix commutators. -/
namespace AdditiveDichotomyRebuild.NativeFiniteLocalMomentDegreesWithPairing

open NativeDihedralSocleExtraction
open NativeFiniteFittingPCore NativeCharacteristicPCore NativeExtraspecialOperatorBasis
open NativeDyadicMomentDegrees SparseDegreeArithmetic NativeMultiplicityMoments
open SourceFormNormalization
open NativeClassTwoOperatorSystemRepresentatives NativeParityOrthogonalGraph

noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- The three degree options reserved for a finite almost-simple
matrix image of a given moment and form type. -/
def LocalAlmostSimpleDegree (kind : NumericalRepresentationType) (d : ℕ) : Prop :=
  OddBaseWeilDegree kind d ∨ BinaryWeilDegree kind d ∨ d ∈ exceptionalDegrees kind

/-- What remains of the local fourth-moment classification after the
prime-core case. Both inputs are the actual faithful matrix actions. -/
structure LocalAlmostSimpleMomentClassificationAbove (cutoff : ℕ) : Prop where
  unitary : ∀ {G ι : Type} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]
    (ρ : G →* Matrix.unitaryGroup ι ℂ), Function.Injective ρ → cutoff ≤ Fintype.card ι →
    BigWireAlternating (sectorImage (matrixUnitHom ρ)) →
    FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2 →
    AlmostSimpleMomentImage ρ → LocalAlmostSimpleDegree .unitary (Fintype.card ι)
  form : ∀ {G ι : Type} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]
    (ρ : G →* Matrix.unitaryGroup ι ℂ), Function.Injective ρ → cutoff ≤ Fintype.card ι →
    BigWireAlternating (sectorImage (matrixUnitHom ρ)) →
    FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3 →
    ∀ T : Matrix ι ι ℂ, T ≠ 0 → (∀ g, (ρ g).val*T*(ρ g).val.transpose = T) →
    AlmostSimpleMomentImage ρ →
    LocalAlmostSimpleDegree .orthogonal (Fintype.card ι) ∨ LocalAlmostSimpleDegree .symplectic (Fintype.card ι)

/-- Use the finite almost-simple degree theorem together with the actual
prime-core construction to supply the full numerical input. -/
theorem local_fourth_moment_classification_of_almostSimple {cutoff : ℕ} (hc : 5 ≤ cutoff)
    (C : LocalAlmostSimpleMomentClassificationAbove cutoff) :
    LocalFourthMomentClassificationAbove cutoff := by
  constructor
  · intro Γ _ _ d A hd hAlt hm
    let L := A.range
    letI : Fintype L := Fintype.ofSurjective A.rangeRestrict A.rangeRestrict_surjective
    let ρ := L.subtype
    have hd' : 2 ≤ Fintype.card (Fin d) := by rw [Fintype.card_fin]; omega
    have hm' : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2 :=
      (FiniteMoment.fourthMoment_surjective_hom A.rangeRestrict A.rangeRestrict_surjective
        (fun g : L => g.val.val)).symm.trans hm
    by_cases h : ∃ p : ℕ, p.Prime ∧ ¬ pCore p L ≤ Subgroup.center L
    · obtain ⟨p,hp,hP⟩ := h
      exact local_moment_two_prime_power_of_noncentral_core A (by omega) hm hp hP
    · have hcores (p : ℕ) (hp : p.Prime) : pCore p L ≤ Subgroup.center L := by
        by_contra hP
        exact h ⟨p,hp,hP⟩
      obtain ⟨B⟩ := momentTwo_almostSimple_of_central_cores ρ Subtype.val_injective hd' hm' hcores
      have hdegree := C.unitary ρ Subtype.val_injective
        (by simpa only [Fintype.card_fin] using hd)
        (unitaryMoment_bigAlternating_range A hAlt) hm' B
      exact Or.inr (by simpa only [LocalAlmostSimpleDegree,Fintype.card_fin] using hdegree)
  · intro Γ _ _ d A hd hAlt hm hF
    obtain ⟨s,hs,hnd,_,_,_,_,_,hM⟩ := hF
    letI : Nonempty (Fin d) := index_nonempty s
    let ρ := normalizedFormUnitary s
    let L := Image s
    have hρ := normalizedFormUnitary_injective s
    have hd' : 5 ≤ Fintype.card (Fin d) := by rw [Fintype.card_fin]; omega
    by_cases h : ∃ p : ℕ, p.Prime ∧ ¬ pCore p L ≤ Subgroup.center L
    · obtain ⟨p,hp,hP⟩ := h
      exact Or.inl (local_moment_three_prime_power_of_noncentral_core A (by omega) hm s hs hnd hp hP).1
    · have hcores (p : ℕ) (hp : p.Prime) : pCore p L ≤ Subgroup.center L := by
        by_contra hP
        exact h ⟨p,hp,hP⟩
      let U : (Matrix (Fin d) (Fin d) ℂ)ˣ :=
        ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hnd)).unit
      let T : Matrix (Fin d) (Fin d) ℂ := (U⁻¹).val
      have hT : T ≠ 0 := (U⁻¹).ne_zero
      have hPres : ∀ g, (ρ g).val*T*(ρ g).val.transpose = T :=
        image_preserves_inverse_tensor s U (IsUnit.unit_spec _)
      obtain ⟨B⟩ := momentThree_almostSimple_of_central_cores ρ hρ hd' T hT hPres hM hcores
      have hSourceAlt : BigWireAlternating (sectorImage s.representation) := by
        rw [hs]
        exact hAlt
      have hAlt' := normalizedForm_bigAlternating s hSourceAlt
      have hc := C.form ρ hρ (by simpa only [Fintype.card_fin] using hd) hAlt' hM T hT hPres B
      rcases hc with h | h
      · exact Or.inl (Or.inr (by simpa only [LocalAlmostSimpleDegree,Fintype.card_fin] using h))
      · exact Or.inr (Or.inr (by simpa only [LocalAlmostSimpleDegree,Fintype.card_fin] using h))

end
end AdditiveDichotomyRebuild.NativeFiniteLocalMomentDegreesWithPairing
