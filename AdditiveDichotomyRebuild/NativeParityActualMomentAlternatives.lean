import AdditiveDichotomyRebuild.NativeDyadicActualMomentAlternatives
import AdditiveDichotomyRebuild.NativeParityCrossSectorMoments
import AdditiveDichotomyRebuild.NativeParityPrimeCoreActual

/-! Split the actual even-width one-axis sectors into their characteristic
Pauli alternative and their ordinary or form-normalized almost-simple alternative. -/
namespace AdditiveDichotomyRebuild.NativePauliEvenToUnary

open GateSemantics ProjectiveTower NativeParityTranspositionTrace NativeParitySectorWireAction
open NativeParityOrthogonalGraph NativeParitySubdirect NativeMultiplicityMoments NativeDihedralSocleExtraction
open NativeClassTwoOperatorSystemRepresentatives
open NativeBellCharacterBridge UnarySymmetryGroups UnaryCharacterExactification TensorSquareReduction
open HomogeneousRayReflection SourceFormNormalization Filter
open OneSitePauliAlgebra (pauliZ)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

/-- The actual finite even-width sectors have their Pauli systems or
genuine almost-simple projective groups in the prescribed moment type. -/
theorem eventually_one_axis_actual_paulis_or_almostSimple (G : GateLibrary)
    (hf : AllWidthsProjectivelyFinite G) (hp : ¬ SatisfiesProductCondition G)
    (hm : ¬ SatisfiesMonomialCondition G) (hexact : HasExactUnaryCharacters G)
    (hno : homogeneousRaySet G = ∅)
    (hG : ∀ g : Fin G.size, Commute (G.matrix g) (tensorPower pauliZ (G.arity g)))
    (hAxis : ∀ a ∈ H G, a = 1 ∨ a = projectivize (ofFrame physicalZFrame)) :
    ∀ᶠ d in atTop, Even (d+1) →
      ∀ [Fintype (widthGroup G (d+1))] (e : Bit),
        let hP := widthGroup_preservesPhysicalParity_of_totalZ G hG (d+1)
        let u := parityWidthRepresentation G (d+1) e hP
        let A := paritySectorUnitary G (d+1) e hP
        ((¬ Nonempty (NativeBellForm G)) →
          HasLiteralPauliSystem d u ∨ Nonempty (AlmostSimpleMomentImage A.range.subtype)) ∧
        (Nonempty (NativeBellForm G) →
          HasLiteralPauliSystem d u ∨
            ∃ s : SourceData (widthGroup G (d+1)) (parityLabels (d+1) e),
              s.representation = u ∧ FiniteMoment.IsNondegenerateForm s.form ∧
              (FiniteMoment.IsSymmetricForm s.form ∨ FiniteMoment.IsSkewSymmetricForm s.form) ∧
              sectorImage u = sectorImage (matrixUnitHom (normalizedFormUnitary s)) ∧
              Nonempty (AlmostSimpleMomentImage (normalizedFormUnitary s))) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (eventually_one_axis_sector_moments_by_nativeBell G hf hp hm hexact hno hG hAxis)
  refine eventually_atTop.2 ⟨max N 3,?_⟩
  intro d hd hn _ e
  dsimp only
  let hP := widthGroup_preservesPhysicalParity_of_totalZ G hG (d+1)
  let u := parityWidthRepresentation G (d+1) e hP
  let A := paritySectorUnitary G (d+1) e hP
  have he : matrixUnits A = u := by
    ext g : 1
    exact paritySectorUnitary_toUnits G hP g
  have hdim : 5 ≤ Fintype.card (parityLabels (d+1) e) := by
    rw [card_parityLabels]
    exact (by decide : 5 ≤ (2:ℕ)^3).trans
      (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 3 ≤ d by omega))
  have hMom := hN (d+1) (by omega) hn e hP (by omega)
  refine ⟨fun h => ?_,fun h => ?_⟩
  · have hm2 := hMom.1 h
    have h := dyadic_moment_two_literal_paulis_or_almostSimple A (parityLabelsEquivBits d e)
      (by omega) hm2
    rwa [he] at h
  · obtain ⟨_,hform⟩ := hMom.2 h
    have h := dyadic_moment_three_literal_paulis_or_almostSimple A
      (parityLabelsEquivBits d e) hdim hform
    rwa [he] at h

end
end AdditiveDichotomyRebuild.NativePauliEvenToUnary
