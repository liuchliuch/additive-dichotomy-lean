import AdditiveDichotomyRebuild.NativeParityCrossSource
import AdditiveDichotomyRebuild.NativeParityUnitaryLiteralSeparation

/-! The physical cross-block irreducibility supplies the independent
projective Pauli images at sufficiently large even widths. -/
namespace AdditiveDichotomyRebuild.NativePauliEvenToUnary

open GateSemantics ProjectiveTower NativeParityTranspositionTrace NativeParitySectorWireAction
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective
open NativeParityOrthogonalGraph NativeParitySubdirect NativeParitySymplecticRefinements
open NativeBellCharacterBridge UnarySymmetryGroups UnaryCharacterExactification TensorSquareReduction
open HomogeneousRayReflection Filter
open OneSitePauliAlgebra (pauliZ)

noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- Start with the original finite one-axis tower. At an appropriately
large even width, the two actual parity systems with full canonical
symplectic quotients have independent projective Pauli images. -/
theorem eventually_original_one_axis_unitary_independent_paulis (G : GateLibrary)
    (hf : AllWidthsProjectivelyFinite G) (hp : ¬ SatisfiesProductCondition G)
    (hm : ¬ SatisfiesMonomialCondition G) (hexact : HasExactUnaryCharacters G)
    (hno : homogeneousRaySet G = ∅)
    (hG : ∀ g : Fin G.size, Commute (G.matrix g) (tensorPower pauliZ (G.arity g)))
    (hAxis : ∀ a ∈ H G, a = 1 ∨ a = projectivize (ofFrame physicalZFrame)) :
    ∀ᶠ k in atTop,
      let n := (k+1)+1
      let hParity := widthGroup_preservesPhysicalParity_of_totalZ G hG n
      let u := parityWidthRepresentation G n 0 hParity
      let v := parityWidthRepresentation G n 1 hParity
      Even n → ∀ [Fintype (widthGroup G n)]
        (s : System (Label (k+1)) (parityLabels n 0))
        (t : System (Label (k+1)) (parityLabels n 1))
        (hs : ∀ p, labelProjective s p ∈ sectorImage u)
        (ht : ∀ p, labelProjective t p ∈ sectorImage v)
        (hn₀ : ∀ g, project (u g) ∈ Subgroup.normalizer ((labelProjective s).range : Set _))
        (hn₁ : ∀ g, project (v g) ∈ Subgroup.normalizer ((labelProjective t).range : Set _)),
        canonicalLabelQuotient s u hn₀ = hyperbolicSymplectic (k+1) →
        canonicalLabelQuotient t v hn₁ = hyperbolicSymplectic (k+1) →
        Subgroup.prod (pauliImage s u hs) (pauliImage t v ht) ≤ jointProjectiveImage u v := by
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (eventually_original_one_axis_offDiagonal_irreducible G hf hp hm hexact hno hG hAxis)
  refine eventually_atTop.2 ⟨max N 3,?_⟩
  intro k hk
  dsimp only
  intro hn _ s t hs ht hn₀ hn₁ hfull₀ hfull₁
  let n := (k+1)+1
  let hParity := widthGroup_preservesPhysicalParity_of_totalZ G hG n
  let u := parityWidthRepresentation G n 0 hParity
  let v := parityWidthRepresentation G n 1 hParity
  let a := parityLabelsEquivBits (k+1) 0
  let b := parityLabelsEquivBits (k+1) 1
  have hnN : N ≤ n := by dsimp [n]; omega
  have hk3 : 3 ≤ k := by omega
  have hirr := hN n hnN hn (Bits (k+1)) a.symm b.symm
    (reindexSectorAction u a) (reindexSectorAction v b) (fun _ => rfl) (fun _ => rfl)
  exact literal_unitary_independent_paulis hk3 s t u v hs ht hn₀ hn₁ hfull₀ hfull₁ hirr

end
end AdditiveDichotomyRebuild.NativePauliEvenToUnary
