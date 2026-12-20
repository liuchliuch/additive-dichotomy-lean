import AdditiveDichotomyRebuild.NativeParityOneAxisClifford
import AdditiveDichotomyRebuild.NativeParityGlobalSymmetry
import AdditiveDichotomyRebuild.NativeParityLabelIrreducibility

/-! Descent from actual one-axis sector Pauli models to the structural
conditions on the native gate library. -/
namespace AdditiveDichotomyRebuild.NativePauliEvenToUnary

open GateSemantics ProjectiveTower NativeParityTranspositionTrace NativeParitySectorWireAction
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective
open NativeBinaryGLCocycle NativeParityOrthogonalGraph NativeParitySubdirect
open NativeParitySymplecticRefinements Representation OneSitePauliAlgebra

noncomputable section
set_option backward.isDefEq.respectTransparency false

local instance {d : ℕ} : Fact (∀ p : Label d, p * p = 1) :=
  ⟨fun p => congrArg Multiplicative.ofAdd
    (CFSG.GroupTheory.GLnTwoSplitting.two_add_self p.toAdd)⟩

/-- A local pair of independent Pauli sectors and an irreducible ambient
Pauli sector give a common physical frame for all original native gates.
The sector actions are the literal restrictions of the original width groups. -/
theorem one_axis_structure_of_sector_paulis (G : GateLibrary) {k : ℕ} (hk : 0 < k)
    [Finite (projectiveWidthGroup G (k+1))]
    (hZ : ∀ g : Fin G.size, Commute (G.matrix g) (tensorPower pauliZ (G.arity g))) :
    let n := k+1
    let hParity := widthGroup_preservesPhysicalParity_of_totalZ G hZ
    let u := parityWidthRepresentation G n 0 (hParity n)
    let v := parityWidthRepresentation G n 1 (hParity n)
    let w := parityWidthRepresentation G (n+n) 0 (hParity (n+n))
    ∀ (s : System (Label k) (parityLabels n 0)) (t : System (Label k) (parityLabels n 1))
      (r : System (Label (n+k)) (parityLabels (n+n) 0))
      (hs : ∀ p, labelProjective s p ∈ sectorImage u)
      (ht : ∀ p, labelProjective t p ∈ sectorImage v)
      (hn₀ : ∀ g, project (u g) ∈ Subgroup.normalizer ((labelProjective s).range : Set _))
      (hn₁ : ∀ g, project (v g) ∈ Subgroup.normalizer ((labelProjective t).range : Set _))
      (hr : representedPauli r ≤ sectorImage w)
      (hc : ((representedPauli r).subgroupOf (sectorImage w)).Characteristic),
      IsIrreducible (labelRepresentation (canonicalLabelQuotient s u hn₀)) →
      IsIrreducible (labelRepresentation (canonicalLabelQuotient t v hn₁)) →
      IsIrreducible (labelRepresentation (canonicalLabelQuotient r w
        (sector_normalizes_representedPauli r w hr hc))) →
      Subgroup.prod (pauliImage s u hs) (pauliImage t v ht) ≤ jointProjectiveImage u v →
      (∀ a : Fin G.size, G.arity a + 1 < n+n) →
      (∀ a b : NativeZIndex G, nativeZWidth G a + nativeZWidth G b < n+n) →
      SatisfiesMonomialCondition G ∨ SatisfiesCliffordCondition G := by
  dsimp only
  intro s t r hs ht hn₀ hn₁ hr hc hi₀ hi₁ hi hind harity hwidth
  let hParity := widthGroup_preservesPhysicalParity_of_totalZ G hZ
  let w := parityWidthRepresentation G ((k+1)+(k+1)) 0 (hParity _)
  have hirr := labelIrreducible_of_canonical r w hr hc
    (sector_normalizes_representedPauli r w hr hc) hi
  rcases computational_monomial_or_diagonal_clifford_of_independent_sectorPaulis G hk
      (hParity _) s t hs ht hn₀ hn₁ hi₀ hi₁ hind (hParity _) r hr hc hirr harity hwidth with
    hm | ⟨V,_,hV⟩
  · exact Or.inl ⟨identityFrame, fun a => by simpa only [inFrame_identity] using hm a⟩
  · exact Or.inr ⟨V,hV⟩

end
end AdditiveDichotomyRebuild.NativePauliEvenToUnary
