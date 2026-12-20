import AdditiveDichotomyRebuild.NativeParityComplementaryToUnary
import AdditiveDichotomyRebuild.NativeParityIndependentLocalExtraspecialSource

/-! The independent Pauli images on the two original local sectors
supply the physical one-wire Z operators in the doubled sector. -/
namespace AdditiveDichotomyRebuild.NativePauliEvenToUnary

open GateSemantics ProjectiveTower NativeParityTranspositionTrace NativeParitySectorWireAction
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective
open NativeBinaryGLCocycle NativeParityOrthogonalGraph NativeParitySubdirect
open NativeParitySymplecticRefinements NativeExtraspecialPauliFrameBilinear
open NativeParityIndependentLocalExtraspecial Representation QuadraticMap

noncomputable section
set_option backward.isDefEq.respectTransparency false

local instance {d : ℕ} : Fact (∀ p : Label d, p*p=1) :=
  ⟨fun p => congrArg Multiplicative.ofAdd
    (CFSG.GroupTheory.GLnTwoSplitting.two_add_self p.toAdd)⟩

/-- Start with the independent actual block-sector Pauli images and
recover every physical unary Z ray in the doubled parity-plus sector. -/
theorem unary_mem_of_independent_local_sectorPaulis (G : GateLibrary) {k : ℕ} (hk : 0 < k)
    (hLocal : ∀ g : widthGroup G (k+1), PreservesPhysicalParity (g.val.val : QubitMatrix (k+1)))
    [Finite (projectiveWidthGroup G (k+1))]
    (s₀ : System (Label k) (parityLabels (k+1) 0))
    (s₁ : System (Label k) (parityLabels (k+1) 1))
    (hs₀ : ∀ p, labelProjective s₀ p ∈
      sectorImage (parityWidthRepresentation G (k+1) 0 hLocal))
    (hs₁ : ∀ p, labelProjective s₁ p ∈
      sectorImage (parityWidthRepresentation G (k+1) 1 hLocal))
    (hn₀ : ∀ g, project (parityWidthRepresentation G (k+1) 0 hLocal g) ∈
      Subgroup.normalizer ((labelProjective s₀).range : Set _))
    (hn₁ : ∀ g, project (parityWidthRepresentation G (k+1) 1 hLocal g) ∈
      Subgroup.normalizer ((labelProjective s₁).range : Set _))
    (hI₀ : IsIrreducible (labelRepresentation (canonicalLabelQuotient s₀
      (parityWidthRepresentation G (k+1) 0 hLocal) hn₀)))
    (hI₁ : IsIrreducible (labelRepresentation (canonicalLabelQuotient s₁
      (parityWidthRepresentation G (k+1) 1 hLocal) hn₁)))
    (hind : Subgroup.prod (pauliImage s₀ (parityWidthRepresentation G (k+1) 0 hLocal) hs₀)
      (pauliImage s₁ (parityWidthRepresentation G (k+1) 1 hLocal) hs₁) ≤
      jointProjectiveImage (parityWidthRepresentation G (k+1) 0 hLocal)
        (parityWidthRepresentation G (k+1) 1 hLocal))
    (hTotal : ∀ g : widthGroup G ((k+1)+(k+1)),
      PreservesPhysicalParity (g.val.val : QubitMatrix ((k+1)+(k+1))))
    (t : System (Label ((k+1)+k)) (parityLabels ((k+1)+(k+1)) 0))
    (htA : representedPauli t ≤ parityProjectiveWidthGroup G ((k+1)+(k+1)) 0 hTotal)
    (htC : ((representedPauli t).subgroupOf (parityProjectiveWidthGroup G ((k+1)+(k+1)) 0 hTotal)).Characteristic)
    (hirr : LabelIrreducible t (parityProjectiveWidthGroup G ((k+1)+(k+1)) 0 hTotal) htA htC)
    (harity : ∀ a : Fin G.size, G.arity a + 1 < (k+1)+(k+1)) :
    ∀ i : Fin ((k+1)+(k+1)), project (sectorZUnit 0 i) ∈ representedPauli t := by
  obtain ⟨E, z, hE, hcard, hz, ho, U, c, hUray, hU⟩ :=
    exists_local_extraspecial_of_independentPaulis G hLocal (Nat.succ_pos k) hk
      s₀ s₁ hs₀ hs₁ hn₀ hn₁ hI₀ hI₁ hind
  have hcard' : Nat.card E = 2^(2*(2*k)+1) := by
    rw [show 2 * (2*k) = 4*k by omega]
    exact hcard
  exact unary_mem_of_one_original_extraspecial_block G hk hTotal t htA htC hirr harity
    E hE hcard' hz ho U hUray c hU

end
end AdditiveDichotomyRebuild.NativePauliEvenToUnary
