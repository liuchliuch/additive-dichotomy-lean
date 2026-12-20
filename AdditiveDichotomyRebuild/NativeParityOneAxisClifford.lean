import AdditiveDichotomyRebuild.NativeParityOneAxisAssembly
import AdditiveDichotomyRebuild.NativeParityCliffordDescent

/-! The one-axis frame on the original library follows from the
independent local Pauli sectors and the ambient sector Pauli model. -/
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

theorem computational_monomial_or_diagonal_clifford_of_independent_sectorPaulis (G : GateLibrary) {k : ℕ} (hk : 0 < k)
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
    (harity : ∀ a : Fin G.size, G.arity a + 1 < (k+1)+(k+1))
    (hwidth : ∀ a b : NativeZIndex G,
      nativeZWidth G a + nativeZWidth G b < (k+1)+(k+1)) :
    (∀ a, IsMonomialUnitary (G.matrix a)) ∨
      ∃ V : UnaryFrame, CommonUnaryFrame.IsDiagonal V.matrix ∧
        ∀ a, IsCliffordUnitary (inFrame V (G.matrix a)) := by
  have hZ := unary_mem_of_independent_local_sectorPaulis G hk hLocal
    s₀ s₁ hs₀ hs₁ hn₀ hn₁ hI₀ hI₁ hind hTotal t htA htC hirr harity
  exact computational_monomial_or_diagonal_clifford_of_sectorZ G t hTotal htA htC hZ harity hwidth

end
end AdditiveDichotomyRebuild.NativePauliEvenToUnary
