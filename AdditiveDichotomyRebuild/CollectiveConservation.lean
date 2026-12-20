import AdditiveDichotomyRebuild.CollectiveAlgebraicFrame
import AdditiveDichotomyRebuild.ConservingGaloisBounds

/-!
# Collective conservation and a common monomial frame

Suppose the projective circuit group is finite at every width and
the gates collectively conserve a nonzero traceless Hermitian unary
observable. The construction in `CollectiveAlgebraicFrame` gives an
algebraic frame in which all gates conserve excitation number.
Projective finiteness passes to this frame, so the number-conservation
theorem in `ConservingGaloisBounds` makes every gate monomial there.
-/

namespace AdditiveDichotomyRebuild.CollectiveConservation

open GateSemantics
open OneSitePauliAlgebra hiding UnaryMatrix
open CommonUnaryFrame GlobalCommonDiagonal
open LocalPauliLineClassification
open NumberConservingTower ProjectiveTower
open scoped BigOperators Matrix

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ## Monomiality under collective conservation and projective finiteness -/

/-- Suppose the projective group is finite at every width. If all gates
collectively conserve a nonzero traceless Hermitian unary observable, they
are monomial in a common algebraic frame. The observable itself may have
arbitrary complex entries. -/
theorem collective_conservation_algebraic_monomial {G : GateLibrary}
    (hf : AllWidthsProjectivelyFinite G) {h : UnaryMatrix}
    (hH : Hermitian h) (ht : Matrix.trace h = 0) (hne : h ≠ 0)
    (hc : LibraryCollectivelyConserves G h) :
    ∃ V : UnaryFrame, AlgebraicMatrix V.matrix ∧
      ∀ a, IsMonomialUnitary (inFrame V (G.matrix a)) := by
  obtain ⟨V, hVa, hVN⟩ := exists_algebraic_number_frame hH ht hne hc
  let F := NativeFrameTowerTransport.frameLibrary G V hVa
  have hF : LibraryConservesNumber F := hVN
  have hfF : AllWidthsProjectivelyFinite F :=
    NativeFrameTowerTransport.frameLibrary_allWidthsProjectivelyFinite hVa hf
  exact ⟨V, hVa, fun a => ConservingGaloisBounds.conserving_native_monomial hF hfF a⟩

theorem collective_conservation_monomial {G : GateLibrary}
    (hf : AllWidthsProjectivelyFinite G) {h : UnaryMatrix}
    (hH : Hermitian h) (ht : Matrix.trace h = 0) (hne : h ≠ 0)
    (hc : LibraryCollectivelyConserves G h) : SatisfiesMonomialCondition G := by
  obtain ⟨V, _, hV⟩ := collective_conservation_algebraic_monomial hf hH ht hne hc
  exact ⟨V, hV⟩

/-- The source's residual no-conservation conclusion. -/
theorem conserved_eq_zero_of_not_monomial {G : GateLibrary}
    (hf : AllWidthsProjectivelyFinite G) (hm : ¬ SatisfiesMonomialCondition G)
    {h : UnaryMatrix} (hH : Hermitian h) (ht : Matrix.trace h = 0)
    (hc : LibraryCollectivelyConserves G h) : h = 0 := by
  by_contra hne
  exact hm (collective_conservation_monomial hf hH ht hne hc)

end

end AdditiveDichotomyRebuild.CollectiveConservation
