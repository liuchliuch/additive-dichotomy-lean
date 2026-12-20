import AdditiveDichotomyRebuild.NativeAlgebraicCliffordFrameTransport
import AdditiveDichotomyRebuild.NativeAlgebraicCliffordEntries
import AdditiveDichotomyRebuild.NativeAlgebraicPauliLinePolar

/-!
# Algebraic common Clifford frames

Conjugation preserves the algebraic determinant of each native gate,
so its Clifford image in a common frame has algebraic entries.
The Nullstellensatz gives an algebraic invertible solution of the
tensor intertwining equations. Polar decomposition then gives a common
unitary frame with algebraic entries preserving every framed gate.
-/
namespace AdditiveDichotomyRebuild.NativeAlgebraicCliffordFrame
open GateSemantics CollectiveConservation NativeFrameTowerTransport TensorFrameReflection
open NativeAlgebraicCliffordFrameTransport NativeAlgebraicCliffordEntries
open NativeAlgebraicPauliLine
noncomputable section

/-- The algebraic frame preserves the complete original Clifford image of
each gate, rather than only its membership in the Clifford normalizer. -/
theorem exists_algebraic_frame_preserving_clifford_images (G : GateLibrary)
    (V : UnaryFrame) (hV : ∀ g, IsCliffordUnitary (inFrame V (G.matrix g))) :
    ∃ W : UnaryFrame, AlgebraicFrame W ∧
      ∀ g, inFrame W (G.matrix g) = inFrame V (G.matrix g) := by
  have hC : ∀ g, AlgebraicMatrix (inFrame V (G.matrix g)) := fun g =>
    actual_isClifford_entries_algebraic (inFrame V (G.matrix g)) (hV g)
      (algebraic_native_framed_det G V g)
  obtain ⟨A,hAa,hA,hinter⟩ := native_algebraic_GL_intertwiner G V hC
  obtain ⟨W,hWa,hW⟩ := exists_algebraic_unitary_tensor_intertwiner
    G.arity G.matrix (fun g => inFrame V (G.matrix g)) G.unitary
    (fun g => inFrame_isUnitary V (G.unitary g)) A hAa hA hinter
  exact ⟨W,hWa,fun g => inFrame_of_tensor_intertwines W _ _ (hW g)⟩

/-- The paper's original common Clifford condition, for arbitrary native
arities, admits a common frame whose entries are algebraic numbers. -/
theorem exists_algebraic_clifford_frame (G : GateLibrary)
    (hG : SatisfiesCliffordCondition G) :
    ∃ V : UnaryFrame, AlgebraicFrame V ∧
      ∀ g, IsCliffordUnitary (inFrame V (G.matrix g)) := by
  obtain ⟨V,hV⟩ := hG
  obtain ⟨W,hWa,hW⟩ := exists_algebraic_frame_preserving_clifford_images G V hV
  refine ⟨W,hWa,?_⟩
  intro g
  rw [hW g]
  exact hV g

theorem satisfiesCliffordCondition_iff_algebraic_frame (G : GateLibrary) :
    SatisfiesCliffordCondition G ↔
      ∃ V : UnaryFrame, AlgebraicFrame V ∧
        ∀ g, IsCliffordUnitary (inFrame V (G.matrix g)) := by
  constructor
  · exact exists_algebraic_clifford_frame G
  · rintro ⟨V,_,hV⟩
    exact ⟨V,hV⟩

end
end AdditiveDichotomyRebuild.NativeAlgebraicCliffordFrame
