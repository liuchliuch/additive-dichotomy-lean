import AdditiveDichotomyRebuild.NativeEffectiveWordBracketPreprocessing

/-! The selected word brackets also record that each individual principal
logarithm generates flows in the original closed subgroup. -/
namespace AdditiveDichotomyRebuild.NativeFlowWordBracketPreprocessing

open GateSemantics PositiveWordSubstitution NativeLocalMatrixLog NativeRestrictedWordNet
  ClosedMatrixFlowLie ClosedMatrixWordLogBasis PositiveInvariantLieDecomposition
  NativeWordBracketCoordinates NativeEffectiveWordBracketPreprocessing
  ClosedMatrixIdentityComponent ClosedMatrixCommutatorClosure ClosedMatrixPerfectCommutator
open scoped Matrix Matrix.Norms.L2Operator

attribute [local instance] LieRing.ofAssociativeRing
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

structure FlowPreprocessing (G : GateLibrary) (n : ℕ) (H : Submonoid (QubitMatrix n))
    (hclosed : IsClosed (H : Set (QubitMatrix n))) extends Preprocessing G n H hclosed where
  left_log_mem : ∀ i, matrixLog (evaluateSigned (left i)) ∈ matrixFlowLieSubalgebra H hclosed
  right_log_mem : ∀ i, matrixLog (evaluateSigned (right i)) ∈ matrixFlowLieSubalgebra H hclosed

theorem exists_flow_preprocessing (G : GateLibrary) (n : ℕ)
    (H : Submonoid (QubitMatrix n)) (hclosed : IsClosed (H : Set (QubitMatrix n)))
    (hunitary : (H : Set (QubitMatrix n)) ⊆ unitary (QubitMatrix n))
    (hstar : ∀ U ∈ H, Uᴴ ∈ H)
    (hperfect : derived (matrixFlowLieSubalgebra H hclosed) = ⊤)
    (hdense : (H : Set (QubitMatrix n)) ⊆ closure (restrictedValues G n H)) :
    Nonempty (FlowPreprocessing G n H hclosed) := by
  let L := matrixFlowLieSubalgebra H hclosed
  obtain ⟨ε, _, hhalf, _, d, N, w, b, hw⟩ :=
    exists_signed_word_log_basis G n H hclosed hunitary hstar hdense
  let bracket : L →ₗ[ℝ] L →ₗ[ℝ] L := (LieAlgebra.ad ℝ L).toLinearMap
  have hspan : Submodule.span ℝ (Set.range (fun p : L × L => bracket p.1 p.2)) = ⊤ := by
    change Submodule.span ℝ (Set.range (fun p : L × L => ⁅p.1,p.2⁆)) = ⊤
    rw [← derived_span, hperfect]
    rfl
  obtain ⟨m, e, j, he⟩ := exists_fin_basis_in_range
    (PerfectBracketCoordinates.basisBracketFamily b bracket)
    (PerfectBracketCoordinates.basisBracket_span_eq_top b bracket hspan)
  have hlog (i : Fin d) : matrixLog (evaluateSigned (w i)) ∈ L := by
    rw [← (hw i).2.2.2]
    exact (b i).property
  refine ⟨{
    size := m
    lengthBound := N
    left := fun i => w (j i).1
    right := fun i => w (j i).2
    basis := e
    left_mem := fun i => (hw (j i).1).1
    right_mem := fun i => (hw (j i).2).1
    left_near := fun i => (hw (j i).1).2.1.le.trans hhalf
    right_near := fun i => (hw (j i).2).2.1.le.trans hhalf
    left_length := fun i => (hw (j i).1).2.2.1
    right_length := fun i => (hw (j i).2).2.2.1
    basis_eq := ?_
    left_log_mem := fun i => hlog (j i).1
    right_log_mem := fun i => hlog (j i).2 }⟩
  intro i
  have hi := congrArg (fun X : L => (X : QubitMatrix n)) (he i)
  change (e i : QubitMatrix n) =
    (b (j i).1 : QubitMatrix n) * (b (j i).2 : QubitMatrix n) -
      (b (j i).2 : QubitMatrix n) * (b (j i).1 : QubitMatrix n) at hi
  rw [(hw (j i).1).2.2.2, (hw (j i).2).2.2.2] at hi
  exact hi

abbrev NativeFlowPreprocessing (G : GateLibrary) (n : ℕ) :=
  FlowPreprocessing G n (commutatorClosure (nativeMatrixMonoid G n))
    (commutatorClosure_closed (nativeMatrixMonoid G n))

theorem exists_native_flow_preprocessing (G : GateLibrary) (n : ℕ) :
    Nonempty (NativeFlowPreprocessing G n) :=
  exists_flow_preprocessing G n (commutatorClosure (nativeMatrixMonoid G n))
    (commutatorClosure_closed (nativeMatrixMonoid G n))
    (commutatorClosure_unitary (nativeMatrixMonoid G n) (nativeMatrixMonoid_closed G n)
      (nativeMatrixMonoid_unitary G n) (nativeMatrixMonoid_star G n))
    (commutatorClosure_star (nativeMatrixMonoid G n))
    (commutator_flow_perfect (nativeMatrixMonoid G n) (nativeMatrixMonoid_closed G n)
      (nativeMatrixMonoid_unitary G n) (nativeMatrixMonoid_star G n))
    (native_commutatorClosure_restrictedValues_dense G n)

def nativeFlowPreprocessing (G : GateLibrary) (n : ℕ) : NativeFlowPreprocessing G n :=
  Classical.choice (exists_native_flow_preprocessing G n)

end
end AdditiveDichotomyRebuild.NativeFlowWordBracketPreprocessing
