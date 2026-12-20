import AdditiveDichotomyRebuild.ProjectorRealignmentExclusions
import AdditiveDichotomyRebuild.TensorSolutionSupportProjections

/-!
# The manuscript's complete singular projector proposition

This module collects the four assertions of `tensor:projectors` at one
endpoint. The assumptions are the manuscript's standing residual assumptions:
all-width projective finiteness, exclusion of the common-frame monomial class,
and exclusion of the product-preserving class. The rank-two and rank-three
branches use the actual realignment exclusions, including their constructed
common unary frames. No projector classification is supplied as a premise.

The last assertion is stated in the original local tensor coordinates and
is stronger than the manuscript: actual range and source projections work
for every replica count and for nonsingular as well as singular solutions.
-/

namespace AdditiveDichotomyRebuild.SingularProjectorAlternatives

open GateSemantics ReplicaTensorEquations TwoReplicaUnitaryRigidity
open SingularUnarySolutions SingularTensorProjectors SingularProjectorClassification
open ProjectorRealignmentExclusions TensorSolutionSupportProjections
open HomogeneousRayReflection

/-- Proposition `tensor:projectors`, including the final support-projection
assertion. Every displayed projection and every native equation is the
concrete matrix construction used in the paper. -/
theorem singular_projector_alternatives {G : GateLibrary}
    (hf : ProjectiveTower.AllWidthsProjectivelyFinite G)
    (hm : ¬ SatisfiesMonomialCondition G)
    (hp : ¬ SatisfiesProductCondition G) :
    (∀ P : PairMatrix, OrthogonalProjector P → Matrix.rank P = 2 →
      NativeTensorEquations G 2 (encodePairMatrix P) →
      (∃ v : UnaryState, CommonHomogeneousEigenray G v ∧
        P = firstLift (rayProjector v)) ∨
      (∃ v : UnaryState, CommonHomogeneousEigenray G v ∧
        P = secondLift (rayProjector v))) ∧
    (∀ P : PairMatrix, OrthogonalProjector P → Matrix.rank P = 3 →
      NativeTensorEquations G 2 (encodePairMatrix P) → False) ∧
    (∀ P : PairMatrix, OrthogonalProjector P → Matrix.rank P = 1 →
      NativeTensorEquations G 2 (encodePairMatrix P) →
      (∃ v w : UnaryState, CommonHomogeneousEigenray G v ∧
        CommonHomogeneousEigenray G w ∧
        P = TwoReplicaUnitaryRigidity.pairTensor (rayProjector v) (rayProjector w)) ∨
      (∃ B : UnaryMatrix, IsUnitary B ∧ P = bellProjector B)) ∧
    (∀ (t : ℕ) (A : LocalMatrix t), NativeTensorEquations G t A →
      IsOrthogonalProjectionOnto (rangeProjection A) (Set.range A.mulVec) ∧
      IsOrthogonalProjectionOnto (sourceProjection A) (Set.range A.conjTranspose.mulVec) ∧
      NativeTensorEquations G t (rangeProjection A) ∧
      NativeTensorEquations G t (sourceProjection A) ∧
      Matrix.rank (rangeProjection A) = Matrix.rank A ∧
      Matrix.rank (sourceProjection A) = Matrix.rank A) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro P hP hr hN
    exact residual_rank_two_classification hf hm hP hr hN
  · intro P hP hr hN
    exact residual_rank_three_impossible hf hm hp hP hr hN
  · intro P hP hr hN
    exact residual_rank_one_projector_alternatives hf hm hP hr hN
  · intro t A hA
    exact native_solution_support_projections hA

end AdditiveDichotomyRebuild.SingularProjectorAlternatives
