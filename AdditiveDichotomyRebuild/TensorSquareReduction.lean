import AdditiveDichotomyRebuild.TensorProductReflection
import AdditiveDichotomyRebuild.TensorCliffordReflection
import AdditiveDichotomyRebuild.UnaryCharacterExactification

/-!
# Finite-tower rigidity and tensor squares

A library has finite projective groups at all widths if and only if
its tensor square does. Each of the three structural conditions also
holds for the original library if and only if it holds for the square.
Every projective unary symmetry of the squared library is exact.
Consequently, finite-tower rigidity is equivalent to its restriction
to libraries with exact unary characters. We express this condition
using unitary representatives of the unary symmetries.
-/

namespace AdditiveDichotomyRebuild.TensorSquareReduction

open GateSemantics ProjectiveTower TensorFrameReflection
open TensorProductReflection TensorCliffordReflection TensorProjectiveReflection
open UnaryCharacterExactification

/-- Every projective unary symmetry is exact for this library. No finiteness
of the set of unary representatives is included in this condition. -/
def HasExactUnaryCharacters (G : GateLibrary) : Prop :=
  ∀ A : UnaryFrame, ProjectiveUnarySymmetry G A → ExactUnarySymmetry G A

theorem hasExactUnaryCharacters_tensorSquareLibrary (G : GateLibrary) :
    HasExactUnaryCharacters (tensorSquareLibrary G) := by
  intro A hA
  exact (exact_iff_projective_tensorSquareLibrary G A).mpr hA

/-- Each alternative is reflected separately. The existing M and C lemmas
retain the same unary frame, rather than choosing width-dependent frames. -/
theorem inStructuralUnion_tensorSquareLibrary_iff (G : GateLibrary) :
    InStructuralUnion (tensorSquareLibrary G) ↔ InStructuralUnion G := by
  unfold InStructuralUnion
  rw [satisfiesProductCondition_tensorSquareLibrary_iff,
    satisfiesMonomialCondition_tensorSquareLibrary_iff,
    satisfiesCliffordCondition_tensorSquareLibrary_iff]

theorem hasInfiniteProjectiveWidth_tensorSquareLibrary_iff (G : GateLibrary) :
    HasInfiniteProjectiveWidth (tensorSquareLibrary G) ↔
      HasInfiniteProjectiveWidth G := by
  rw [← not_allWidthsProjectivelyFinite_iff,
    ← not_allWidthsProjectivelyFinite_iff,
    allWidthsProjectivelyFinite_tensorSquareLibrary_iff]

/-- Both actual group infinitude and the two excluded structural families
are transferred; this is not an effective universality assertion. -/
theorem infiniteResidualHypothesis_tensorSquareLibrary_iff (G : GateLibrary) :
    InfiniteResidualHypothesis (tensorSquareLibrary G) ↔
      InfiniteResidualHypothesis G := by
  unfold InfiniteResidualHypothesis
  rw [hasInfiniteProjectiveWidth_tensorSquareLibrary_iff,
    satisfiesProductCondition_tensorSquareLibrary_iff,
    satisfiesMonomialCondition_tensorSquareLibrary_iff]

/-- Finite-tower rigidity restricted to libraries in which every
projective unary symmetry is exact. -/
def ExactCharacterFiniteTowerRigidityTarget : Prop :=
  ∀ G : GateLibrary, AllWidthsProjectivelyFinite G →
    HasExactUnaryCharacters G → InStructuralUnion G

theorem finiteTowerRigidityTarget_iff_exactCharacterTarget :
    FiniteTowerRigidityTarget ↔ ExactCharacterFiniteTowerRigidityTarget := by
  constructor
  · intro h G hfinite _
    exact h G hfinite
  · intro h G hfinite
    have hsquare : AllWidthsProjectivelyFinite (tensorSquareLibrary G) :=
      (allWidthsProjectivelyFinite_tensorSquareLibrary_iff G).mpr hfinite
    have hstruct := h (tensorSquareLibrary G) hsquare
      (hasExactUnaryCharacters_tensorSquareLibrary G)
    exact (inStructuralUnion_tensorSquareLibrary_iff G).mp hstruct

end AdditiveDichotomyRebuild.TensorSquareReduction
