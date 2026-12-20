import AdditiveDichotomyRebuild.SkewHermitianLieDecomposition
import AdditiveDichotomyRebuild.PerfectBracketCoordinates
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Normed.Group.Submodule

/-! Fixed bounded bracket coordinates for actual skew-Hermitian derived
ideals, using the inherited Euclidean operator norm and no coordinate oracle. -/
namespace AdditiveDichotomyRebuild.SkewHermitianDerivedCoordinates

open PositiveInvariantLieDecomposition
open scoped BigOperators Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] LieRing.ofAssociativeRing

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ

local instance matrixLieNormed (L : LieSubalgebra ℝ Mat) : NormedAddCommGroup L :=
  inferInstanceAs (NormedAddCommGroup L.toSubmodule)

local instance matrixLieNormedSpace (L : LieSubalgebra ℝ Mat) : NormedSpace ℝ L :=
  inferInstanceAs (NormedSpace ℝ L.toSubmodule)

local instance derivedNormed (L : LieSubalgebra ℝ Mat) : NormedAddCommGroup (derived L) :=
  inferInstanceAs (NormedAddCommGroup (derived L).toSubmodule)

local instance derivedNormedSpace (L : LieSubalgebra ℝ Mat) : NormedSpace ℝ (derived L) :=
  inferInstanceAs (NormedSpace ℝ (derived L).toSubmodule)

def derivedBracket (L : LieSubalgebra ℝ Mat) :
    derived L →ₗ[ℝ] derived L →ₗ[ℝ] derived L :=
  (LieAlgebra.ad ℝ (derived L)).toLinearMap

@[simp] theorem derivedBracket_apply (L : LieSubalgebra ℝ Mat) (X Y : derived L) :
    derivedBracket L X Y = ⁅X,Y⁆ := rfl

/-- Any fixed finite basis of the actual derived ideal has a single
continuous bracket coefficient map with a uniform operator-norm bound. -/
theorem exists_bounded_bracket_coordinates (L : LieSubalgebra ℝ Mat)
    (hL : ∀ X ∈ L, X.conjTranspose = -X)
    {κ : Type*} [Fintype κ] (b : Module.Basis κ ℝ (derived L)) :
    ∃ (c : derived L →L[ℝ] (κ × κ → ℝ)) (C : ℝ), 0 < C ∧
      (∀ X : derived L, (∑ p, c X p • ⁅b p.1, b p.2⁆) = X) ∧
      (∀ (X : derived L) (p : κ × κ), |c X p| ≤ C * ‖X‖) := by
  have hp : Submodule.span ℝ
      (Set.range (fun p : derived L × derived L => derivedBracket L p.1 p.2)) = ⊤ :=
    SkewHermitianLieDecomposition.derived_perfect_span L hL
  simpa only [derivedBracket_apply] using
    PerfectBracketCoordinates.exists_bounded_bracket_coordinates b (derivedBracket L) hp

end
end AdditiveDichotomyRebuild.SkewHermitianDerivedCoordinates
