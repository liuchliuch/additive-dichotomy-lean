import AdditiveDichotomyRebuild.CanonicalNativeBulk
import AdditiveDichotomyRebuild.NormalizedMultiplicityEvaluation

/-!
# Actual orthonormal coordinates for native invariant subspaces

The rectangular matrix is constructed from a basis of the actual subspace.
Its isometry and range projection equations are derived from the inclusion;
neither equation is an input certificate.
-/
namespace AdditiveDichotomyRebuild.NativeBulkCoordinates

open GateSemantics ProjectiveTower CanonicalNativeBulk ActualUnaryBulkExclusion
open scoped Matrix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

local instance euclideanInner (ι : Type*) [Fintype ι] :
    InnerProductSpace ℂ (EuclideanSpace ℂ ι) := PiLp.innerProductSpace (fun _ : ι => ℂ)

variable {r i : Type*} [Fintype r] [DecidableEq r] [Fintype i] [DecidableEq i]

/-- The literal matrix of inclusion of an actual subspace in orthonormal coordinates. -/
def subspaceMatrix (B : Submodule ℂ (EuclideanSpace ℂ r))
    (b : OrthonormalBasis i ℂ B) : Matrix r i ℂ :=
  LinearMap.toMatrix b.toBasis (EuclideanSpace.basisFun r ℂ).toBasis B.subtype

theorem subspaceMatrix_isometry (B : Submodule ℂ (EuclideanSpace ℂ r))
    (b : OrthonormalBasis i ℂ B) :
    (subspaceMatrix B b).conjTranspose * subspaceMatrix B b = 1 := by
  have h := congrArg (LinearMap.toMatrix b.toBasis b.toBasis)
    B.subtypeₗᵢ.adjoint_comp_self'
  rw [LinearMap.toMatrix_id] at h
  rw [LinearMap.toMatrix_comp b.toBasis (EuclideanSpace.basisFun r ℂ).toBasis b.toBasis,
    LinearMap.toMatrix_adjoint b (EuclideanSpace.basisFun r ℂ)] at h
  exact h

theorem subtype_comp_adjoint (B : Submodule ℂ (EuclideanSpace ℂ r)) :
    B.subtype.comp (LinearMap.adjoint B.subtype) = B.starProjection.toLinearMap := by
  change B.subtypeL.toLinearMap.comp B.subtypeL.adjoint.toLinearMap = _
  rw [B.adjoint_subtypeL]
  rfl

theorem subspaceMatrix_projection (B : Submodule ℂ (EuclideanSpace ℂ r))
    (b : OrthonormalBasis i ℂ B) :
    subspaceMatrix B b * (subspaceMatrix B b).conjTranspose =
      orthogonalProjectionMatrix B := by
  have h := congrArg
    (LinearMap.toMatrix (EuclideanSpace.basisFun r ℂ).toBasis
      (EuclideanSpace.basisFun r ℂ).toBasis) (subtype_comp_adjoint B)
  rw [LinearMap.toMatrix_comp (EuclideanSpace.basisFun r ℂ).toBasis b.toBasis
      (EuclideanSpace.basisFun r ℂ).toBasis,
    LinearMap.toMatrix_adjoint b (EuclideanSpace.basisFun r ℂ)] at h
  exact h

/-- Coordinates indexed by the actual finite dimension, including zero-dimensional bulk. -/
def bulkBasis (G : GateLibrary) (κ : ℝ) (n : ℕ) :
    OrthonormalBasis (Fin (Module.finrank ℂ (bulk G κ n))) ℂ (bulk G κ n) :=
  stdOrthonormalBasis ℂ (bulk G κ n)

def bulkMatrix (G : GateLibrary) (κ : ℝ) (n : ℕ) :
    Matrix (Bits n) (Fin (Module.finrank ℂ (bulk G κ n))) ℂ :=
  subspaceMatrix (bulk G κ n) (bulkBasis G κ n)

theorem bulkMatrix_isometry (G : GateLibrary) (κ : ℝ) (n : ℕ) :
    (bulkMatrix G κ n).conjTranspose * bulkMatrix G κ n = 1 :=
  subspaceMatrix_isometry _ _

theorem bulkMatrix_projection (G : GateLibrary) (κ : ℝ) (n : ℕ) :
    bulkMatrix G κ n * (bulkMatrix G κ n).conjTranspose =
      orthogonalProjectionMatrix (bulk G κ n) :=
  subspaceMatrix_projection _ _

end
end AdditiveDichotomyRebuild.NativeBulkCoordinates
