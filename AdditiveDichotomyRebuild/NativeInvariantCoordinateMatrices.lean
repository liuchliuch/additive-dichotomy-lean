import AdditiveDichotomyRebuild.NativeBulkCoordinates
import AdditiveDichotomyRebuild.NativeIrreducibleCoordinateTransport

/-!
# Coordinate matrices of actual invariant inclusions

The intertwining equations below come from the literal inclusions of
invariant subspaces. For a nested pair the rectangular matrix is the matrix
of the actual inclusion in the two chosen orthonormal bases; its Gram matrix
is the identity by preservation of the inherited inner product.
-/
namespace AdditiveDichotomyRebuild.NativeInvariantCoordinateMatrices

open Representation NativeBulkCoordinates NativeIrreducibleCoordinateTransport
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

local instance euclideanInner (ι : Type*) [Fintype ι] :
    InnerProductSpace ℂ (EuclideanSpace ℂ ι) := PiLp.innerProductSpace (fun _ : ι => ℂ)

variable {G r v m : Type*} [Group G]
  [Fintype r] [DecidableEq r] [Fintype v] [DecidableEq v]
  [Fintype m] [DecidableEq m]
variable (ρ : Representation ℂ G (EuclideanSpace ℂ r))
  (hu : ∀ g x y, inner ℂ (ρ g x) (ρ g y) = inner ℂ x y)

/-- The physical inclusion intertwines the actual restricted action. -/
theorem subspaceMatrix_intertwines (S : Subrepresentation ρ)
    (b : OrthonormalBasis v ℂ S.toSubmodule) (g : G) :
    LinearMap.toMatrix (EuclideanSpace.basisFun r ℂ).toBasis
        (EuclideanSpace.basisFun r ℂ).toBasis (ρ g) * subspaceMatrix S.toSubmodule b =
      subspaceMatrix S.toSubmodule b *
        (coordinateRepresentation S.toRepresentation (subrepresentation_unitary ρ hu S) b g).val := by
  have hlin : (ρ g).comp S.toSubmodule.subtype =
      S.toSubmodule.subtype.comp (S.toRepresentation g) := by
    ext x
    rfl
  have h := congrArg
    (LinearMap.toMatrix b.toBasis (EuclideanSpace.basisFun r ℂ).toBasis) hlin
  rw [LinearMap.toMatrix_comp b.toBasis (EuclideanSpace.basisFun r ℂ).toBasis
      (EuclideanSpace.basisFun r ℂ).toBasis,
    LinearMap.toMatrix_comp b.toBasis b.toBasis
      (EuclideanSpace.basisFun r ℂ).toBasis] at h
  exact h

/-- The inclusion is between the original carriers, not between unrelated
spaces of equal dimension. -/
def nestedInclusion (P B : Subrepresentation ρ) (hle : P ≤ B) :
    P.toSubmodule →ₗ[ℂ] B.toSubmodule :=
  Submodule.inclusion (show P.toSubmodule ≤ B.toSubmodule from hle)

def nestedIsometry (P B : Subrepresentation ρ) (hle : P ≤ B) :
    P.toSubmodule →ₗᵢ[ℂ] B.toSubmodule :=
  (nestedInclusion ρ P B hle).isometryOfInner (fun _ _ => rfl)

/-- Literal rectangular matrix of a true nested invariant inclusion. -/
def nestedMatrix (P B : Subrepresentation ρ) (hle : P ≤ B)
    (pb : OrthonormalBasis m ℂ P.toSubmodule)
    (bb : OrthonormalBasis v ℂ B.toSubmodule) : Matrix v m ℂ :=
  LinearMap.toMatrix pb.toBasis bb.toBasis (nestedInclusion ρ P B hle)

theorem nestedMatrix_isometry (P B : Subrepresentation ρ) (hle : P ≤ B)
    (pb : OrthonormalBasis m ℂ P.toSubmodule)
    (bb : OrthonormalBasis v ℂ B.toSubmodule) :
    (nestedMatrix ρ P B hle pb bb).conjTranspose * nestedMatrix ρ P B hle pb bb = 1 := by
  have h := congrArg (LinearMap.toMatrix pb.toBasis pb.toBasis)
    (nestedIsometry ρ P B hle).adjoint_comp_self'
  rw [LinearMap.toMatrix_id] at h
  rw [LinearMap.toMatrix_comp pb.toBasis bb.toBasis pb.toBasis,
    LinearMap.toMatrix_adjoint pb bb] at h
  exact h

theorem nestedMatrix_intertwines (P B : Subrepresentation ρ) (hle : P ≤ B)
    (pb : OrthonormalBasis m ℂ P.toSubmodule)
    (bb : OrthonormalBasis v ℂ B.toSubmodule) (g : G) :
    (coordinateRepresentation B.toRepresentation (subrepresentation_unitary ρ hu B) bb g).val *
        nestedMatrix ρ P B hle pb bb =
      nestedMatrix ρ P B hle pb bb *
        (coordinateRepresentation P.toRepresentation (subrepresentation_unitary ρ hu P) pb g).val := by
  have hlin : (B.toRepresentation g).comp (nestedInclusion ρ P B hle) =
      (nestedInclusion ρ P B hle).comp (P.toRepresentation g) := by
    ext x
    rfl
  have h := congrArg (LinearMap.toMatrix pb.toBasis bb.toBasis) hlin
  rw [LinearMap.toMatrix_comp pb.toBasis bb.toBasis bb.toBasis,
    LinearMap.toMatrix_comp pb.toBasis pb.toBasis bb.toBasis] at h
  exact h

/-- The two-stage coordinate inclusion equals the direct physical inclusion. -/
theorem subspaceMatrix_mul_nestedMatrix (P B : Subrepresentation ρ) (hle : P ≤ B)
    (pb : OrthonormalBasis m ℂ P.toSubmodule)
    (bb : OrthonormalBasis v ℂ B.toSubmodule) :
    subspaceMatrix B.toSubmodule bb * nestedMatrix ρ P B hle pb bb =
      subspaceMatrix P.toSubmodule pb := by
  have hlin : B.toSubmodule.subtype.comp (nestedInclusion ρ P B hle) =
      P.toSubmodule.subtype := by
    ext x
    rfl
  have h := congrArg
    (LinearMap.toMatrix pb.toBasis (EuclideanSpace.basisFun r ℂ).toBasis) hlin
  rw [LinearMap.toMatrix_comp pb.toBasis bb.toBasis
    (EuclideanSpace.basisFun r ℂ).toBasis] at h
  exact h

end
end AdditiveDichotomyRebuild.NativeInvariantCoordinateMatrices
