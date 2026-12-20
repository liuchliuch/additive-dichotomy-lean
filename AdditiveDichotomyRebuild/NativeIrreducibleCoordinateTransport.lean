import AdditiveDichotomyRebuild.MultiplicityBellForms
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Actual unitary coordinates preserve the underlying representation

An orthonormal basis of a genuine invariant carrier produces its matrix
representation. The coordinate equivalence intertwines the actual action,
so irreducibility transfers from the original carrier without a supplied
matrix-level irreducibility hypothesis.
-/
namespace AdditiveDichotomyRebuild.NativeIrreducibleCoordinateTransport

noncomputable section
open Representation
set_option backward.isDefEq.respectTransparency false

variable {G V ι : Type*} [Group G] [NormedAddCommGroup V]
  [InnerProductSpace ℂ V] [Fintype ι] [DecidableEq ι]

variable (ρ : Representation ℂ G V)
  (hu : ∀ g x y, inner ℂ (ρ g x) (ρ g y) = inner ℂ x y)

include hu in
/-- A true invariant carrier inherits the original unitary action with its
subspace inner product. -/
theorem subrepresentation_unitary (S : Subrepresentation ρ) :
    ∀ g (x y : S.toSubmodule),
      inner ℂ (S.toRepresentation g x) (S.toRepresentation g y) = inner ℂ x y := by
  intro g x y
  exact hu g x.val y.val

/-- The inverse of the original action is the action of the inverse group
element, not a separately selected inverse matrix. -/
def actionEquiv (g : G) : V ≃ₗ[ℂ] V where
  toLinearMap := ρ g
  invFun := ρ g⁻¹
  left_inv x := by
    change ρ g⁻¹ (ρ g x) = x
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]
    rfl
  right_inv x := by
    change ρ g (ρ g⁻¹ x) = x
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]
    rfl

def actionIsometry (g : G) : V ≃ₗᵢ[ℂ] V :=
  (actionEquiv ρ g).isometryOfInner (hu g)

/-- Literal matrices of the original action in the selected orthonormal
basis form a unitary group representation. -/
def coordinateRepresentation (b : OrthonormalBasis ι ℂ V) :
    G →* Matrix.unitaryGroup ι ℂ where
  toFun g := ⟨LinearMap.toMatrix b.toBasis b.toBasis (ρ g),
    (actionIsometry ρ hu g).toMatrix_mem_unitaryGroup b b⟩
  map_one' := by
    apply Subtype.ext
    change LinearMap.toMatrix b.toBasis b.toBasis (ρ 1) = 1
    rw [map_one]
    exact LinearMap.toMatrix_id _
  map_mul' g h := by
    apply Subtype.ext
    change LinearMap.toMatrix b.toBasis b.toBasis (ρ (g * h)) = _
    rw [map_mul, LinearMap.toMatrix_mul]
    rfl

@[simp] theorem coordinateRepresentation_val (b : OrthonormalBasis ι ℂ V) (g : G) :
    (coordinateRepresentation ρ hu b g).val =
      LinearMap.toMatrix b.toBasis b.toBasis (ρ g) := rfl

/-- The coordinate realization is equivalent to the actual carrier with
its original action. This identifies actions, not just dimensions. -/
def coordinateEquiv (b : OrthonormalBasis ι ℂ V) :
    Representation.Equiv
      (MultiplicityBellForms.representation (coordinateRepresentation ρ hu b)) ρ where
  toLinearEquiv := b.toBasis.equivFun.symm
  isIntertwining' g := by
    apply LinearMap.ext
    intro x
    apply b.toBasis.equivFun.injective
    change b.toBasis.equivFun (b.toBasis.equivFun.symm
      ((LinearMap.toMatrix b.toBasis b.toBasis (ρ g)).mulVec x)) =
      b.toBasis.equivFun (ρ g (b.toBasis.equivFun.symm x))
    rw [LinearEquiv.apply_symm_apply]
    simpa only [← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply] using
      (LinearMap.toMatrix_mulVec_repr b.toBasis b.toBasis
        (ρ g) (b.toBasis.equivFun.symm x))

/-- Irreducibility of a true subrepresentation transfers to its unitary
coordinate matrices through the constructed equivariant equivalence. -/
theorem coordinateRepresentation_irreducible [IsIrreducible ρ]
    (b : OrthonormalBasis ι ℂ V) :
    IsIrreducible
      (MultiplicityBellForms.representation (coordinateRepresentation ρ hu b)) := by
  let R := MultiplicityBellForms.representation (coordinateRepresentation ρ hu b)
  let E : Representation.Equiv R ρ := coordinateEquiv ρ hu b
  apply (irreducible_iff_isSimpleModule_asModule _).mpr
  let F : R.asModule →ₗ[MonoidAlgebra ℂ G] ρ.asModule :=
    IntertwiningMap.equivLinearMapAsModule R ρ E.toIntertwiningMap
  apply IsSimpleModule.congr (N := ρ.asModule)
  exact
    { toFun := E.toLinearEquiv
      invFun := E.toLinearEquiv.symm
      left_inv := E.toLinearEquiv.left_inv
      right_inv := E.toLinearEquiv.right_inv
      map_add' := E.toLinearEquiv.map_add
      map_smul' := F.map_smul }

end
end AdditiveDichotomyRebuild.NativeIrreducibleCoordinateTransport
