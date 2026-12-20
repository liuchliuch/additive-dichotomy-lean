import AdditiveDichotomyRebuild.FiniteMomentCommutant
import Mathlib

/-! Ordinary matrix coordinates for an actual homogeneous restriction.
The original equivariant tensor decomposition supplies the ambient basis;
the subgroup restriction is literally a Kronecker product with the identity.
No unitary or polar-decomposition premise is introduced. -/

namespace AdditiveDichotomyRebuild.NativeNormalPRestrictionCoordinates

noncomputable section
open Representation FiniteMomentCommutant
open scoped TensorProduct Kronecker
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

section OrdinaryBasis

variable {G V ι : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
  [Fintype ι] [DecidableEq ι]

/-- Actual invertible coordinate matrices of a representation in an ordinary basis. -/
def coordinateMatrices (σ : Representation ℂ G V) (b : Module.Basis ι ℂ V) :
    G →* (Matrix ι ι ℂ)ˣ :=
  (Units.map (LinearMap.toMatrixAlgEquiv b).toMonoidHom).comp σ.asGroupHom

@[simp] theorem coordinateMatrices_val (σ : Representation ℂ G V)
    (b : Module.Basis ι ℂ V) (g : G) :
    (coordinateMatrices σ b g).val = LinearMap.toMatrix b b (σ g) := rfl

/-- The coordinate equivalence intertwines the actual representation. -/
def basisCoordinateEquiv (σ : Representation ℂ G V) (b : Module.Basis ι ℂ V) :
    Representation.Equiv (matrixRepresentation (coordinateMatrices σ b)) σ where
  toLinearEquiv := b.equivFun.symm
  isIntertwining' g := by
    apply LinearMap.ext
    intro x
    apply b.equivFun.injective
    change b.equivFun (b.equivFun.symm
      ((LinearMap.toMatrix b b (σ g)).mulVec x)) =
      b.equivFun (σ g (b.equivFun.symm x))
    rw [LinearEquiv.apply_symm_apply]
    simpa only [← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply] using
      (LinearMap.toMatrix_mulVec_repr b b (σ g) (b.equivFun.symm x))

/-- Irreducibility transports through the actual ordinary coordinate equivalence. -/
theorem coordinateMatrices_irreducible (σ : Representation ℂ G V)
    [Representation.IsIrreducible σ] (b : Module.Basis ι ℂ V) :
    Representation.IsIrreducible (matrixRepresentation (coordinateMatrices σ b)) := by
  let R := matrixRepresentation (coordinateMatrices σ b)
  let E : Representation.Equiv R σ := basisCoordinateEquiv σ b
  apply (irreducible_iff_isSimpleModule_asModule _).mpr
  let F : R.asModule →ₗ[MonoidAlgebra ℂ G] σ.asModule :=
    IntertwiningMap.equivLinearMapAsModule R σ E.toIntertwiningMap
  apply IsSimpleModule.congr (N := σ.asModule)
  exact
    { toFun := E.toLinearEquiv
      invFun := E.toLinearEquiv.symm
      left_inv := E.toLinearEquiv.left_inv
      right_inv := E.toLinearEquiv.right_inv
      map_add' := E.toLinearEquiv.map_add
      map_smul' := F.map_smul }

end OrdinaryBasis

abbrev Index (V : Type*) [AddCommGroup V] [Module ℂ V] := Fin (Module.finrank ℂ V)

section TensorCoordinates

variable {G H V M : Type*} [Group G]
  [AddCommGroup H] [Module ℂ H]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
  {P : Subgroup G}

/-- The actual irreducible P-action in its selected finite ordinary basis. -/
def simpleMatrices (τ : Representation ℂ P V) :
    P →* (Matrix (Index V) (Index V) ℂ)ˣ :=
  coordinateMatrices τ (Module.finBasis ℂ V)

def simpleCoordinateEquiv (τ : Representation ℂ P V) :
    Representation.Equiv (matrixRepresentation (simpleMatrices τ)) τ :=
  basisCoordinateEquiv τ (Module.finBasis ℂ V)

theorem simpleMatrices_irreducible (τ : Representation ℂ P V)
    [Representation.IsIrreducible τ] :
    Representation.IsIrreducible (matrixRepresentation (simpleMatrices τ)) :=
  coordinateMatrices_irreducible τ (Module.finBasis ℂ V)

variable (σ : Representation ℂ G H) (τ : Representation ℂ P V)
  (E : Representation.Equiv (τ.tprod (Representation.trivial ℂ P M)) (σ.comp P.subtype))

/-- The ambient basis is the literal tensor-product basis carried through E. -/
def ambientBasis : Module.Basis (Index V × Index M) ℂ H :=
  ((Module.finBasis ℂ V).tensorProduct (Module.finBasis ℂ M)).map E.toLinearEquiv

def ambientMatrices : G →* (Matrix (Index V × Index M) (Index V × Index M) ℂ)ˣ :=
  coordinateMatrices σ (ambientBasis σ τ E)

/-- Coordinates to the original ambient carrier, without an isometry assumption. -/
def coordinateLinearEquiv : (Index V × Index M → ℂ) ≃ₗ[ℂ] H :=
  (ambientBasis σ τ E).equivFun.symm

/-- The full ambient representation is equivalent to the constructed matrix action. -/
def ambientCoordinateEquiv :
    Representation.Equiv (matrixRepresentation (ambientMatrices σ τ E)) σ :=
  basisCoordinateEquiv σ (ambientBasis σ τ E)

theorem coordinate_intertwines (g : G) (x : Index V × Index M → ℂ) :
    coordinateLinearEquiv σ τ E ((ambientMatrices σ τ E g).val.mulVec x) =
      σ g (coordinateLinearEquiv σ τ E x) := by
  exact congrArg (fun f => f x) ((ambientCoordinateEquiv σ τ E).isIntertwining' g)

/-- The actual subgroup matrices are exactly τ'(p) tensor the identity on
the selected multiplicity coordinates. -/
theorem restriction_matrix (p : P) :
    (ambientMatrices σ τ E p.val).val =
      (simpleMatrices τ p).val ⊗ₖ (1 : Matrix (Index M) (Index M) ℂ) := by
  change LinearMap.toMatrix (ambientBasis σ τ E) (ambientBasis σ τ E) (σ p.val) =
    LinearMap.toMatrix (Module.finBasis ℂ V) (Module.finBasis ℂ V) (τ p) ⊗ₖ 1
  rw [ambientBasis, LinearMap.toMatrix_map_left, LinearMap.toMatrix_map_right]
  have hconj : E.toLinearEquiv.symm.toLinearMap ∘ₗ
      (σ p.val ∘ₗ E.toLinearEquiv.toLinearMap) =
        (τ.tprod (Representation.trivial ℂ P M)) p := by
    apply LinearMap.ext
    intro x
    have he := congrArg (fun f => f x) (E.isIntertwining' p)
    change E ((τ.tprod (Representation.trivial ℂ P M)) p x) = σ p.val (E x) at he
    change E.toLinearEquiv.symm (σ p.val (E x)) = _
    rw [← he]
    exact E.toLinearEquiv.symm_apply_apply _
  rw [hconj, Representation.tprod_apply]
  change LinearMap.toMatrix _ _ (TensorProduct.map (τ p) LinearMap.id) = _
  rw [TensorProduct.toMatrix_map, LinearMap.toMatrix_id]

theorem ambient_character (g : G) :
    Matrix.trace (ambientMatrices σ τ E g).val = σ.character g := by
  simpa only [matrixRepresentation_character, matrixValue] using
    congrFun (Representation.char_iso (ambientCoordinateEquiv σ τ E)) g

end TensorCoordinates
end
end AdditiveDichotomyRebuild.NativeNormalPRestrictionCoordinates
