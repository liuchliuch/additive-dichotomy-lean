import AdditiveDichotomyRebuild.Reconstruction.IntertwinerTransport
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Intertwiners into a product

Taking coordinates identifies the space of intertwiners into a product of
copies of an action with the corresponding product of intertwiner spaces.
-/
namespace AdditiveDichotomyRebuild.IntertwinerTransport

variable {K G U V I : Type*} [Field K]
  [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]

/-- Coordinatewise action on an actual product of copies. -/
def productAction (b : G → Module.End K V) (g : G) :
    Module.End K (I → V) where
  toFun v i := b g (v i)
  map_add' v w := by ext i; exact map_add (b g) (v i) (w i)
  map_smul' r v := by ext i; exact map_smul (b g) r (v i)

/-- A product-valued intertwiner is exactly a family of intertwiners.
Both directions are defined by actual coordinate maps. -/
def productHomEquiv (a : G → Module.End K U)
    (b : G → Module.End K V) :
    homSpace a (productAction (I := I) b) ≃ₗ[K] (I → homSpace a b) where
  toFun f i := ⟨{
    toFun := fun u => f.val u i
    map_add' := by intro u v; exact congrFun (map_add f.val u v) i
    map_smul' := by intro r u; exact congrFun (map_smul f.val r u) i
    }, by
      intro g u
      exact congrFun (f.property g u) i⟩
  invFun f := ⟨{
    toFun := fun u i => (f i).val u
    map_add' := by intro u v; ext i; exact map_add (f i).val u v
    map_smul' := by intro r u; ext i; exact map_smul (f i).val r u
    }, by
      intro g u
      funext i
      exact (f i).property g u⟩
  left_inv f := by
    apply Subtype.ext
    ext u i
    rfl
  right_inv f := by
    funext i
    apply Subtype.ext
    ext u
    rfl
  map_add' f h := by
    funext i
    apply Subtype.ext
    ext u
    rfl
  map_smul' r f := by
    funext i
    apply Subtype.ext
    ext u
    rfl

/-- The dimension identity follows from the displayed linear equivalence. -/
theorem productHom_finrank (a : G → Module.End K U)
    (b : G → Module.End K V) :
    Module.finrank K (homSpace a (productAction (I := I) b)) =
      Module.finrank K (I → homSpace a b) :=
  (productHomEquiv (I := I) a b).finrank_eq

/-- A supplied one-dimensional self-Hom model is transported coordinatewise.
The Schur input is explicit and is not asserted for arbitrary actions. -/
def scalarProductHomEquiv (a : G → Module.End K U)
    (b : G → Module.End K V) (s : homSpace a b ≃ₗ[K] K) :
    homSpace a (productAction (I := I) b) ≃ₗ[K] (I → K) :=
  (productHomEquiv a b).trans {
    toFun := fun f i => s (f i)
    invFun := fun f i => s.symm (f i)
    left_inv := by intro f; funext i; exact s.symm_apply_apply (f i)
    right_inv := by intro f; funext i; exact s.apply_symm_apply (f i)
    map_add' := by intro f h; funext i; exact s.map_add (f i) (h i)
    map_smul' := by intro r f; funext i; exact s.map_smul r (f i)
  }

end AdditiveDichotomyRebuild.IntertwinerTransport
