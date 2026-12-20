import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Transport of intertwiners in the source

Precomposition with an equivariant linear equivalence gives a linear
equivalence of intertwiner spaces and preserves their dimension.
-/
namespace AdditiveDichotomyRebuild.IntertwinerTransport

variable {K G U W V : Type*} [Field K]
  [AddCommGroup U] [Module K U]
  [AddCommGroup W] [Module K W]
  [AddCommGroup V] [Module K V]

/-- Actual simultaneous intertwining equations form a linear subspace. -/
def homSpace (a : G → Module.End K U) (b : G → Module.End K V) :
    Submodule K (U →ₗ[K] V) where
  carrier := {f | ∀ g x, f (a g x) = b g (f x)}
  zero_mem' := by simp
  add_mem' := by
    intro f h hf hh g x
    simp only [LinearMap.add_apply, map_add]
    rw [hf, hh]
  smul_mem' := by
    intro c f hf g x
    simp only [LinearMap.smul_apply, map_smul]
    rw [hf]

@[simp] theorem mem_homSpace (a : G → Module.End K U)
    (b : G → Module.End K V) (f : U →ₗ[K] V) :
    f ∈ homSpace a b ↔ ∀ g x, f (a g x) = b g (f x) := Iff.rfl

/-- Precomposition by an actual equivariant isomorphism, with an explicit
inverse. No equality of multiplicities is assumed. -/
noncomputable def transport
    (a : G → Module.End K U) (c : G → Module.End K W)
    (b : G → Module.End K V) (e : U ≃ₗ[K] W)
    (he : ∀ g x, e (a g x) = c g (e x)) :
    homSpace c b ≃ₗ[K] homSpace a b where
  toFun f := ⟨f.val.comp e.toLinearMap, by
    intro g x
    change f.val (e (a g x)) = b g (f.val (e x))
    rw [he]
    exact f.property g (e x)⟩
  invFun f := ⟨f.val.comp e.symm.toLinearMap, by
    intro g x
    change f.val (e.symm (c g x)) = b g (f.val (e.symm x))
    have h : e.symm (c g x) = a g (e.symm x) := by
      apply e.injective
      simpa using (he g (e.symm x)).symm
    rw [h]
    exact f.property g (e.symm x)⟩
  left_inv f := by
    apply Subtype.ext
    ext x
    simp
  right_inv f := by
    apply Subtype.ext
    ext x
    simp
  map_add' f h := by
    apply Subtype.ext
    ext x
    rfl
  map_smul' r f := by
    apply Subtype.ext
    ext x
    rfl

/-- A dimension consequence of the constructed map, not an input premise. -/
theorem homSpace_finrank_eq
    (a : G → Module.End K U) (c : G → Module.End K W)
    (b : G → Module.End K V) (e : U ≃ₗ[K] W)
    (he : ∀ g x, e (a g x) = c g (e x)) :
    Module.finrank K (homSpace c b) = Module.finrank K (homSpace a b) :=
  (transport a c b e he).finrank_eq

end AdditiveDichotomyRebuild.IntertwinerTransport
