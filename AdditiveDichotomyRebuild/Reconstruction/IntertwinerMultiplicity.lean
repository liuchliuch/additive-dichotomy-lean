import AdditiveDichotomyRebuild.Reconstruction.IntertwinerProduct
import AdditiveDichotomyRebuild.Reconstruction.IntertwinerAlgClosed

/-!
# Multiplicity in an isotypic product

For a nonzero finite-dimensional simple module over an algebraically closed
field, the space of intertwiners into a finite product of copies has dimension
equal to the number of copies. An equivariant equivalence with such a product
transports the formula to the given target.
-/
namespace AdditiveDichotomyRebuild.IntertwinerTransport

variable {K G U V W I : Type*} [Field K]
  [AddCommGroup U] [Module K U]
  [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

/-- Postcomposition transports the codomain action, with an explicit inverse. -/
noncomputable def codomainTransport
    (a : G → Module.End K U) (b : G → Module.End K V)
    (c : G → Module.End K W) (e : V ≃ₗ[K] W)
    (he : ∀ g x, e (b g x) = c g (e x)) :
    homSpace a b ≃ₗ[K] homSpace a c where
  toFun f := ⟨e.toLinearMap.comp f.val, by
    intro g x
    change e (f.val (a g x)) = c g (e (f.val x))
    rw [f.property, he]⟩
  invFun f := ⟨e.symm.toLinearMap.comp f.val, by
    intro g x
    change e.symm (f.val (a g x)) = b g (e.symm (f.val x))
    apply e.injective
    simp only [LinearEquiv.apply_symm_apply]
    rw [f.property, he]
    simp⟩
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
    exact e.map_add (f.val x) (h.val x)
  map_smul' r f := by
    apply Subtype.ext
    ext x
    exact e.map_smul r (f.val x)

variable [IsAlgClosed K] [FiniteDimensional K U] [Nontrivial U]

/-- Schur's scalar parametrization is derived, not supplied as a dimension
premise. The resulting coordinates are the actual copy multiplicities. -/
noncomputable def isotypicHomCoordinates
    (a : G → Module.End K U) (ha : invariantSimple a) :
    homSpace a (productAction (I := I) a) ≃ₗ[K] (I → K) :=
  scalarProductHomEquiv a a (scalarEquiv a ha).symm

/-- For an actual finite product of copies of one simple action, Hom dimension
is precisely the number of copies. -/
theorem isotypicHom_finrank [Fintype I]
    (a : G → Module.End K U) (ha : invariantSimple a) :
    Module.finrank K (homSpace a (productAction (I := I) a)) =
      Fintype.card I := by
  rw [(isotypicHomCoordinates (I := I) a ha).finrank_eq]
  simp

/-- Transport the dimension statement to a concrete equivariant model.
The only decomposition input is the displayed actual linear equivalence. -/
theorem modelHom_finrank [Fintype I]
    (a : G → Module.End K U) (ha : invariantSimple a)
    (b : G → Module.End K V) (e : V ≃ₗ[K] (I → U))
    (he : ∀ g x, e (b g x) = productAction a g (e x)) :
    Module.finrank K (homSpace a b) = Fintype.card I := by
  calc
    Module.finrank K (homSpace a b) =
        Module.finrank K (homSpace a (productAction (I := I) a)) :=
      (codomainTransport a b (productAction a) e he).finrank_eq
    _ = Fintype.card I := isotypicHom_finrank a ha

end AdditiveDichotomyRebuild.IntertwinerTransport
