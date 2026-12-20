import AdditiveDichotomyRebuild.Reconstruction.IntertwinerMultiplicity
import AdditiveDichotomyRebuild.Reconstruction.IntertwinerNonisomorphic
import AdditiveDichotomyRebuild.Reconstruction.IsotypicActualClasses
import AdditiveDichotomyRebuild.Reconstruction.IsotypicProjectionDetection

/-! Over an algebraically closed field, the dimension of the intertwiner space
from a nonzero simple module to a finite product of simple modules counts the
factors isomorphic to the source. The modules are finite-dimensional, and the
product description is supplied by an equivariant equivalence when the target
is given in other coordinates. -/
namespace AdditiveDichotomyRebuild.IntertwinerTransport
open IsotypicFiberGrouping
attribute [local instance] Classical.propDecidable
variable {K G I U W : Type*} [Field K]
  [AddCommGroup U] [Module K U] [AddCommGroup W] [Module K W]
variable (V : I → Type*) [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]

/-- A heterogeneous version of productHomEquiv, using literal projections. -/
def dependentHomEquiv (a : G → Module.End K U)
    (b : ∀ i, G → Module.End K (V i)) :
    homSpace a (coordinateAction V b) ≃ₗ[K] (∀ i, homSpace a (b i)) where
  toFun f := IsotypicProjectionDetection.coordinateHom V a b f
  invFun f := ⟨{
    toFun := fun x i => (f i).val x
    map_add' := by intro x y; funext i; exact map_add (f i).val x y
    map_smul' := by intro c x; funext i; exact map_smul (f i).val c x
  }, by intro g x; funext i; exact (f i).property g x⟩
  left_inv f := by apply Subtype.ext; ext x i; rfl
  right_inv f := by funext i; apply Subtype.ext; ext x; rfl
  map_add' f q := by funext i; apply Subtype.ext; ext x; rfl
  map_smul' c f := by funext i; apply Subtype.ext; ext x; rfl

/-- Diagonal entries have dimension one by Schur; off-diagonal entries zero.
The predicate is existence of an actual equivariant linear equivalence. -/
theorem simpleHom_finrank_indicator [IsAlgClosed K] [FiniteDimensional K U]
    [Nontrivial U] (a : G → Module.End K U) (c : G → Module.End K W)
    (ha : invariantSimple a) (hc : invariantSimple c) :
    Module.finrank K (homSpace a c) =
      if actionEquivalent a c then 1 else 0 := by
  classical
  by_cases h : actionEquivalent a c
  · obtain ⟨e, he⟩ := h
    rw [if_pos ⟨e, he⟩, ← (codomainTransport a a c e he).finrank_eq]
    exact commutant_finrank_one a ha
  · rw [if_neg h]
    exact homSpace_finrank_zero_of_not_equivalent a c ha hc h

/-- Count all and only coordinates in the source's actual isomorphism class. -/
theorem dependentHom_finrank_fiber [Fintype I] [IsAlgClosed K]
    [FiniteDimensional K U] [Nontrivial U] [∀ i, FiniteDimensional K (V i)]
    (a : G → Module.End K U) (b : ∀ i, G → Module.End K (V i))
    (ha : invariantSimple a) (hb : ∀ i, invariantSimple (b i)) :
    Module.finrank K (homSpace a (coordinateAction V b)) =
      Fintype.card {i // actionEquivalent a (b i)} := by
  classical
  rw [(dependentHomEquiv V a b).finrank_eq, Module.finrank_pi_fintype]
  simp_rw [simpleHom_finrank_indicator a _ ha (hb _)]
  simp only [Fintype.card_subtype, Finset.card_filter]

/-- At a selected coordinate, the fiber is exactly the quotient label fiber,
not a separately supplied multiplicity or a hypothetical class label. -/
theorem dependentHom_finrank_class [Fintype I] [IsAlgClosed K]
    [∀ i, FiniteDimensional K (V i)] [∀ i, Nontrivial (V i)]
    (b : ∀ i, G → Module.End K (V i))
    (hb : ∀ i, invariantSimple (b i)) (j : I) :
    Module.finrank K (homSpace (b j) (coordinateAction V b)) =
      Fintype.card {i // IsotypicActualClasses.label V b i =
        IsotypicActualClasses.label V b j} := by
  classical
  rw [dependentHom_finrank_fiber V (b j) b (hb j) hb]
  apply Fintype.card_congr
  refine Equiv.subtypeEquivRight (fun i => ?_)
  rw [IsotypicActualClasses.label_eq_iff]
  constructor
  · intro h
    exact IsotypicActualClasses.iso_symm V b h
  · intro h
    exact IsotypicActualClasses.iso_symm V b h

/-- Transport the concrete fiber count to an actual supplied decomposition.
Existence and equivariance of E must come from the constructed decomposition;
this interface must not be reported as a proof that such E exists. -/
theorem modelHom_finrank_fiber [Fintype I] [IsAlgClosed K]
    [FiniteDimensional K U] [Nontrivial U] [∀ i, FiniteDimensional K (V i)]
    (a : G → Module.End K U) (b : ∀ i, G → Module.End K (V i))
    (ha : invariantSimple a) (hb : ∀ i, invariantSimple (b i))
    (c : G → Module.End K W) (E : W ≃ₗ[K] (∀ i, V i))
    (hE : ∀ g x, E (c g x) = coordinateAction V b g (E x)) :
    Module.finrank K (homSpace a c) =
      Fintype.card {i // actionEquivalent a (b i)} := by
  rw [(codomainTransport a c (coordinateAction V b) E hE).finrank_eq]
  exact dependentHom_finrank_fiber V a b ha hb

end AdditiveDichotomyRebuild.IntertwinerTransport
