import AdditiveDichotomyRebuild.Reconstruction.IsotypicFiberGrouping

/-! Equivariant isomorphism defines the labels of an indexed family of linear
actions. Regrouping the product by these isomorphism classes gives an
equivariant linear equivalence. -/
namespace AdditiveDichotomyRebuild.IsotypicActualClasses
open IsotypicFiberGrouping
variable {K I G : Type*} [Field K]
variable (V : I → Type*) [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
variable (a : ∀ i, G → Module.End K (V i))

def IsoRel (i j : I) : Prop :=
  ∃ e : V i ≃ₗ[K] V j, ∀ g x, e (a i g x) = a j g (e x)

theorem iso_refl (i : I) : IsoRel V a i i :=
  ⟨LinearEquiv.refl K (V i), fun _ _ => rfl⟩

theorem iso_symm {i j : I} (h : IsoRel V a i j) : IsoRel V a j i := by
  rcases h with ⟨e, he⟩
  refine ⟨e.symm, ?_⟩
  intro g x
  apply e.injective
  simpa using (he g (e.symm x)).symm

theorem iso_trans {i j k : I} (h : IsoRel V a i j)
    (h' : IsoRel V a j k) : IsoRel V a i k := by
  rcases h with ⟨e, he⟩
  rcases h' with ⟨f, hf⟩
  refine ⟨e.trans f, ?_⟩
  intro g x
  change f (e (a i g x)) = a k g (f (e x))
  rw [he, hf]

def isoSetoid : Setoid I where
  r := IsoRel V a
  iseqv := ⟨iso_refl V a, iso_symm V a, iso_trans V a⟩

abbrev Class := Quotient (isoSetoid V a)
def label (i : I) : Class V a := Quotient.mk (isoSetoid V a) i

theorem label_eq_iff (i j : I) : label V a i = label V a j ↔ IsoRel V a i j := by
  constructor
  · exact Quotient.exact
  · intro h
    exact Quotient.sound h

noncomputable def regroup :
    (∀ i, V i) ≃ₗ[K] (∀ c : Class V a,
      ∀ i : {i // label V a i = c}, V i.val) := groupBy V (label V a)

theorem regroup_equivariant (g : G) (x : ∀ i, V i) :
    regroup V a (coordinateAction V a g x) =
      fiberAction V (label V a) a g (regroup V a x) := rfl

end AdditiveDichotomyRebuild.IsotypicActualClasses
