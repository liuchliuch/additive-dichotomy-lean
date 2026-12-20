import AdditiveDichotomyRebuild.Reconstruction.IntertwinerTransport

/-!
# The kernel and image argument in Schur's lemma

The kernel and image of an intertwiner are invariant under the source and
target actions, respectively. For simple actions a nonzero intertwiner
therefore induces an equivariant linear equivalence.
-/
namespace AdditiveDichotomyRebuild.IntertwinerTransport

variable {K G U V : Type*} [Field K]
  [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]

/-- Simultaneous invariance under the displayed linear operators. -/
def invariant (a : G → Module.End K U) (S : Submodule K U) : Prop :=
  ∀ g x, x ∈ S → a g x ∈ S

/-- Only the zero and whole subspaces are invariant. Nontriviality of the
space is kept separate when a full irreducible-representation API is used. -/
def invariantSimple (a : G → Module.End K U) : Prop :=
  ∀ S : Submodule K U, invariant a S → S = ⊥ ∨ S = ⊤

theorem intertwiner_kernel_invariant
    (a : G → Module.End K U) (b : G → Module.End K V)
    (f : homSpace a b) : invariant a (LinearMap.ker f.val) := by
  intro g x hx
  change f.val (a g x) = 0
  rw [f.property g x]
  change f.val x = 0 at hx
  rw [hx, map_zero]

theorem intertwiner_range_invariant
    (a : G → Module.End K U) (b : G → Module.End K V)
    (f : homSpace a b) : invariant b (LinearMap.range f.val) := by
  intro g y hy
  rcases hy with ⟨x, rfl⟩
  exact ⟨a g x, f.property g x⟩

/-- A nonzero intertwiner has trivial kernel when its source is simple. -/
theorem nonzero_intertwiner_injective
    (a : G → Module.End K U) (b : G → Module.End K V)
    (ha : invariantSimple a) (f : homSpace a b) (hf : f.val ≠ 0) :
    Function.Injective f.val := by
  rcases ha (LinearMap.ker f.val) (intertwiner_kernel_invariant a b f) with hk | hk
  · intro x y hxy
    have h : x - y ∈ LinearMap.ker f.val := by
      change f.val (x - y) = 0
      rw [map_sub, hxy, sub_self]
    rw [hk] at h
    exact sub_eq_zero.mp h
  · exfalso
    apply hf
    ext x
    have h : x ∈ LinearMap.ker f.val := by rw [hk]; trivial
    exact h

/-- A nonzero intertwiner is onto when its target is simple. -/
theorem nonzero_intertwiner_surjective
    (a : G → Module.End K U) (b : G → Module.End K V)
    (hb : invariantSimple b) (f : homSpace a b) (hf : f.val ≠ 0) :
    Function.Surjective f.val := by
  rcases hb (LinearMap.range f.val) (intertwiner_range_invariant a b f) with hr | hr
  · exfalso
    apply hf
    ext x
    have h : f.val x ∈ LinearMap.range f.val := ⟨x, rfl⟩
    rw [hr] at h
    exact h
  · intro y
    have h : y ∈ LinearMap.range f.val := by rw [hr]; trivial
    exact h

/-- The isomorphism is constructed from the preceding kernel/range proofs. -/
noncomputable def nonzeroIntertwinerEquiv
    (a : G → Module.End K U) (b : G → Module.End K V)
    (ha : invariantSimple a) (hb : invariantSimple b)
    (f : homSpace a b) (hf : f.val ≠ 0) : U ≃ₗ[K] V :=
  LinearEquiv.ofBijective f.val
    ⟨nonzero_intertwiner_injective a b ha f hf,
      nonzero_intertwiner_surjective a b hb f hf⟩

theorem nonzeroIntertwinerEquiv_equivariant
    (a : G → Module.End K U) (b : G → Module.End K V)
    (ha : invariantSimple a) (hb : invariantSimple b)
    (f : homSpace a b) (hf : f.val ≠ 0) (g : G) (x : U) :
    nonzeroIntertwinerEquiv a b ha hb f hf (a g x) =
      b g (nonzeroIntertwinerEquiv a b ha hb f hf x) :=
  f.property g x

end AdditiveDichotomyRebuild.IntertwinerTransport
