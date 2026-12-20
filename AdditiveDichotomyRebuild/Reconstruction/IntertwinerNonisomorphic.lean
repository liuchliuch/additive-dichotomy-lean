import AdditiveDichotomyRebuild.Reconstruction.IntertwinerSimple
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Intertwiners between nonisomorphic simple actions

A nonzero intertwiner between simple actions is an equivariant linear
equivalence. If the actions are inequivalent, their intertwiner space has
dimension zero.
-/
namespace AdditiveDichotomyRebuild.IntertwinerTransport

variable {K G U V : Type*} [Field K]
  [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]

/-- Actual equivalence of the two displayed actions. -/
def actionEquivalent (a : G → Module.End K U) (b : G → Module.End K V) : Prop :=
  ∃ e : U ≃ₗ[K] V, ∀ g x, e (a g x) = b g (e x)

/-- A nonzero map, rather than a supplied isomorphism, forces equivalence. -/
theorem actionEquivalent_of_nonzero_hom
    (a : G → Module.End K U) (b : G → Module.End K V)
    (ha : invariantSimple a) (hb : invariantSimple b)
    (f : homSpace a b) (hf : f.val ≠ 0) : actionEquivalent a b := by
  exact ⟨nonzeroIntertwinerEquiv a b ha hb f hf,
    nonzeroIntertwinerEquiv_equivariant a b ha hb f hf⟩

/-- All off-diagonal intertwining maps vanish. -/
theorem hom_eq_zero_of_not_equivalent
    (a : G → Module.End K U) (b : G → Module.End K V)
    (ha : invariantSimple a) (hb : invariantSimple b)
    (hne : ¬ actionEquivalent a b) (f : homSpace a b) : f = 0 := by
  apply Subtype.ext
  by_contra hf
  exact hne (actionEquivalent_of_nonzero_hom a b ha hb f hf)

/-- Equality with bottom is proved as equality of concrete subspaces. -/
theorem homSpace_eq_bot_of_not_equivalent
    (a : G → Module.End K U) (b : G → Module.End K V)
    (ha : invariantSimple a) (hb : invariantSimple b)
    (hne : ¬ actionEquivalent a b) : homSpace a b = ⊥ := by
  apply le_antisymm
  · intro f hf
    have h := hom_eq_zero_of_not_equivalent a b ha hb hne ⟨f, hf⟩
    have hz : f = 0 := congrArg Subtype.val h
    simpa only [Submodule.mem_bot] using hz
  · exact bot_le

/-- No assumption about dimensions is used to derive the zero dimension. -/
theorem homSpace_finrank_zero_of_not_equivalent
    (a : G → Module.End K U) (b : G → Module.End K V)
    (ha : invariantSimple a) (hb : invariantSimple b)
    (hne : ¬ actionEquivalent a b) : Module.finrank K (homSpace a b) = 0 := by
  rw [homSpace_eq_bot_of_not_equivalent a b ha hb hne]
  simp

end AdditiveDichotomyRebuild.IntertwinerTransport
