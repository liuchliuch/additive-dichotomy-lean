import AdditiveDichotomyRebuild.Reconstruction.NormalSimpleExists
import AdditiveDichotomyRebuild.Reconstruction.NormalFiniteOrbitChain

/-!
# A direct-sum chain for restriction to a normal subgroup

For a nonzero finite-dimensional irreducible representation, choose a simple
submodule of minimal positive dimension for the normal subgroup. Adjoining
finitely many translates in direct sum gives a chain from the zero subspace to
the whole space.
-/
namespace AdditiveDichotomyRebuild.NormalInvariantTransport

variable {K G V : Type*} [Field K] [Group G]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- An irreducible nonzero ambient action has a finite direct-extension
chain of conjugates of one actual simple normal constituent. -/
theorem exists_normal_restriction_chain [Nontrivial V]
    (ρ : G →* (V ≃ₗ[K] V)) (H : Subgroup G)
    (hnormal : ∀ g h : G, h ∈ H → g * h * g⁻¹ ∈ H)
    (hirr : IsSimpleInvariant ρ (⊤ : Subgroup G) (⊤ : Submodule K V)) :
    ∃ P : Submodule K V, IsSimpleInvariant ρ H P ∧
      ∃ gs : List G, OrbitDirectChain ρ P ⊥ gs ⊤ := by
  obtain ⟨P, hP⟩ := exists_simple_invariant ρ H
  exact ⟨P, hP, exists_finite_orbit_direct_chain_from_bot ρ H hnormal hirr P hP⟩

end AdditiveDichotomyRebuild.NormalInvariantTransport
