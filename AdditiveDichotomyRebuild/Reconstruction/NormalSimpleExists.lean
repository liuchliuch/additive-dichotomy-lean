import AdditiveDichotomyRebuild.Reconstruction.NormalSimpleTransport
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic

/-!
# Existence of simple invariant subspaces

In a finite-dimensional representation, every nonzero `H`-invariant subspace
contains a simple one. Choose a nonzero invariant subspace of least dimension
inside it. The argument works for any subgroup `H` and requires no
semisimplicity assumption.
-/
namespace AdditiveDichotomyRebuild.NormalInvariantTransport

variable {K G V : Type*} [Field K] [Group G]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- Every nonzero invariant subspace contains a simple invariant subspace. -/
theorem exists_simple_invariant_le
    (ρ : G →* (V ≃ₗ[K] V)) (H : Subgroup G)
    (S : Submodule K V) (hS : IsInvariant ρ H S) (hne : S ≠ ⊥) :
    ∃ P : Submodule K V, P ≤ S ∧ IsSimpleInvariant ρ H P := by
  classical
  let D : ℕ → Prop := fun n => ∃ P : Submodule K V,
    P ≤ S ∧ IsInvariant ρ H P ∧ P ≠ ⊥ ∧ Module.finrank K P = n
  have hex : ∃ n, D n := ⟨Module.finrank K S, S, le_rfl, hS, hne, rfl⟩
  obtain ⟨P, hPS, hP, hPne, hdim⟩ := Nat.find_spec hex
  refine ⟨P, hPS, hP, hPne, ?_⟩
  intro Q hQ hQP
  by_cases hzero : Q = ⊥
  · exact Or.inl hzero
  · right
    have hminimal : Nat.find hex ≤ Module.finrank K Q :=
      Nat.find_min' hex ⟨Q, hQP.trans hPS, hQ, hzero, rfl⟩
    have hle : Module.finrank K Q ≤ Module.finrank K P :=
      Submodule.finrank_mono hQP
    have heq : Module.finrank K Q = Module.finrank K P := by
      rw [hdim] at hle ⊢
      exact Nat.le_antisymm hle hminimal
    exact Submodule.eq_of_le_of_finrank_eq hQP heq

/-- In a nonzero finite-dimensional space the restriction to any subgroup
has an actual simple constituent. This is existence, not complete reducibility. -/
theorem exists_simple_invariant [Nontrivial V]
    (ρ : G →* (V ≃ₗ[K] V)) (H : Subgroup G) :
    ∃ P : Submodule K V, IsSimpleInvariant ρ H P := by
  have htop : IsInvariant ρ H (⊤ : Submodule K V) := by
    intro h hh x hx
    trivial
  obtain ⟨P, _, hP⟩ := exists_simple_invariant_le ρ H ⊤ htop top_ne_bot
  exact ⟨P, hP⟩

end AdditiveDichotomyRebuild.NormalInvariantTransport
