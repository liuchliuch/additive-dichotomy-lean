import AdditiveDichotomyRebuild.Reconstruction.NormalOrbitExtension
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

/-!
# Finite chains of translates of a simple constituent

Restrict a finite-dimensional irreducible representation of `G` to a normal
subgroup `H` and fix a simple `H`-submodule. Starting with any `H`-invariant
subspace, one can reach the entire space by adjoining finitely many translates
of this submodule. Each new translate meets the entire preceding sum trivially.
-/
namespace AdditiveDichotomyRebuild.NormalInvariantTransport

variable {K G V : Type*} [Field K] [Group G]
  [AddCommGroup V] [Module K V]

/-- An ordered finite chain of genuine direct extensions of its initial sum. -/
inductive OrbitDirectChain (ρ : G →* (V ≃ₗ[K] V)) (P : Submodule K V) :
    Submodule K V → List G → Submodule K V → Prop
  | nil (Q) : OrbitDirectChain ρ P Q [] Q
  | cons {Q R : Submodule K V} {g : G} {gs : List G}
      (disjoint : translate ρ g P ⊓ Q = ⊥)
      (rest : OrbitDirectChain ρ P (Q ⊔ translate ρ g P) gs R) :
      OrbitDirectChain ρ P Q (g :: gs) R

 theorem exists_finite_orbit_direct_chain [FiniteDimensional K V]
    (ρ : G →* (V ≃ₗ[K] V)) (H : Subgroup G)
    (hnormal : ∀ g h : G, h ∈ H → g * h * g⁻¹ ∈ H)
    (hirr : IsSimpleInvariant ρ (⊤ : Subgroup G) (⊤ : Submodule K V))
    (P Q : Submodule K V) (hP : IsSimpleInvariant ρ H P)
    (hQ : IsInvariant ρ H Q) :
    ∃ gs : List G, OrbitDirectChain ρ P Q gs ⊤ := by
  classical
  generalize he : Module.finrank K V - Module.finrank K Q = n
  induction n using Nat.strong_induction_on generalizing Q with
  | h n ih =>
    by_cases htop : Q = ⊤
    · subst Q
      exact ⟨[], OrbitDirectChain.nil _⟩
    · obtain ⟨g, _, hdis, hlt, hinv⟩ :=
        normal_simple_extend ρ H hnormal hirr P Q hP hQ htop
      have hdim : Module.finrank K Q <
          Module.finrank K (Q ⊔ translate ρ g P : Submodule K V) :=
        Submodule.finrank_lt_finrank_of_lt hlt
      have hbound : Module.finrank K (Q ⊔ translate ρ g P : Submodule K V) ≤
          Module.finrank K V := Submodule.finrank_le _
      have hdec : Module.finrank K V -
          Module.finrank K (Q ⊔ translate ρ g P : Submodule K V) < n := by omega
      obtain ⟨gs, hgs⟩ := ih _ hdec (Q ⊔ translate ρ g P) hinv rfl
      exact ⟨g :: gs, OrbitDirectChain.cons hdis hgs⟩

 theorem exists_finite_orbit_direct_chain_from_bot [FiniteDimensional K V]
    (ρ : G →* (V ≃ₗ[K] V)) (H : Subgroup G)
    (hnormal : ∀ g h : G, h ∈ H → g * h * g⁻¹ ∈ H)
    (hirr : IsSimpleInvariant ρ (⊤ : Subgroup G) (⊤ : Submodule K V))
    (P : Submodule K V) (hP : IsSimpleInvariant ρ H P) :
    ∃ gs : List G, OrbitDirectChain ρ P ⊥ gs ⊤ := by
  apply exists_finite_orbit_direct_chain ρ H hnormal hirr P ⊥ hP
  intro h hh x hx
  have hx0 : x = 0 := hx
  simp [hx0]

end AdditiveDichotomyRebuild.NormalInvariantTransport
