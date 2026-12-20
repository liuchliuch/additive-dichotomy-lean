import AdditiveDichotomyRebuild.Reconstruction.NormalOrbitSpan

/-!
# Intersections of simple invariant subspaces

A simple invariant subspace either lies in a given invariant subspace or
meets it only at zero. Applying this test to a partial sum detects whether
one can add a new direct summand. Pairwise trivial intersections alone do
not imply independence of the whole family.
-/
namespace AdditiveDichotomyRebuild.NormalInvariantTransport

variable {K G V : Type*} [Field K] [Group G]
  [AddCommGroup V] [Module K V]

 theorem invariant_inf (ρ : G →* (V ≃ₗ[K] V)) (H : Subgroup G)
    {P Q : Submodule K V} (hP : IsInvariant ρ H P)
    (hQ : IsInvariant ρ H Q) : IsInvariant ρ H (P ⊓ Q) := by
  intro h hh x hx
  exact ⟨hP h hh x hx.1, hQ h hh x hx.2⟩

/-- The aggregate Q need not be simple. This is the useful induction step. -/
 theorem simple_le_or_inf_eq_bot (ρ : G →* (V ≃ₗ[K] V))
    (H : Subgroup G) {P Q : Submodule K V}
    (hP : IsSimpleInvariant ρ H P) (hQ : IsInvariant ρ H Q) :
    P ≤ Q ∨ P ⊓ Q = ⊥ := by
  rcases hP.2.2 (P ⊓ Q) (invariant_inf ρ H hP.1 hQ) inf_le_left with hz | hp
  · exact Or.inr hz
  · left
    calc P = P ⊓ Q := hp.symm
         _ ≤ Q := inf_le_right

 theorem simple_inf_eq_bot_of_not_le (ρ : G →* (V ≃ₗ[K] V))
    (H : Subgroup G) {P Q : Submodule K V}
    (hP : IsSimpleInvariant ρ H P) (hQ : IsInvariant ρ H Q)
    (hne : ¬ P ≤ Q) : P ⊓ Q = ⊥ := by
  exact (simple_le_or_inf_eq_bot ρ H hP hQ).resolve_left hne

 theorem simple_eq_of_le (ρ : G →* (V ≃ₗ[K] V))
    (H : Subgroup G) {P Q : Submodule K V}
    (hP : IsSimpleInvariant ρ H P) (hQ : IsSimpleInvariant ρ H Q)
    (hle : P ≤ Q) : P = Q := by
  exact (hQ.2.2 P hP.1 hle).resolve_left hP.2.1

 theorem simple_eq_or_inf_eq_bot (ρ : G →* (V ≃ₗ[K] V))
    (H : Subgroup G) {P Q : Submodule K V}
    (hP : IsSimpleInvariant ρ H P) (hQ : IsSimpleInvariant ρ H Q) :
    P = Q ∨ P ⊓ Q = ⊥ := by
  rcases simple_le_or_inf_eq_bot ρ H hP hQ.1 with hle | hz
  · exact Or.inl (simple_eq_of_le ρ H hP hQ hle)
  · exact Or.inr hz

 theorem normal_translate_le_or_inf_eq_bot (ρ : G →* (V ≃ₗ[K] V))
    (H : Subgroup G)
    (hnormal : ∀ g h : G, h ∈ H → g * h * g⁻¹ ∈ H)
    {P Q : Submodule K V} (hP : IsSimpleInvariant ρ H P)
    (hQ : IsInvariant ρ H Q) (g : G) :
    translate ρ g P ≤ Q ∨ translate ρ g P ⊓ Q = ⊥ := by
  exact simple_le_or_inf_eq_bot ρ H (simple_translate ρ H hnormal P hP g) hQ

end AdditiveDichotomyRebuild.NormalInvariantTransport
