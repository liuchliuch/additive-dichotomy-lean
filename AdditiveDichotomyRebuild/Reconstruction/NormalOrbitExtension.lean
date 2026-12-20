import AdditiveDichotomyRebuild.Reconstruction.NormalSimpleIntersection

/-!
# Extending an invariant subspace by a translate

Let `H` be normal in `G` and fix a simple `H`-submodule of an irreducible
representation of `G`. Every proper `H`-invariant subspace admits a strict
enlargement by a translate of this submodule whose intersection with the given
subspace is zero.
-/
namespace AdditiveDichotomyRebuild.NormalInvariantTransport

variable {K G V : Type*} [Field K] [Group G]
  [AddCommGroup V] [Module K V]

 theorem invariant_sup (ρ : G →* (V ≃ₗ[K] V)) (H : Subgroup G)
    {P Q : Submodule K V} (hP : IsInvariant ρ H P)
    (hQ : IsInvariant ρ H Q) : IsInvariant ρ H (P ⊔ Q) := by
  intro h hh x hx
  rcases Submodule.mem_sup.mp hx with ⟨p, hp, q, hq, rfl⟩
  rw [map_add]
  exact Submodule.mem_sup.mpr ⟨ρ h p, hP h hh p hp,
    ρ h q, hQ h hh q hq, rfl⟩

 theorem exists_translate_not_le (ρ : G →* (V ≃ₗ[K] V))
    (hirr : IsSimpleInvariant ρ (⊤ : Subgroup G) (⊤ : Submodule K V))
    (P Q : Submodule K V) (hP : P ≠ ⊥) (hQ : Q ≠ ⊤) :
    ∃ g : G, ¬ translate ρ g P ≤ Q := by
  classical
  by_contra hn
  have hall : ∀ g : G, translate ρ g P ≤ Q := by
    simpa only [not_exists, not_not] using hn
  have hs : orbitSpan ρ P ≤ Q := iSup_le hall
  rw [orbitSpan_eq_top ρ hirr P hP] at hs
  exact hQ (top_unique hs)

 theorem normal_simple_extend (ρ : G →* (V ≃ₗ[K] V))
    (H : Subgroup G)
    (hnormal : ∀ g h : G, h ∈ H → g * h * g⁻¹ ∈ H)
    (hirr : IsSimpleInvariant ρ (⊤ : Subgroup G) (⊤ : Submodule K V))
    (P Q : Submodule K V) (hP : IsSimpleInvariant ρ H P)
    (hQ : IsInvariant ρ H Q) (hproper : Q ≠ ⊤) :
    ∃ g : G, IsSimpleInvariant ρ H (translate ρ g P) ∧
      translate ρ g P ⊓ Q = ⊥ ∧ Q < Q ⊔ translate ρ g P ∧
      IsInvariant ρ H (Q ⊔ translate ρ g P) := by
  obtain ⟨g, hg⟩ := exists_translate_not_le ρ hirr P Q hP.2.1 hproper
  have hs := simple_translate ρ H hnormal P hP g
  refine ⟨g, hs, simple_inf_eq_bot_of_not_le ρ H hs hQ hg, ?_,
    invariant_sup ρ H hQ hs.1⟩
  apply lt_of_le_of_ne le_sup_left
  intro heq
  apply hg
  rw [heq]
  exact le_sup_right

end AdditiveDichotomyRebuild.NormalInvariantTransport
