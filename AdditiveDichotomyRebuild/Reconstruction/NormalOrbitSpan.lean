import AdditiveDichotomyRebuild.Reconstruction.NormalSimpleTransport

/-!
# The span of an orbit of subspaces

In an irreducible representation, the translates of any nonzero subspace span
the whole space. If the subspace is simple for a normal subgroup, each
translate is also simple for that subgroup.
-/
namespace AdditiveDichotomyRebuild.NormalInvariantTransport

variable {K G V : Type*} [Field K] [Group G]
  [AddCommGroup V] [Module K V]

/-- Actual orbit span, with no chosen decomposition or class labels. -/
def orbitSpan (ρ : G →* (V ≃ₗ[K] V)) (P : Submodule K V) : Submodule K V :=
  ⨆ g : G, translate ρ g P

 theorem le_orbitSpan (ρ : G →* (V ≃ₗ[K] V)) (P : Submodule K V) :
    P ≤ orbitSpan ρ P := by
  have h := le_iSup (fun g : G => translate ρ g P) 1
  simpa only [translate_one, orbitSpan] using h

 theorem translate_orbitSpan_le (ρ : G →* (V ≃ₗ[K] V))
    (P : Submodule K V) (g : G) :
    translate ρ g (orbitSpan ρ P) ≤ orbitSpan ρ P := by
  change (⨆ k : G, translate ρ k P).map (ρ g).toLinearMap ≤ _
  rw [Submodule.map_iSup]
  apply iSup_le
  intro k
  change translate ρ g (translate ρ k P) ≤ _
  rw [← translate_mul]
  exact le_iSup (fun a : G => translate ρ a P) (g * k)

 theorem orbitSpan_invariant (ρ : G →* (V ≃ₗ[K] V)) (P : Submodule K V) :
    IsInvariant ρ (⊤ : Subgroup G) (orbitSpan ρ P) := by
  intro g _ x hx
  exact translate_orbitSpan_le ρ P g ⟨x, hx, rfl⟩

 theorem orbitSpan_eq_top (ρ : G →* (V ≃ₗ[K] V))
    (hirr : IsSimpleInvariant ρ (⊤ : Subgroup G) (⊤ : Submodule K V))
    (P : Submodule K V) (hP : P ≠ ⊥) :
    orbitSpan ρ P = ⊤ := by
  rcases hirr.2.2 (orbitSpan ρ P) (orbitSpan_invariant ρ P) le_top with hz | ht
  · exfalso
    apply hP
    apply le_antisymm
    · simpa only [hz] using le_orbitSpan ρ P
    · exact bot_le
  · exact ht

/-- Specialization to a genuine simple constituent of a normal restriction.
Normality is needed in simple_translate, not for orbitSpan_eq_top itself. -/
 theorem normal_simple_orbit_spans (ρ : G →* (V ≃ₗ[K] V))
    (H : Subgroup G)
    (hnormal : ∀ g h : G, h ∈ H → g * h * g⁻¹ ∈ H)
    (hirr : IsSimpleInvariant ρ (⊤ : Subgroup G) (⊤ : Submodule K V))
    (P : Submodule K V) (hP : IsSimpleInvariant ρ H P) :
    (∀ g : G, IsSimpleInvariant ρ H (translate ρ g P)) ∧
      orbitSpan ρ P = ⊤ := by
  exact ⟨fun g => simple_translate ρ H hnormal P hP g,
    orbitSpan_eq_top ρ hirr P hP.2.1⟩

end AdditiveDichotomyRebuild.NormalInvariantTransport
