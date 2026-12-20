import AdditiveDichotomyRebuild.Reconstruction.NormalInvariantTransport

/-!
# Translates of simple invariant subspaces

When `H` is normal in `G`, translation by each element of `G` permutes the
simple `H`-invariant subspaces. Translation by the inverse gives the inverse
permutation.
-/
namespace AdditiveDichotomyRebuild.NormalInvariantTransport

variable {K G V : Type*} [Field K] [Group G]
  [AddCommGroup V] [Module K V]

 theorem translate_mono (ρ : G →* (V ≃ₗ[K] V)) (g : G)
    {P Q : Submodule K V} (h : P ≤ Q) :
    translate ρ g P ≤ translate ρ g Q := by
  rintro y ⟨x, hx, rfl⟩
  exact ⟨x, h hx, rfl⟩

 theorem translate_bot (ρ : G →* (V ≃ₗ[K] V)) (g : G) :
    translate ρ g (⊥ : Submodule K V) = ⊥ := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx0 : x = 0 := hx
    simp [hx0]
  · intro hy
    have hy0 : y = 0 := hy
    exact ⟨0, Submodule.zero_mem _, by simp [hy0]⟩

 theorem translate_le_iff (ρ : G →* (V ≃ₗ[K] V)) (g : G)
    (P Q : Submodule K V) :
    translate ρ g P ≤ translate ρ g Q ↔ P ≤ Q := by
  constructor
  · intro h
    have h' := translate_mono ρ g⁻¹ h
    simpa only [translate_inv] using h'
  · exact translate_mono ρ g

/-- Simplicity inside the lattice of actual H-invariant subspaces. -/
def IsSimpleInvariant (ρ : G →* (V ≃ₗ[K] V)) (H : Subgroup G)
    (P : Submodule K V) : Prop :=
  IsInvariant ρ H P ∧ P ≠ ⊥ ∧
    ∀ Q : Submodule K V, IsInvariant ρ H Q → Q ≤ P → Q = ⊥ ∨ Q = P

 theorem simple_translate (ρ : G →* (V ≃ₗ[K] V)) (H : Subgroup G)
    (hnormal : ∀ g h : G, h ∈ H → g * h * g⁻¹ ∈ H)
    (P : Submodule K V) (hP : IsSimpleInvariant ρ H P) (g : G) :
    IsSimpleInvariant ρ H (translate ρ g P) := by
  refine ⟨invariant_translate ρ H hnormal P hP.1 g, ?_, ?_⟩
  · intro hzero
    have hz := congrArg (translate ρ g⁻¹) hzero
    rw [translate_inv, translate_bot] at hz
    exact hP.2.1 hz
  · intro Q hQ hle
    have hback : translate ρ g⁻¹ Q ≤ P := by
      have ht := translate_mono ρ g⁻¹ hle
      simpa only [translate_inv] using ht
    rcases hP.2.2 (translate ρ g⁻¹ Q)
      (invariant_translate ρ H hnormal Q hQ g⁻¹) hback with hz | heq
    · left
      have ht := congrArg (translate ρ g) hz
      simpa only [← translate_mul, mul_inv_cancel, translate_one,
        translate_bot] using ht
    · right
      have ht := congrArg (translate ρ g) heq
      simpa only [← translate_mul, mul_inv_cancel, translate_one] using ht

/-- The permutation is on concrete simple subspaces, not assumed class labels. -/
def simpleSubspaceEquiv (ρ : G →* (V ≃ₗ[K] V)) (H : Subgroup G)
    (hnormal : ∀ g h : G, h ∈ H → g * h * g⁻¹ ∈ H) (g : G) :
    {P : Submodule K V // IsSimpleInvariant ρ H P} ≃
      {P : Submodule K V // IsSimpleInvariant ρ H P} where
  toFun P := ⟨translate ρ g P.val, simple_translate ρ H hnormal P.val P.property g⟩
  invFun P := ⟨translate ρ g⁻¹ P.val,
    simple_translate ρ H hnormal P.val P.property g⁻¹⟩
  left_inv P := by
    apply Subtype.ext
    exact translate_inv ρ g P.val
  right_inv P := by
    apply Subtype.ext
    simpa using translate_inv ρ g⁻¹ P.val

end AdditiveDichotomyRebuild.NormalInvariantTransport
