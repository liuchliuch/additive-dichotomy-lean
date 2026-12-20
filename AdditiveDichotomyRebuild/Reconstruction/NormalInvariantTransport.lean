import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Algebra.Group.Subgroup.Basic

/-!
# Transport of invariant subspaces

For a representation of `G` and a normal subgroup `H`, translation by each
element of `G` permutes the `H`-invariant subspaces. Normality is expressed by
closure of `H` under conjugation.
-/
namespace AdditiveDichotomyRebuild.NormalInvariantTransport

variable {K G V : Type*} [Field K] [Group G]
  [AddCommGroup V] [Module K V]

/-- Literal invariance under all elements of the subgroup. -/
def IsInvariant (ρ : G →* (V ≃ₗ[K] V)) (H : Subgroup G)
    (P : Submodule K V) : Prop :=
  ∀ h ∈ H, ∀ x ∈ P, ρ h x ∈ P

/-- Translate the actual submodule, rather than just its isomorphism class. -/
def translate (ρ : G →* (V ≃ₗ[K] V)) (g : G)
    (P : Submodule K V) : Submodule K V :=
  P.map (ρ g).toLinearMap

 theorem mem_translate (ρ : G →* (V ≃ₗ[K] V)) (g : G)
    (P : Submodule K V) (y : V) :
    y ∈ translate ρ g P ↔ ∃ x ∈ P, ρ g x = y := Iff.rfl

 theorem translate_one (ρ : G →* (V ≃ₗ[K] V)) (P : Submodule K V) :
    translate ρ 1 P = P := by
  ext y
  simp [mem_translate]

 theorem translate_mul (ρ : G →* (V ≃ₗ[K] V)) (g k : G)
    (P : Submodule K V) :
    translate ρ (g * k) P = translate ρ g (translate ρ k P) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨ρ k x, ⟨x, hx, rfl⟩, ?_⟩
    simp
  · rintro ⟨z, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨x, hx, ?_⟩
    simp

 theorem translate_inv (ρ : G →* (V ≃ₗ[K] V)) (g : G)
    (P : Submodule K V) :
    translate ρ g⁻¹ (translate ρ g P) = P := by
  rw [← translate_mul, inv_mul_cancel, translate_one]

/-- The normality equation explicitly moves h past g. -/
 theorem invariant_translate (ρ : G →* (V ≃ₗ[K] V)) (H : Subgroup G)
    (hnormal : ∀ g h : G, h ∈ H → g * h * g⁻¹ ∈ H)
    (P : Submodule K V) (hP : IsInvariant ρ H P) (g : G) :
    IsInvariant ρ H (translate ρ g P) := by
  intro h hh y hy
  obtain ⟨x, hx, rfl⟩ := hy
  refine ⟨ρ (g⁻¹ * h * g) x, ?_, ?_⟩
  · apply hP (g⁻¹ * h * g)
    · simpa using hnormal g⁻¹ h hh
    · exact hx
  · have heq : g * (g⁻¹ * h * g) = h * g := by simp [mul_assoc]
    have := congrArg (fun a : G => ρ a x) heq
    simpa using this

/-- Each group element gives a genuine bijection of invariant subspaces. -/
def invariantSubspaceEquiv (ρ : G →* (V ≃ₗ[K] V)) (H : Subgroup G)
    (hnormal : ∀ g h : G, h ∈ H → g * h * g⁻¹ ∈ H) (g : G) :
    {P : Submodule K V // IsInvariant ρ H P} ≃
      {P : Submodule K V // IsInvariant ρ H P} where
  toFun P := ⟨translate ρ g P.val,
    invariant_translate ρ H hnormal P.val P.property g⟩
  invFun P := ⟨translate ρ g⁻¹ P.val,
    invariant_translate ρ H hnormal P.val P.property g⁻¹⟩
  left_inv P := by
    apply Subtype.ext
    exact translate_inv ρ g P.val
  right_inv P := by
    apply Subtype.ext
    simpa using translate_inv ρ g⁻¹ P.val

end AdditiveDichotomyRebuild.NormalInvariantTransport
