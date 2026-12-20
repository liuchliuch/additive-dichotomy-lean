import AdditiveDichotomyRebuild.NativeTensorAlgebraNormalizerBlocks
import Mathlib.GroupTheory.GroupAction.ConjAct

/-! # Normality of an actual irreducible tensor factor forces product matrices

In arbitrary invertible tensor coordinates, the normal subgroup acts as
τ ⊗ I. Its normality makes each ambient matrix an actual tensor intertwiner.
The block theorem constructs its factors internally, without choosing a
projective factor representation or assuming tensor indecomposability.
-/
namespace AdditiveDichotomyRebuild.NativeTensorAlgebraNormalizer
open FiniteMomentCommutant NativeTensorAlgebraNormalizerBlocks
open scoped Kronecker
noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

variable {G I J : Type*} [Group G]
  [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  [Nonempty I] [Nonempty J]

/-- The factors arise from a nonzero intertwiner block. Only the source
restriction's actual irreducibility and literal tensor action are used. -/
theorem normal_subgroup_tensor_factors_unit_left
    (P : Subgroup G) [P.Normal]
    (ρ : G →* (Matrix (I × J) (I × J) ℂ)ˣ)
    (τ : P →* (Matrix I I ℂ)ˣ)
    [Representation.IsIrreducible (matrixRepresentation τ)]
    (hP : ∀ p : P, (ρ p.val : Matrix (I × J) (I × J) ℂ) =
      (τ p : Matrix I I ℂ) ⊗ₖ (1 : Matrix J J ℂ)) :
    ∀ g : G, ∃ A : (Matrix I I ℂ)ˣ, ∃ B : Matrix J J ℂ,
      (ρ g : Matrix (I × J) (I × J) ℂ) = (A : Matrix I I ℂ) ⊗ₖ B := by
  intro g
  let σ : P →* (Matrix I I ℂ)ˣ := τ.comp (MulAut.conjNormal g).toMonoidHom
  apply tensor_intertwiner_factors τ σ (ρ g : Matrix (I × J) (I × J) ℂ) (Units.ne_zero (ρ g))
  intro p
  change (ρ g : Matrix (I × J) (I × J) ℂ) *
      ((τ p : Matrix I I ℂ) ⊗ₖ (1 : Matrix J J ℂ)) =
    ((τ (MulAut.conjNormal g p) : Matrix I I ℂ) ⊗ₖ (1 : Matrix J J ℂ)) *
      (ρ g : Matrix (I × J) (I × J) ℂ)
  rw [← hP p, ← hP (MulAut.conjNormal g p)]
  have h : ρ g * ρ p.val = ρ (MulAut.conjNormal g p).val * ρ g := by
    rw [← map_mul, ← map_mul, MulAut.conjNormal_apply]
    congr 1
    group
  exact congrArg (fun U : (Matrix (I × J) (I × J) ℂ)ˣ => (U : Matrix (I × J) (I × J) ℂ)) h

/-- This form directly supplies the product predicate excluded by the
actual fourth-moment tensor-indecomposability theorems. -/
theorem normal_subgroup_tensor_factors
    (P : Subgroup G) [P.Normal]
    (ρ : G →* (Matrix (I × J) (I × J) ℂ)ˣ)
    (τ : P →* (Matrix I I ℂ)ˣ)
    [Representation.IsIrreducible (matrixRepresentation τ)]
    (hP : ∀ p : P, (ρ p.val : Matrix (I × J) (I × J) ℂ) =
      (τ p : Matrix I I ℂ) ⊗ₖ (1 : Matrix J J ℂ)) :
    ∀ g : G, ∃ A : Matrix I I ℂ, ∃ B : Matrix J J ℂ,
      (ρ g : Matrix (I × J) (I × J) ℂ) = A ⊗ₖ B := by
  intro g
  obtain ⟨A, B, h⟩ := normal_subgroup_tensor_factors_unit_left P ρ τ hP g
  exact ⟨A, B, h⟩

end
end AdditiveDichotomyRebuild.NativeTensorAlgebraNormalizer
