import AdditiveDichotomyRebuild.MutualCommutantMultiplicity

/-!
# Multiplicity loss under an invariant decomposition

An invariant direct sum induces a splitting of the spaces of intertwining
maps. When the source is irreducible, evaluation at any nonzero vector is
injective. The multiplicity lost by discarding an invariant subspace is
therefore at most its dimension, even if the type is absent.
-/

namespace AdditiveDichotomyRebuild.MultiplicityDeficitBounds

open Representation
open scoped MonoidAlgebra

noncomputable section

variable {L V H : Type*} [Group L] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup H] [Module ℂ H]

/-- Evaluation of actual equivariant maps at a fixed vector. -/
def evaluation (τ : Representation ℂ L V) (σ : Representation ℂ L H) (v : V) :
    IntertwiningMap τ σ →ₗ[ℂ] H where
  toFun f := f v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A nonzero vector in a simple source detects every equivariant map. -/
theorem evaluation_injective (τ : Representation ℂ L V) [IsIrreducible τ]
    (σ : Representation ℂ L H) {v : V} (hv : v ≠ 0) :
    Function.Injective (evaluation τ σ v) := by
  apply LinearMap.ker_eq_bot.mp
  apply le_bot_iff.mp
  intro f hf
  have hz : f v = 0 := hf
  rcases IsIrreducible.injective_or_eq_zero f with hi | he
  · exact (hv (hi (hz.trans (map_zero f).symm))).elim
  · exact he

/-- The discarded multiplicity bound uses simplicity, not the much weaker
bound for unrestricted linear maps. -/
theorem multiplicity_le_finrank (τ : Representation ℂ L V) [IsIrreducible τ]
    (σ : Representation ℂ L H) [FiniteDimensional ℂ H] :
    Module.finrank ℂ (IntertwiningMap τ σ) ≤ Module.finrank ℂ H := by
  have : Nontrivial V := IsSimpleModule.nontrivial ℂ[L] τ.asModule
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  exact LinearMap.finrank_le_finrank_of_injective (evaluation_injective τ σ hv)

/-- The invariant sum is an equivalence of representations, not just vector spaces. -/
def sumEquiv (σ : Representation ℂ L H) (P Q : Subrepresentation σ)
    (h : IsCompl P.toSubmodule Q.toSubmodule) :
    Representation.Equiv (P.toRepresentation.prod Q.toRepresentation) σ where
  toLinearEquiv := P.toSubmodule.prodEquivOfIsCompl Q.toSubmodule h
  isIntertwining' g := by
    apply LinearMap.ext
    intro x
    exact (map_add (σ g) _ _).symm

/-- The actual Hom space splits as the product of the two actual Hom spaces. -/
def multiplicitySplit (τ : Representation ℂ L V) (σ : Representation ℂ L H)
    (P Q : Subrepresentation σ) (h : IsCompl P.toSubmodule Q.toSubmodule) :
    IntertwiningMap τ σ ≃ₗ[ℂ]
      (IntertwiningMap τ P.toRepresentation × IntertwiningMap τ Q.toRepresentation) where
  toFun f :=
    ((IntertwiningMap.fst ℂ P.toRepresentation Q.toRepresentation).comp
      ((sumEquiv σ P Q h).symm.toIntertwiningMap.comp f),
     (IntertwiningMap.snd ℂ P.toRepresentation Q.toRepresentation).comp
      ((sumEquiv σ P Q h).symm.toIntertwiningMap.comp f))
  invFun f := (sumEquiv σ P Q h).toIntertwiningMap.comp (f.1.prod f.2)
  left_inv f := by
    ext v
    exact (sumEquiv σ P Q h).toLinearEquiv.apply_symm_apply (f v)
  right_inv f := by
    apply Prod.ext
    · apply IntertwiningMap.ext
      apply LinearMap.ext
      intro v
      exact congrArg Prod.fst
        ((sumEquiv σ P Q h).toLinearEquiv.symm_apply_apply (f.1 v, f.2 v))
    · apply IntertwiningMap.ext
      apply LinearMap.ext
      intro v
      exact congrArg Prod.snd
        ((sumEquiv σ P Q h).toLinearEquiv.symm_apply_apply (f.1 v, f.2 v))
  map_add' f g := by apply Prod.ext <;> ext v <;> simp
  map_smul' z f := by apply Prod.ext <;> ext v <;> simp [map_smul]

/-- Exact additivity of actual multiplicities across an invariant decomposition. -/
theorem multiplicity_finrank_eq_add [FiniteDimensional ℂ V] [FiniteDimensional ℂ H]
    (τ : Representation ℂ L V) (σ : Representation ℂ L H)
    (P Q : Subrepresentation σ) (h : IsCompl P.toSubmodule Q.toSubmodule) :
    Module.finrank ℂ (IntertwiningMap τ σ) =
      Module.finrank ℂ (IntertwiningMap τ P.toRepresentation) +
        Module.finrank ℂ (IntertwiningMap τ Q.toRepresentation) := by
  rw [(multiplicitySplit τ σ P Q h).finrank_eq, Module.finrank_prod]

/-- Removing a small invariant subspace loses at most its actual dimension
from the multiplicity of any simple type. -/
theorem multiplicity_deficit_le [FiniteDimensional ℂ V] [FiniteDimensional ℂ H]
    (τ : Representation ℂ L V) [IsIrreducible τ] (σ : Representation ℂ L H)
    (P Q : Subrepresentation σ) (h : IsCompl P.toSubmodule Q.toSubmodule) :
    Module.finrank ℂ (IntertwiningMap τ σ) ≤
      Module.finrank ℂ P.toSubmodule + Module.finrank ℂ (IntertwiningMap τ Q.toRepresentation) := by
  rw [multiplicity_finrank_eq_add τ σ P Q h]
  exact Nat.add_le_add_right (multiplicity_le_finrank τ P.toRepresentation) _

/-- The real-valued deficit inequality used by the asymptotic argument. -/
theorem multiplicity_deficit_le_real [FiniteDimensional ℂ V] [FiniteDimensional ℂ H]
    (τ : Representation ℂ L V) [IsIrreducible τ] (σ : Representation ℂ L H)
    (P Q : Subrepresentation σ) (h : IsCompl P.toSubmodule Q.toSubmodule) :
    (Module.finrank ℂ (IntertwiningMap τ σ) : ℝ) - Module.finrank ℂ P.toSubmodule ≤
      Module.finrank ℂ (IntertwiningMap τ Q.toRepresentation) := by
  have := multiplicity_deficit_le τ σ P Q h
  apply sub_le_iff_le_add.mpr
  rw [add_comm]
  exact_mod_cast this

/-- A strict full-space multiplicity surplus proves actual occurrence in the bulk. -/
theorem bulk_nontrivial_of_multiplicity_surplus
    [FiniteDimensional ℂ V] [FiniteDimensional ℂ H]
    (τ : Representation ℂ L V) [IsIrreducible τ] (σ : Representation ℂ L H)
    (P Q : Subrepresentation σ) (h : IsCompl P.toSubmodule Q.toSubmodule)
    (hs : Module.finrank ℂ P.toSubmodule < Module.finrank ℂ (IntertwiningMap τ σ)) :
    Nontrivial (IntertwiningMap τ Q.toRepresentation) := by
  apply Module.nontrivial_of_finrank_pos (R := ℂ)
  have := multiplicity_deficit_le τ σ P Q h
  omega

section Orthogonal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [FiniteDimensional ℂ V]

/-- Orthogonal invariant decompositions give the same literal Hom identity. -/
theorem orthogonal_multiplicity_finrank_eq_add
    (τ : Representation ℂ L V) (σ : Representation ℂ L E)
    (hσ : CanonicalExceptionalSpace.IsUnitary σ) (P : Subrepresentation σ) :
    Module.finrank ℂ (IntertwiningMap τ σ) =
      Module.finrank ℂ (IntertwiningMap τ P.toRepresentation) +
        Module.finrank ℂ (IntertwiningMap τ
          (CanonicalExceptionalSpace.orthogonal σ hσ P).toRepresentation) :=
  multiplicity_finrank_eq_add τ σ P (CanonicalExceptionalSpace.orthogonal σ hσ P)
    P.toSubmodule.isCompl_orthogonal

/-- Combine the genuine multiplicity surplus with the proved mutual-commutant
criterion. The bulk group Γ is arbitrary, with no finiteness assumption. -/
theorem unitary_bulk_multiplicity_irreducible_of_surplus
    {Γ : Type*} [Group Γ]
    (τ : Representation ℂ L V) [IsIrreducible τ] (σ : Representation ℂ L E)
    (P Q : Subrepresentation σ) (hPQ : IsCompl P.toSubmodule Q.toSubmodule)
    (ρ : Representation ℂ Γ Q.toSubmodule)
    (hρ : CanonicalExceptionalSpace.IsUnitary ρ)
    (hQ : CanonicalExceptionalSpace.IsUnitary Q.toRepresentation)
    (heq : FiniteMomentCommutant.commutant ρ =
      MutualCommutantMultiplicity.actionSpan Q.toRepresentation)
    (hs : Module.finrank ℂ P.toSubmodule < Module.finrank ℂ (IntertwiningMap τ σ)) :
    IsIrreducible (MutualCommutantMultiplicity.multiplicityRepresentation ρ
      Q.toRepresentation
      (MutualCommutantMultiplicity.actionsCommute_of_commutant_eq ρ Q.toRepresentation heq) τ) := by
  have := bulk_nontrivial_of_multiplicity_surplus τ σ P Q hPQ hs
  exact MutualCommutantMultiplicity.unitary_multiplicity_irreducible ρ Q.toRepresentation
    hρ hQ heq τ

end Orthogonal

end
end AdditiveDichotomyRebuild.MultiplicityDeficitBounds
