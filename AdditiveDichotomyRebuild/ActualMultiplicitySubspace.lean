import AdditiveDichotomyRebuild.BulkMultiplicityOccurrence
import AdditiveDichotomyRebuild.CompleteMultiplicityTypes
import AdditiveDichotomyRebuild.ScalarRestrictionBridge

/-!
# Actual physical copies of multiplicity representations

Evaluation at a nonzero vector of a simple L-type embeds its actual Hom
multiplicity space into the original complex physical space. When the
original F-matrix group preserves the bulk and commutes with its L-action,
the evaluated range is invariant and representation-isomorphic to the
multiplicity representation. Neither that range nor the bulk is assumed
to descend to F. The original F-matrix group is never replaced.
-/

namespace AdditiveDichotomyRebuild.ActualMultiplicitySubspace

open Representation ScalarRestrictionBridge MutualCommutantMultiplicity

noncomputable section

variable {F ι L V : Type*} [Field F] [Algebra F ℂ]
variable [Fintype ι] [DecidableEq ι] [Group L]
variable [AddCommGroup V] [Module ℂ V]

/-- Inclusion of the actual invariant bulk is equivariant for the original
F-matrix group, after extending its ambient action to C. -/
def restrictedInclusion
    (Δ : Subgroup (Matrix.GeneralLinearGroup ι F))
    (Q : Submodule ℂ (ι → ℂ)) (hQ : IsInvariant Δ Q) :
    IntertwiningMap (restrictedEnd Δ Q hQ) (ambientRepresentation (K := ℂ) Δ) where
  toLinearMap := Q.subtype
  isIntertwining' _ := rfl

/-- The existing equivariant-evaluation construction, with the actual
physical inclusion as its target map. -/
def physicalEvaluation
    (Δ : Subgroup (Matrix.GeneralLinearGroup ι F))
    (Q : Submodule ℂ (ι → ℂ)) (hQ : IsInvariant Δ Q)
    (σ : Representation ℂ L Q)
    (hc : ActionsCommute (restrictedEnd Δ Q hQ) σ)
    (τ : Representation ℂ L V) (v : V) :
    IntertwiningMap (multiplicityRepresentation (restrictedEnd Δ Q hQ) σ hc τ)
      (ambientRepresentation (K := ℂ) Δ) :=
  CompleteMultiplicityTypes.evaluation (restrictedEnd Δ Q hQ) σ hc τ
    (ambientRepresentation (K := ℂ) Δ) (restrictedInclusion Δ Q hQ) v

@[simp] theorem physicalEvaluation_apply
    (Δ : Subgroup (Matrix.GeneralLinearGroup ι F))
    (Q : Submodule ℂ (ι → ℂ)) (hQ : IsInvariant Δ Q)
    (σ : Representation ℂ L Q)
    (hc : ActionsCommute (restrictedEnd Δ Q hQ) σ)
    (τ : Representation ℂ L V) (v : V) (f : IntertwiningMap τ σ) :
    physicalEvaluation Δ Q hQ σ hc τ v f = (f v : ι → ℂ) := rfl

/-- Simplicity, not an assumed dimension identity, proves injectivity. -/
theorem physicalEvaluation_injective
    (Δ : Subgroup (Matrix.GeneralLinearGroup ι F))
    (Q : Submodule ℂ (ι → ℂ)) (hQ : IsInvariant Δ Q)
    (σ : Representation ℂ L Q)
    (hc : ActionsCommute (restrictedEnd Δ Q hQ) σ)
    (τ : Representation ℂ L V) [IsIrreducible τ] {v : V} (hv : v ≠ 0) :
    Function.Injective (physicalEvaluation Δ Q hQ σ hc τ v) := by
  intro f g h
  apply MultiplicityDeficitBounds.evaluation_injective τ σ hv
  exact Subtype.ext h

/-- A literal complex subspace of the original physical coordinate space. -/
def evaluatedSubspace
    (Δ : Subgroup (Matrix.GeneralLinearGroup ι F))
    (Q : Submodule ℂ (ι → ℂ)) (hQ : IsInvariant Δ Q)
    (σ : Representation ℂ L Q)
    (hc : ActionsCommute (restrictedEnd Δ Q hQ) σ)
    (τ : Representation ℂ L V) (v : V) : Submodule ℂ (ι → ℂ) :=
  (physicalEvaluation Δ Q hQ σ hc τ v).range.toSubmodule

theorem evaluatedSubspace_le
    (Δ : Subgroup (Matrix.GeneralLinearGroup ι F))
    (Q : Submodule ℂ (ι → ℂ)) (hQ : IsInvariant Δ Q)
    (σ : Representation ℂ L Q)
    (hc : ActionsCommute (restrictedEnd Δ Q hQ) σ)
    (τ : Representation ℂ L V) (v : V) :
    evaluatedSubspace Δ Q hQ σ hc τ v ≤ Q := by
  rintro x ⟨f, rfl⟩
  exact (f v).property

/-- Invariance is proved for the very same original F-matrix subgroup. -/
theorem evaluatedSubspace_invariant
    (Δ : Subgroup (Matrix.GeneralLinearGroup ι F))
    (Q : Submodule ℂ (ι → ℂ)) (hQ : IsInvariant Δ Q)
    (σ : Representation ℂ L Q)
    (hc : ActionsCommute (restrictedEnd Δ Q hQ) σ)
    (τ : Representation ℂ L V) (v : V) :
    IsInvariant Δ (evaluatedSubspace Δ Q hQ σ hc τ v) := by
  intro g w
  exact (physicalEvaluation Δ Q hQ σ hc τ v).range.apply_mem_toSubmodule g w.property

/-- Evaluation is an isomorphism of the multiplicity representation with
its actual invariant physical copy, rather than just a dimension equality. -/
def evaluatedSubspaceEquiv
    (Δ : Subgroup (Matrix.GeneralLinearGroup ι F))
    (Q : Submodule ℂ (ι → ℂ)) (hQ : IsInvariant Δ Q)
    (σ : Representation ℂ L Q)
    (hc : ActionsCommute (restrictedEnd Δ Q hQ) σ)
    (τ : Representation ℂ L V) [IsIrreducible τ] {v : V} (hv : v ≠ 0) :
    Representation.Equiv
      (multiplicityRepresentation (restrictedEnd Δ Q hQ) σ hc τ)
      (restrictedEnd Δ (evaluatedSubspace Δ Q hQ σ hc τ v)
        (evaluatedSubspace_invariant Δ Q hQ σ hc τ v)) where
  toLinearEquiv := LinearEquiv.ofInjective
    (physicalEvaluation Δ Q hQ σ hc τ v).toLinearMap
    (physicalEvaluation_injective Δ Q hQ σ hc τ hv)
  isIntertwining' g := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    exact congrArg (fun A => A f)
      ((physicalEvaluation Δ Q hQ σ hc τ v).isIntertwining' g)

/-- Its physical dimension is exactly the actual Hom multiplicity. -/
theorem finrank_evaluatedSubspace
    [FiniteDimensional ℂ V]
    (Δ : Subgroup (Matrix.GeneralLinearGroup ι F))
    (Q : Submodule ℂ (ι → ℂ)) (hQ : IsInvariant Δ Q)
    (σ : Representation ℂ L Q)
    (hc : ActionsCommute (restrictedEnd Δ Q hQ) σ)
    (τ : Representation ℂ L V) [IsIrreducible τ] {v : V} (hv : v ≠ 0) :
    Module.finrank ℂ (evaluatedSubspace Δ Q hQ σ hc τ v) =
      Module.finrank ℂ (IntertwiningMap τ σ) :=
  (evaluatedSubspaceEquiv Δ Q hQ σ hc τ hv).toLinearEquiv.finrank_eq.symm

end
end AdditiveDichotomyRebuild.ActualMultiplicitySubspace
