import AdditiveDichotomyRebuild.IsotypicDimensionBounds
import AdditiveDichotomyRebuild.FiniteMomentCommutant
import Mathlib.RepresentationTheory.Semisimple
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Canonical exceptional spaces for unitary representations

Invariant orthogonal complements give complete reducibility for
finite-dimensional unitary representations of an arbitrary group.
For a cutoff `D`, the exceptional space is the sum of the isotypic
components whose irreducible constituents have dimension at most `D`.
Its dimension is at most `D` times the dimension of the commutant.
The commutant and the projective normalizer preserve this space.
-/

open scoped MonoidAlgebra

namespace AdditiveDichotomyRebuild.CanonicalExceptionalSpace

noncomputable section

variable {Γ H : Type*} [Group Γ] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- The actual representation consists of unitary operators. -/
def IsUnitary (ρ : Representation ℂ Γ H) : Prop :=
  ∀ g x y, inner ℂ (ρ g x) (ρ g y) = inner ℂ x y

/-- Orthogonal complement of an invariant subspace, with invariance derived
from unitarity and the inverse group action. -/
def orthogonal (ρ : Representation ℂ Γ H) (hρ : IsUnitary ρ)
    (P : Subrepresentation ρ) : Subrepresentation ρ where
  toSubmodule := P.toSubmoduleᗮ
  apply_mem_toSubmodule g x hx := by
    rw [Submodule.mem_orthogonal] at hx ⊢
    intro y hy
    have hi : ρ g (ρ g⁻¹ y) = y := by simp
    rw [← hi, hρ g]
    exact hx _ (P.apply_mem_toSubmodule g⁻¹ hy)

/-- Every invariant subspace has an invariant orthogonal complement. -/
theorem isCompl_orthogonal (ρ : Representation ℂ Γ H) (hρ : IsUnitary ρ)
    (P : Subrepresentation ρ) : IsCompl P (orthogonal ρ hρ P) := by
  apply IsCompl.of_eq
  · apply Subrepresentation.toSubmodule_injective
    exact P.toSubmodule.isCompl_orthogonal.inf_eq_bot
  · apply Subrepresentation.toSubmodule_injective
    exact P.toSubmodule.isCompl_orthogonal.sup_eq_top

/-- Finite-dimensional unitary representations are semisimple even when Γ is infinite. -/
theorem unitary_semisimple (ρ : Representation ℂ Γ H) (hρ : IsUnitary ρ) :
    Representation.IsSemisimpleRepresentation ρ :=
  ⟨fun P => ⟨orthogonal ρ hρ P, isCompl_orthogonal ρ hρ P⟩⟩

/-- Complete reducibility of the actual group-algebra module. -/
theorem unitary_semisimple_asModule (ρ : Representation ℂ Γ H) (hρ : IsUnitary ρ) :
    IsSemisimpleModule ℂ[Γ] ρ.asModule :=
  (Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule ρ).mp
    (unitary_semisimple ρ hρ)

/-- The intrinsic exceptional subrepresentation: the canonical sum of the
isotypic components with irreducible dimension at most D. -/
def exceptional (ρ : Representation ℂ Γ H) (D : ℕ) : Subrepresentation ρ :=
  Subrepresentation.ofSubmodule'
    (IsotypicDimensionBounds.exceptional ℂ[Γ] ρ.asModule D)

/-- The actual commutant agrees with the module endomorphism algebra. -/
def commutantEquivEnd (ρ : Representation ℂ Γ H) :
    FiniteMomentCommutant.commutant ρ ≃ₗ[ℂ] Module.End ℂ[Γ] ρ.asModule :=
  (Representation.invariantsEquivIntertwiningMap ρ ρ).trans
    (Representation.IntertwiningMap.equivAlgEnd ρ).toLinearEquiv

/-- Initial exceptional-space bound from the source. The commutant dimension
and all multiplicity identities are conclusions of actual representation theory. -/
theorem exceptional_finrank_le (ρ : Representation ℂ Γ H) (hρ : IsUnitary ρ) (D : ℕ) :
    Module.finrank ℂ (exceptional ρ D).toSubmodule ≤
      D * Module.finrank ℂ (FiniteMomentCommutant.commutant ρ) := by
  letI := unitary_semisimple_asModule ρ hρ
  have hb := IsotypicDimensionBounds.exceptional_finrank_le ℂ[Γ] ρ.asModule D
  rw [← (commutantEquivEnd ρ).finrank_eq] at hb
  exact hb

/-- The complementary bulk is invariant and gives an orthogonal decomposition. -/
theorem exceptional_bulk_decomposition (ρ : Representation ℂ Γ H) (hρ : IsUnitary ρ)
    (D : ℕ) :
    IsCompl (exceptional ρ D) (orthogonal ρ hρ (exceptional ρ D)) :=
  isCompl_orthogonal ρ hρ (exceptional ρ D)

/-- Every operator in the actual commutant preserves the intrinsic exceptional space. -/
theorem commutant_preserves_exceptional (ρ : Representation ℂ Γ H) (hρ : IsUnitary ρ)
    (D : ℕ) (T : FiniteMomentCommutant.commutant ρ) :
    ∀ x ∈ exceptional ρ D, T.1 x ∈ exceptional ρ D := by
  letI := unitary_semisimple_asModule ρ hρ
  exact IsotypicDimensionBounds.exceptional_fullyInvariant ℂ[Γ] ρ.asModule D
    (commutantEquivEnd ρ T)

/-- Every small invariant subspace is captured by the exceptional space. -/
theorem small_subrepresentation_le (ρ : Representation ℂ Γ H) (hρ : IsUnitary ρ)
    (D : ℕ) (P : Subrepresentation ρ)
    (hP : Module.finrank ℂ P.toSubmodule ≤ D) : P ≤ exceptional ρ D := by
  letI := unitary_semisimple_asModule ρ hρ
  exact IsotypicDimensionBounds.submodule_le_exceptional ℂ[Γ] ρ.asModule D
    P.asSubmodule hP

/-- Low-rank commuting maps have their actual range in the exceptional space. -/
theorem small_rank_commutant_range (ρ : Representation ℂ Γ H) (hρ : IsUnitary ρ)
    (D : ℕ) (T : FiniteMomentCommutant.commutant ρ)
    (hT : Module.finrank ℂ T.1.range ≤ D) :
    ∀ x : H, T.1 x ∈ exceptional ρ D := by
  letI := unitary_semisimple_asModule ρ hρ
  have hr := IsotypicDimensionBounds.range_le_exceptional ℂ[Γ] ρ.asModule D
    (commutantEquivEnd ρ T) hT
  intro x
  exact hr ⟨x, rfl⟩

/-- Every nonzero invariant subspace of the complementary bulk has dimension
strictly above the threshold. This is the input needed for the bulk lemma. -/
theorem bulk_subrepresentation_finrank_gt (ρ : Representation ℂ Γ H) (hρ : IsUnitary ρ)
    (D : ℕ) (P : Subrepresentation ρ) (hne : P ≠ ⊥)
    (hP : P ≤ orthogonal ρ hρ (exceptional ρ D)) :
    D < Module.finrank ℂ P.toSubmodule := by
  by_contra hdim
  have hsmall := small_subrepresentation_le ρ hρ D P (Nat.not_lt.mp hdim)
  apply hne
  apply le_bot_iff.mp
  exact (le_inf hsmall hP).trans_eq
    (exceptional_bulk_decomposition ρ hρ D).inf_eq_bot

/-- A choice-free universal description valid against arbitrary complex
subspaces, including preimages under linear or antilinear maps. -/
theorem exceptional_le_iff (ρ : Representation ℂ Γ H) (hρ : IsUnitary ρ)
    (D : ℕ) (P : Submodule ℂ H) :
    (exceptional ρ D).toSubmodule ≤ P ↔
      ∀ S : Subrepresentation ρ, Module.finrank ℂ S.toSubmodule ≤ D →
        S.toSubmodule ≤ P := by
  letI := unitary_semisimple_asModule ρ hρ
  let P' : Submodule ℂ ρ.asModule := P.comap ρ.asModuleEquiv.toLinearMap
  have hu := IsotypicDimensionBounds.exceptional_restrictScalars_le_iff
    ℂ[Γ] ρ.asModule D P'
  constructor
  · intro h S hS
    exact hu.mp h S.asSubmodule hS
  · intro h
    apply hu.mpr
    intro S hS
    exact h (Subrepresentation.ofSubmodule' S) hS

local instance ringEquivInvPair (σ : ℂ ≃+* ℂ) :
    RingHomInvPair σ.toRingHom σ.symm.toRingHom :=
  RingHomInvPair.of_ringEquiv σ

local instance (priority := 1100) ringEquivInvPairSymm (σ : ℂ ≃+* ℂ) :
    RingHomInvPair σ.symm.toRingHom σ.toRingHom :=
  RingHomInvPair.of_ringEquiv_symm σ

/-- Projective conjugation in the direction needed to transport invariant
subspaces. For a projective normalizer both T and its inverse satisfy this.
The scalar is allowed to depend on the group element. -/
def TransportsProjectiveAction (ρ : Representation ℂ Γ H) (σ : ℂ ≃+* ℂ)
    (T : H ≃ₛₗ[σ.toRingHom] H) : Prop :=
  ∀ g : Γ, ∃ h : Γ, ∃ z : ℂ, ∀ x : H, ρ g (T x) = z • T (ρ h x)

/-- An actual semilinear projective normalizer transports invariant subspaces. -/
def projectiveMap (ρ : Representation ℂ Γ H) (σ : ℂ ≃+* ℂ)
    (T : H ≃ₛₗ[σ.toRingHom] H) (hT : TransportsProjectiveAction ρ σ T)
    (P : Subrepresentation ρ) : Subrepresentation ρ where
  toSubmodule := P.toSubmodule.map T.toLinearMap
  apply_mem_toSubmodule g x hx := by
    obtain ⟨y, hy, rfl⟩ := hx
    obtain ⟨h, z, heq⟩ := hT g
    change ρ g (T y) ∈ P.toSubmodule.map T.toLinearMap
    rw [heq y]
    exact Submodule.smul_mem _ z ⟨ρ h y, P.apply_mem_toSubmodule h hy, rfl⟩

private theorem semilinear_finrank_eq {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    [Module ℂ V] [Module ℂ W] (σ : ℂ ≃+* ℂ) (e : V ≃ₛₗ[σ.toRingHom] W) :
    Module.finrank ℂ V = Module.finrank ℂ W := by
  simpa only [Module.finrank, Cardinal.toNat_lift] using
    congrArg Cardinal.toNat
      (lift_rank_eq_of_equiv_equiv σ e.toAddEquiv σ.bijective
        (fun c x => e.map_smul' c x))

/-- Semilinear transport preserves the complex dimension of the actual image. -/
theorem projectiveMap_finrank (ρ : Representation ℂ Γ H) (σ : ℂ ≃+* ℂ)
    (T : H ≃ₛₗ[σ.toRingHom] H) (hT : TransportsProjectiveAction ρ σ T)
    (P : Subrepresentation ρ) :
    Module.finrank ℂ (projectiveMap ρ σ T hT P).toSubmodule =
      Module.finrank ℂ P.toSubmodule :=
  (semilinear_finrank_eq σ (P.toSubmodule.equivMapOfInjective
    T.toLinearMap T.injective)).symm

/-- One direction of canonical invariance already follows from one-sided
projective transport, including conjugate-linear transport. -/
theorem projectiveMap_exceptional_le (ρ : Representation ℂ Γ H) (hρ : IsUnitary ρ)
    (D : ℕ) (σ : ℂ ≃+* ℂ) (T : H ≃ₛₗ[σ.toRingHom] H)
    (hT : TransportsProjectiveAction ρ σ T) :
    (exceptional ρ D).toSubmodule.map T.toLinearMap ≤ (exceptional ρ D).toSubmodule := by
  rw [Submodule.map_le_iff_le_comap]
  apply (exceptional_le_iff ρ hρ D _).mpr
  intro P hP
  rw [← Submodule.map_le_iff_le_comap]
  exact small_subrepresentation_le ρ hρ D (projectiveMap ρ σ T hT P)
    ((projectiveMap_finrank ρ σ T hT P).trans_le hP)

/-- Every semilinear projective normalizer preserves the exceptional space.
Taking σ to be the identity covers unitary normalizers; taking σ to be complex
conjugation covers antiunitary normalizers. No finite-group assumption occurs. -/
theorem projectiveNormalizer_preserves_exceptional (ρ : Representation ℂ Γ H)
    (hρ : IsUnitary ρ) (D : ℕ) (σ : ℂ ≃+* ℂ) (T : H ≃ₛₗ[σ.toRingHom] H)
    (hT : TransportsProjectiveAction ρ σ T)
    (hTi : TransportsProjectiveAction ρ σ.symm T.symm) :
    (exceptional ρ D).toSubmodule.map T.toLinearMap = (exceptional ρ D).toSubmodule := by
  apply le_antisymm (projectiveMap_exceptional_le ρ hρ D σ T hT)
  intro x hx
  have hi := projectiveMap_exceptional_le ρ hρ D σ.symm T.symm hTi
  exact ⟨T.symm x, hi ⟨x, hx, rfl⟩, T.apply_symm_apply x⟩

end
end AdditiveDichotomyRebuild.CanonicalExceptionalSpace
