import AdditiveDichotomyRebuild.ExceptionalThresholdStability
import AdditiveDichotomyRebuild.CompleteMultiplicityTypes
import AdditiveDichotomyRebuild.BulkMultiplicityOccurrence

/-!
# Simple types and the unary bootstrap spectral gap

Structural and quantitative lemmas for the canonical exceptional sum
in `analytic:unary-bootstrap`.
-/

open scoped MonoidAlgebra

namespace AdditiveDichotomyRebuild.UnaryBootstrapSpectralGap

noncomputable section

open Representation CanonicalExceptionalSpace ExceptionalThresholdStability
open MutualCommutantMultiplicity CompleteMultiplicityTypes FiniteMomentCommutant

section Algebra

variable {R M : Type*} [Ring R] [Algebra ℂ R]
  [AddCommGroup M] [Module R M] [Module ℂ M] [IsScalarTower ℂ R M]
  [FiniteDimensional ℂ M] [IsSemisimpleModule R M]

/-- The canonical exceptional sum is exactly the sum of all invariant
subspaces of dimension at most the cutoff. -/
theorem exceptional_eq_sSup_small (D : ℕ) :
    IsotypicDimensionBounds.exceptional R M D =
      sSup {P : Submodule R M | Module.finrank ℂ P ≤ D} := by
  apply le_antisymm
  · apply (IsotypicDimensionBounds.exceptional_le_iff R M D _).mpr
    intro P hP
    exact le_sSup hP
  · apply sSup_le
    intro P hP
    exact IsotypicDimensionBounds.submodule_le_exceptional R M D P hP

/-- A simple constituent of the canonical sum really has small dimension.
This converse is not a consequence of the total dimension bound on the sum. -/
theorem simple_finrank_le_of_le_exceptional (D : ℕ) (S : Submodule R M)
    [IsSimpleModule R S]
    (hS : S ≤ IsotypicDimensionBounds.exceptional R M D) :
    Module.finrank ℂ S ≤ D := by
  rw [exceptional_eq_sSup_small] at hS
  obtain ⟨P, hP, T, hTP, ⟨e⟩⟩ := S.le_linearEquiv_of_le_sSup _ hS
  exact (e.restrictScalars ℂ).finrank_eq.trans_le
    ((Submodule.finrank_mono (show T.restrictScalars ℂ ≤ P.restrictScalars ℂ from hTP)).trans hP)

/-- Every actual simple module is either cutoff-small or isomorphic to an
actual simple submodule in the complementary bulk. No list of types is assumed. -/
theorem simple_small_or_equiv_bulk (D : ℕ) (B : Submodule R M)
    (hB : IsotypicDimensionBounds.exceptional R M D ⊔ B = ⊤)
    (S : Submodule R M) [IsSimpleModule R S] :
    Module.finrank ℂ S ≤ D ∨
      ∃ T : Submodule R M, IsSimpleModule R T ∧ T ≤ B ∧ Nonempty (S ≃ₗ[R] T) := by
  obtain ⟨P, hP, T, hTP, ⟨e⟩⟩ := S.le_linearEquiv_of_sSup_eq_top
    {IsotypicDimensionBounds.exceptional R M D, B} (by simpa using hB)
  have : IsSimpleModule R T := IsSimpleModule.congr e.symm
  rcases Set.mem_insert_iff.mp hP with hP | hP
  · left
    subst P
    exact (e.restrictScalars ℂ).finrank_eq.trans_le
      (simple_finrank_le_of_le_exceptional D T hTP)
  · right
    have hP' : P = B := Set.mem_singleton_iff.mp hP
    exact ⟨T, inferInstance, hP' ▸ hTP, ⟨e⟩⟩

end Algebra

section Unitary

variable {Γ L H : Type*} [Group Γ] [Group L]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- Restriction of an actual unitary action remains unitary. -/
theorem subrepresentation_isUnitary (ρ : Representation ℂ Γ H)
    (hρ : IsUnitary ρ) (P : Subrepresentation ρ) : IsUnitary P.toRepresentation := by
  intro g x y
  exact hρ g x.val y.val

/-- The actual complement of the canonical threshold-small isotypic sum. -/
def bulk (ρ : Representation ℂ Γ H) (hρ : IsUnitary ρ) (D : ℕ) :
    Subrepresentation ρ := orthogonal ρ hρ (exceptional ρ D)

/-- The source's dichotomy, retaining an actual ambient simple bulk submodule
and an actual module equivalence in the large branch. -/
theorem simple_small_or_equiv_canonical_bulk (ρ : Representation ℂ Γ H)
    (hρ : IsUnitary ρ) (D : ℕ)
    (S : Submodule ℂ[Γ] ρ.asModule) [IsSimpleModule ℂ[Γ] S] :
    Module.finrank ℂ S ≤ D ∨
      ∃ T : Submodule ℂ[Γ] ρ.asModule, IsSimpleModule ℂ[Γ] T ∧
        T ≤ (bulk ρ hρ D).asSubmodule ∧ Nonempty (S ≃ₗ[ℂ[Γ]] T) := by
  have := unitary_semisimple_asModule ρ hρ
  apply simple_small_or_equiv_bulk
  have h := congrArg Subrepresentation.subrepresentationSubmoduleOrderIso
    (exceptional_bulk_decomposition ρ hρ D).sup_eq_top
  rw [OrderIso.map_sup, OrderIso.map_top] at h
  have he : (exceptional ρ D).asSubmodule =
      IsotypicDimensionBounds.exceptional ℂ[Γ] ρ.asModule D :=
    Subrepresentation.subrepresentationSubmoduleOrderIso.apply_symm_apply _
  change (exceptional ρ D).asSubmodule ⊔ (bulk ρ hρ D).asSubmodule = ⊤ at h
  rwa [he] at h


/-- Move an actual ambient simple lying in B to the literal restricted action.
The module equivalence checks the two group-algebra encodings of B. -/
theorem exists_restricted_simple_equiv (ρ : Representation ℂ Γ H)
    (B : Subrepresentation ρ) (S : Submodule ℂ[Γ] ρ.asModule)
    [IsSimpleModule ℂ[Γ] S] (hS : S ≤ B.asSubmodule) :
    ∃ Q : Submodule ℂ[Γ] B.toRepresentation.asModule,
      IsSimpleModule ℂ[Γ] Q ∧ Nonempty (S ≃ₗ[ℂ[Γ]] Q) := by
  let E := subrepresentationModuleEquiv ρ B
  let Q := (S.comap B.asSubmodule.subtype).map E.symm.toLinearMap
  let e : S ≃ₗ[ℂ[Γ]] Q :=
    (Submodule.comapSubtypeEquivOfLe hS).symm.trans
      (E.symm.submoduleMap (S.comap B.asSubmodule.subtype))
  exact ⟨Q, IsSimpleModule.congr e.symm, ⟨e⟩⟩

/-- A simple outside the cutoff has dimension equal to an actual multiplicity
of an actual simple finite-lift type on B. Completeness is proved upstream. -/
theorem simple_small_or_bulk_multiplicity (ρ : Representation ℂ Γ H)
    (hρ : IsUnitary ρ) (D : ℕ)
    (σ : Representation ℂ L (bulk ρ hρ D).toSubmodule) (hσ : IsUnitary σ)
    (heq : commutant (bulk ρ hρ D).toRepresentation = actionSpan σ)
    (S : Submodule ℂ[Γ] ρ.asModule) [IsSimpleModule ℂ[Γ] S] :
    Module.finrank ℂ S ≤ D ∨
      ∃ T : Submodule ℂ[L] σ.asModule, IsSimpleModule ℂ[L] T ∧
        Module.finrank ℂ S = Module.finrank ℂ
          (IntertwiningMap (Subrepresentation.ofSubmodule' T).toRepresentation σ) := by
  rcases simple_small_or_equiv_canonical_bulk ρ hρ D S with hs | ⟨P, hP, hPB, ⟨e⟩⟩
  · exact Or.inl hs
  · have : IsSimpleModule ℂ[Γ] P := hP
    obtain ⟨Q, hQ, ⟨eQ⟩⟩ := exists_restricted_simple_equiv ρ (bulk ρ hρ D) P hPB
    have : IsSimpleModule ℂ[Γ] Q := hQ
    obtain ⟨T, hT, hdim⟩ := unitary_simple_submodule_finrank_eq_multiplicity
      (bulk ρ hρ D).toRepresentation σ
      (subrepresentation_isUnitary ρ hρ _) hσ heq Q
    exact Or.inr ⟨T, hT, ((e.trans eQ).restrictScalars ℂ).finrank_eq.trans hdim⟩

/-- A uniform actual Hom bound produces the large branch for every actual
Γ-simple, not just for a chosen family of multiplicity modules. -/
theorem simple_dimension_dichotomy (ρ : Representation ℂ Γ H)
    (hρ : IsUnitary ρ) (D : ℕ)
    (σ : Representation ℂ L (bulk ρ hρ D).toSubmodule) (hσ : IsUnitary σ)
    (heq : commutant (bulk ρ hρ D).toRepresentation = actionSpan σ)
    (b : ℝ)
    (hb : ∀ T : Submodule ℂ[L] σ.asModule, IsSimpleModule ℂ[L] T →
      b ≤ (Module.finrank ℂ
        (IntertwiningMap (Subrepresentation.ofSubmodule' T).toRepresentation σ) : ℝ))
    (S : Submodule ℂ[Γ] ρ.asModule) [IsSimpleModule ℂ[Γ] S] :
    Module.finrank ℂ S ≤ D ∨ b ≤ (Module.finrank ℂ S : ℝ) := by
  rcases simple_small_or_bulk_multiplicity ρ hρ D σ hσ heq S with h | ⟨T, hT, he⟩
  · exact Or.inl h
  · exact Or.inr (he ▸ hb T hT)


/-- A commuting action preserves the canonical exceptional space because
its operators belong to the actual commutant. -/
def exceptionalForCommutingAction (ρ : Representation ℂ Γ H) (hρ : IsUnitary ρ)
    (σ : Representation ℂ L H) (hc : ActionsCommute ρ σ) (D : ℕ) : Subrepresentation σ where
  toSubmodule := (exceptional ρ D).toSubmodule
  apply_mem_toSubmodule l x hx := by
    exact commutant_preserves_exceptional ρ hρ D
      ⟨σ l, (mem_commutant_iff ρ (σ l)).mpr (fun g => (hc g l).symm)⟩ x hx

/-- The complementary L-action has exactly the same Hilbert subspace as
the Γ-bulk, not an isomorphic but unconnected chosen complement. -/
def bulkForCommutingAction (ρ : Representation ℂ Γ H) (hρ : IsUnitary ρ)
    (σ : Representation ℂ L H) (hσ : IsUnitary σ)
    (hc : ActionsCommute ρ σ) (D : ℕ) : Subrepresentation σ :=
  orthogonal σ hσ (exceptionalForCommutingAction ρ hρ σ hc D)

@[simp] theorem bulkForCommutingAction_toSubmodule (ρ : Representation ℂ Γ H)
    (hρ : IsUnitary ρ) (σ : Representation ℂ L H) (hσ : IsUnitary σ)
    (hc : ActionsCommute ρ σ) (D : ℕ) :
    (bulkForCommutingAction ρ hρ σ hσ hc D).toSubmodule =
      (bulk ρ hρ D).toSubmodule := rfl

end Unitary

section Equivalence

variable {L V H E : Type*} [Group L]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup H] [Module ℂ H]
  [AddCommGroup E] [Module ℂ E]

/-- Postcomposition by an actual representation equivalence transports
actual multiplicity spaces with no dimension-identification premise. -/
def intertwiningCongrRight (τ : Representation ℂ L V)
    {σ : Representation ℂ L H} {υ : Representation ℂ L E} (e : Representation.Equiv σ υ) :
    IntertwiningMap τ σ ≃ₗ[ℂ] IntertwiningMap τ υ where
  toFun f := e.toIntertwiningMap.comp f
  invFun f := e.symm.toIntertwiningMap.comp f
  left_inv f := by ext v; exact e.symm_apply_apply (f v)
  right_inv f := by ext v; exact e.apply_symm_apply (f v)
  map_add' f g := by ext v; exact map_add e _ _
  map_smul' z f := by ext v; exact map_smul e z _

end Equivalence

section PhysicalLowerBound

open Filter BulkMultiplicityOccurrence FiniteCharacterMultiplicity FiniteCharacterAsymptotics
open MultiplicityDeficitBounds

variable {L : Subgroup U2} [Fintype L]
variable {H : ℕ → Type*} [∀ n, AddCommGroup (H n)] [∀ n, Module ℂ (H n)]
  [∀ n, FiniteDimensional ℂ (H n)]

/-- The uniform finite-lift character lower bound is coordinate invariant.
The full action must be explicitly equivalent to the actual physical tensor
power; the loss is the actual dimension of the discarded invariant space. -/
theorem uniform_bulk_lower_bound_of_physical_equiv
    {ι : Type*} {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)] [∀ i, FiniteDimensional ℂ (V i)]
    (τ : ∀ i, Representation ℂ L (V i)) [∀ i, IsIrreducible (τ i)]
    (σ : ∀ n, Representation ℂ L (H n))
    (e : ∀ n, Representation.Equiv (physicalRepresentation L n) (σ n))
    (P Q : ∀ n, Subrepresentation (σ n))
    (hPQ : ∀ n, IsCompl (P n).toSubmodule (Q n).toSubmodule)
    (D κ : ℝ) (d : ℕ) (hκ : κ < Real.log 2)
    (hP : ∀ᶠ n : ℕ in atTop, (Module.finrank ℂ (P n).toSubmodule : ℝ) ≤
      D * (Real.exp (κ * n) * (n : ℝ) ^ d)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ i, AllowedAt (τ i) n →
      c * 2 ^ n ≤ (Module.finrank ℂ (IntertwiningMap (τ i) (Q n).toRepresentation) : ℝ) := by
  classical
  let K : ℝ := Nat.card (projectiveImage L)
  have hK : 0 < K := by
    dsimp [K]
    exact_mod_cast Nat.card_pos (α := projectiveImage L)
  let r : ℝ := 1 / (4 * K)
  have hr : 0 < r := by dsimp [r]; positivity
  obtain ⟨b, hb0, hb2, hb⟩ := finite_lift_trace_gap L
  have hrem := (character_remainder_littleO 1 b hb0.le hb2).bound hr
  have hexc := (exponential_polynomial_littleO D κ d hκ).bound hr
  refine ⟨2 * r, by positivity, ?_⟩
  filter_upwards [hP, hrem, hexc] with n hPn hremn hexcn
  intro i hi
  have : Nontrivial (V i) := IsSimpleModule.nontrivial ℂ[L] (τ i).asModule
  let a : ℝ := Module.finrank ℂ (V i)
  have ha : 1 ≤ a := by
    dsimp [a]
    exact_mod_cast Module.finrank_pos (R := ℂ) (M := V i)
  have ha0 : 0 ≤ a := le_trans (by norm_num) ha
  have hp : (0 : ℝ) < 2 ^ n := by positivity
  have hrn : b ^ n ≤ r * 2 ^ n := by
    simpa only [one_mul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hb0.le n),
      abs_of_pos hp] using hremn
  have hdn : (Module.finrank ℂ (P n).toSubmodule : ℝ) ≤ r * 2 ^ n :=
    hPn.trans ((le_abs_self _).trans (by
      simpa only [Real.norm_eq_abs, abs_of_pos hp] using hexcn))
  have herr := physical_multiplicity_error_of_trace_gap (τ i) hb0.le hb n hi
  rw [(intertwiningCongrRight (τ i) (e n)).finrank_eq] at herr
  have hbound := bulk_lower_bound_of_error (τ i) (σ n) (P n) (Q n) (hPQ n) herr hdn
  have hre := mul_le_mul_of_nonneg_left hrn ha0
  have hmain : (a / K) * 2 ^ n = 4 * (a * (r * 2 ^ n)) := by
    dsimp [r]
    field_simp
  have heprod := mul_nonneg (sub_nonneg.mpr ha) (mul_nonneg hr.le hp.le)
  change (a / K) * 2 ^ n - a * b ^ n - r * 2 ^ n ≤ _ at hbound
  nlinarith

end PhysicalLowerBound


section Families

open Filter BulkMultiplicityOccurrence FiniteCharacterMultiplicity FiniteCharacterAsymptotics

variable {L : Subgroup U2} [Fintype L]
variable {Γ H : ℕ → Type*} [∀ n, Group (Γ n)]
  [∀ n, NormedAddCommGroup (H n)] [∀ n, InnerProductSpace ℂ (H n)]
  [∀ n, FiniteDimensional ℂ (H n)]

/-- The common constant and eventual index work for every actual simple
type of the bulk, even though both the type and its vector space vary with n. -/
theorem uniform_canonical_bulk_type_bound
    (ρ : ∀ n, Representation ℂ (Γ n) (H n)) (hρ : ∀ n, IsUnitary (ρ n))
    (σ : ∀ n, Representation ℂ L (H n)) (hσ : ∀ n, IsUnitary (σ n))
    (hc : ∀ n, ActionsCommute (ρ n) (σ n))
    (e : ∀ n, Representation.Equiv (physicalRepresentation L n) (σ n))
    (D : ℝ) (d : ℕ)
    (hcomm : ∀ᶠ n : ℕ in atTop,
      (Module.finrank ℂ (commutant (ρ n)) : ℝ) ≤ D * (n : ℝ) ^ d)
    (κ : ℝ) (hκ : κ < Real.log 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      ∀ T : Submodule ℂ[L]
        (bulkForCommutingAction (ρ n) (hρ n) (σ n) (hσ n) (hc n)
          (threshold κ n)).toRepresentation.asModule,
      IsSimpleModule ℂ[L] T →
      c * 2 ^ n ≤ (Module.finrank ℂ (IntertwiningMap
        (Subrepresentation.ofSubmodule' T).toRepresentation
        (bulkForCommutingAction (ρ n) (hρ n) (σ n) (hσ n) (hc n)
          (threshold κ n)).toRepresentation) : ℝ) := by
  let P := fun n => exceptionalForCommutingAction (ρ n) (hρ n) (σ n) (hc n) (threshold κ n)
  let Q := fun n => bulkForCommutingAction (ρ n) (hρ n) (σ n) (hσ n) (hc n) (threshold κ n)
  let I := Σ n, {T : Submodule ℂ[L] (Q n).toRepresentation.asModule // IsSimpleModule ℂ[L] T}
  let τ := fun i : I => (Subrepresentation.ofSubmodule' i.2.val).toRepresentation
  have hτ : ∀ i : I, IsIrreducible (τ i) := by
    intro i
    have := i.2.property
    exact irreducible_of_simple_submodule (Q i.1).toRepresentation i.2.val
  letI : ∀ i : I, IsIrreducible (τ i) := hτ
  have hP : ∀ᶠ n : ℕ in atTop, (Module.finrank ℂ (P n).toSubmodule : ℝ) ≤
      D * (Real.exp (κ * n) * (n : ℝ) ^ d) := by
    filter_upwards [hcomm] with n hn
    calc
      _ ≤ Real.exp (κ * n) * (Module.finrank ℂ (commutant (ρ n)) : ℝ) :=
        exceptionalAt_finrank_le ρ hρ κ n
      _ ≤ Real.exp (κ * n) * (D * (n : ℝ) ^ d) :=
        mul_le_mul_of_nonneg_left hn (Real.exp_pos _).le
      _ = _ := by ring
  obtain ⟨c, hcpos, hb⟩ := uniform_bulk_lower_bound_of_physical_equiv τ σ e P Q
    (fun n => (P n).toSubmodule.isCompl_orthogonal) D κ d hκ hP
  refine ⟨c, hcpos, ?_⟩
  filter_upwards [hb] with n hn
  intro T hT
  have hσa : AllowedAt (σ n) n := allowedAt_of_injective_intertwiner
    (σ n) (physicalRepresentation L n) (physicalRepresentation_allowedAt n)
    (e n).symm.toIntertwiningMap (e n).symm.toLinearEquiv.injective
  exact hn ⟨n, T, hT⟩ (allowedAt_subrepresentation (Q n).toRepresentation
    (allowedAt_subrepresentation (σ n) hσa (Q n)) (Subrepresentation.ofSubmodule' T))

/-- Actual finite-lift characters and the actual bulk equality give the
source's full irreducible dimension gap. There is no spectral-gap assumption.
The equality premise is intended for the proved analytic bulk theorem. -/
theorem irreducible_gap_of_actual_bulk
    (ρ : ∀ n, Representation ℂ (Γ n) (H n)) (hρ : ∀ n, IsUnitary (ρ n))
    (σ : ∀ n, Representation ℂ L (H n)) (hσ : ∀ n, IsUnitary (σ n))
    (hc : ∀ n, ActionsCommute (ρ n) (σ n))
    (e : ∀ n, Representation.Equiv (physicalRepresentation L n) (σ n))
    (D : ℝ) (d : ℕ)
    (hcomm : ∀ᶠ n : ℕ in atTop,
      (Module.finrank ℂ (commutant (ρ n)) : ℝ) ≤ D * (n : ℝ) ^ d)
    (hbulk : ∀ κ : ℝ, 0 < κ → κ < Real.log 2 → ∀ᶠ n : ℕ in atTop,
      commutant (bulk (ρ n) (hρ n) (threshold κ n)).toRepresentation =
        actionSpan (bulkForCommutingAction (ρ n) (hρ n) (σ n) (hσ n) (hc n)
          (threshold κ n)).toRepresentation) :
    HasIrreducibleDimensionGap ρ := by
  intro κ hκpos hκ
  obtain ⟨c, hcpos, hb⟩ := uniform_canonical_bulk_type_bound ρ hρ σ hσ hc e D d hcomm κ hκ
  refine ⟨c, hcpos, ?_⟩
  filter_upwards [hb, hbulk κ hκpos hκ] with n hn heq
  intro S hS
  have : IsSimpleModule ℂ[Γ n] S := hS
  rcases simple_dimension_dichotomy (ρ n) (hρ n) (threshold κ n)
    (bulkForCommutingAction (ρ n) (hρ n) (σ n) (hσ n) (hc n)
      (threshold κ n)).toRepresentation
    (subrepresentation_isUnitary (σ n) (hσ n) _) heq (c * 2 ^ n) hn S with hs | hl
  · exact Or.inl ((le_threshold_iff _ n κ).mp hs)
  · exact Or.inr hl

/-- The fixed canonical space is subexponential after the actual bulk/character
assembly. The polynomial initial commutant bound is explicit. -/
theorem canonical_exceptional_subexponential_of_actual_bulk
    (ρ : ∀ n, Representation ℂ (Γ n) (H n)) (hρ : ∀ n, IsUnitary (ρ n))
    (σ : ∀ n, Representation ℂ L (H n)) (hσ : ∀ n, IsUnitary (σ n))
    (hc : ∀ n, ActionsCommute (ρ n) (σ n))
    (e : ∀ n, Representation.Equiv (physicalRepresentation L n) (σ n))
    (D : ℝ) (d : ℕ)
    (hcomm : ∀ᶠ n : ℕ in atTop,
      (Module.finrank ℂ (commutant (ρ n)) : ℝ) ≤ D * (n : ℝ) ^ d)
    (hbulk : ∀ κ : ℝ, 0 < κ → κ < Real.log 2 → ∀ᶠ n : ℕ in atTop,
      commutant (bulk (ρ n) (hρ n) (threshold κ n)).toRepresentation =
        actionSpan (bulkForCommutingAction (ρ n) (hρ n) (σ n) (hσ n) (hc n)
          (threshold κ n)).toRepresentation)
    (κ₀ : ℝ) (hκ₀pos : 0 < κ₀) (hκ₀ : κ₀ < Real.log 2) :
    Subexponential (fun n => Module.finrank ℂ (exceptionalAt ρ κ₀ n).toSubmodule) := by
  apply exceptional_subexponential_of_polynomial_commutant ρ hρ
    (irreducible_gap_of_actual_bulk ρ hρ σ hσ hc e D d hcomm hbulk)
    (Polynomial.C D * Polynomial.X ^ d) _ κ₀ hκ₀pos hκ₀
  simpa using hcomm

end Families

end
end AdditiveDichotomyRebuild.UnaryBootstrapSpectralGap
