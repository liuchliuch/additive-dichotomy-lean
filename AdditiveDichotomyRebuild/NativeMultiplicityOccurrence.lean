import AdditiveDichotomyRebuild.NativeUnaryBootstrapAssembly
import AdditiveDichotomyRebuild.CompleteMultiplicityTypes

/-!
# Actual native multiplicities and complete occurring types

The finite group is the actual special-unitary lift of the unary symmetry
group. Every representation and discarded multiplicity below is defined on
the canonical physical bulk and exceptional space of the native width group.
-/
namespace AdditiveDichotomyRebuild.NativeMultiplicityOccurrence

open GateSemantics ProjectiveTower TensorSquareReduction
open NativeUnaryBootstrapAssembly ActualUnaryBootstrap
open FiniteCharacterAsymptotics FiniteCharacterMultiplicity
open MutualCommutantMultiplicity CompleteMultiplicityTypes
open ExceptionalThresholdStability Representation Filter
open scoped Topology MonoidAlgebra

noncomputable section
set_option backward.isDefEq.respectTransparency false

local instance physicalHilbertInner (n : ℕ) :
    InnerProductSpace ℂ (EuclideanSpace ℂ (Bits n)) :=
  PiLp.innerProductSpace (fun _ : Bits n => ℂ)

variable (G : GateLibrary) (hf : AllWidthsProjectivelyFinite G)
  (hm : ¬ SatisfiesMonomialCondition G) (hexact : HasExactUnaryCharacters G)

/-- The native width group acting on its canonical bulk. -/
abbrev bulkGamma (κ : ℝ) (n : ℕ) :=
  ((sourceHypotheses G hf hm hexact).gammaBulk κ n).toRepresentation

/-- The actual finite unary lift acting on that same bulk. -/
abbrev bulkLift (κ : ℝ) (n : ℕ) :=
  ((sourceHypotheses G hf hm hexact).liftBulk κ n).toRepresentation

/-- The actual Γ-multiplicity representation of a finite-lift type. -/
abbrev multiplicity {V : Type*} [AddCommGroup V] [Module ℂ V]
    (κ : ℝ) (τ : Representation ℂ (characterLift G hf hm) V) (n : ℕ) :=
  (sourceHypotheses G hf hm hexact).bulkMultiplicity κ τ n

/-- The nonnegative multiplicity discarded into the canonical exceptional space. -/
abbrev discarded {V : Type*} [AddCommGroup V] [Module ℂ V]
    (κ : ℝ) (τ : Representation ℂ (characterLift G hf hm) V) (n : ℕ) : ℕ :=
  (sourceHypotheses G hf hm hexact).discardedMultiplicity κ τ n

/-- The physical multiplicity splits exactly into discarded and bulk parts,
at every width and for every finite-dimensional type. -/
theorem native_multiplicity_split {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (κ : ℝ)
    (τ : Representation ℂ (characterLift G hf hm) V) (n : ℕ) :
    Module.finrank ℂ (multiplicitySpace τ n) =
      discarded G hf hm hexact κ τ n +
        Module.finrank ℂ (IntertwiningMap τ (bulkLift G hf hm hexact κ n)) :=
  (sourceHypotheses G hf hm hexact).multiplicity_split κ τ n

/-- A single strict exponential error rate works for any family of types.
The denominator is the order of the actual projective unary group K. -/
theorem native_uniform_character_error
    {ι : Type*} {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    [∀ i, FiniteDimensional ℂ (V i)] (κ : ℝ)
    (τ : ∀ i, Representation ℂ (characterLift G hf hm) (V i)) :
    ∃ b : ℝ, 0 < b ∧ b < 2 ∧ ∀ n i, AllowedAt (τ i) n →
      |(Module.finrank ℂ (IntertwiningMap (τ i) (bulkLift G hf hm hexact κ n)) : ℝ) -
        (((Module.finrank ℂ (V i) : ℝ) / Nat.card (UnarySymmetryGroups.K G)) * 2 ^ n -
          discarded G hf hm hexact κ (τ i) n)| ≤
        (Module.finrank ℂ (V i) : ℝ) * b ^ n := by
  simpa only [characterLift_projective_card G hf hm hexact] using
    (sourceHypotheses G hf hm hexact).uniform_bulk_multiplicity_character_error κ τ

/-- Every discarded simple multiplicity is bounded by the same actual
exceptional-space dimension, including for width-dependent choices of type. -/
theorem native_discarded_le_exceptional {V : Type*} [AddCommGroup V] [Module ℂ V]
    (κ : ℝ) (τ : Representation ℂ (characterLift G hf hm) V) [IsIrreducible τ]
    (n : ℕ) :
    discarded G hf hm hexact κ τ n ≤
      Module.finrank ℂ
        (exceptionalAt (CanonicalNativeBulk.physicalRepresentation G) κ n).toSubmodule :=
  (sourceHypotheses G hf hm hexact).discardedMultiplicity_le κ τ n

/-- The discarded term is subexponential uniformly over arbitrary families
of simple finite-lift types. -/
theorem native_uniform_discarded_subexponential
    {ι : Type*} {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (κ : ℝ) (hκpos : 0 < κ) (hκ : κ < Real.log 2)
    (τ : ∀ i, Representation ℂ (characterLift G hf hm) (V i))
    [∀ i, IsIrreducible (τ i)] :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ i,
      (discarded G hf hm hexact κ (τ i) n : ℝ) ≤ Real.exp (ε * n) :=
  (sourceHypotheses G hf hm hexact).uniform_discardedMultiplicity_subexponential
    κ hκpos hκ τ

/-- All allowed types occur with a uniform exponential lower bound, their
actual Γ-multiplicity modules are irreducible, and inequivalent finite-lift
types give inequivalent Γ-modules, at one common eventual width. -/
theorem native_uniform_allowed_types
    {ι : Type*} {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    [∀ i, FiniteDimensional ℂ (V i)]
    (κ : ℝ) (hκpos : 0 < κ) (hκ : κ < Real.log 2)
    (τ : ∀ i, Representation ℂ (characterLift G hf hm) (V i))
    [∀ i, IsIrreducible (τ i)] :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      (∀ i, AllowedAt (τ i) n →
        c * 2 ^ n ≤
          (Module.finrank ℂ (IntertwiningMap (τ i) (bulkLift G hf hm hexact κ n)) : ℝ) ∧
        IsIrreducible (multiplicity G hf hm hexact κ (τ i) n)) ∧
      (∀ i j, AllowedAt (τ i) n →
        (¬ Nonempty (Representation.Equiv (τ i) (τ j))) →
        ¬ Nonempty (Representation.Equiv
          (multiplicity G hf hm hexact κ (τ i) n)
          (multiplicity G hf hm hexact κ (τ j) n))) := by
  let h := sourceHypotheses G hf hm hexact
  obtain ⟨c, hc, hb⟩ := h.uniform_allowed_bulk_lower_bound κ hκ τ
  refine ⟨c, hc, ?_⟩
  filter_upwards [hb, h.uniform_allowed_bulk_multiplicity_irreducible κ hκpos hκ τ,
    h.uniform_allowed_bulk_multiplicity_inequivalent κ hκpos hκ τ] with n hn hi he
  exact ⟨fun i ha => ⟨hn i ha, hi i ha⟩, he⟩

/-- Every finite-lift type actually inside the canonical bulk has the
required scalar character at its physical width. -/
theorem native_bulk_type_allowed (κ : ℝ) (n : ℕ)
    (T : Submodule ℂ[characterLift G hf hm] (bulkLift G hf hm hexact κ n).asModule) :
    AllowedAt (Subrepresentation.ofSubmodule' T).toRepresentation n := by
  let h := sourceHypotheses G hf hm hexact
  have hp : AllowedAt (liftRepresentation (characterLift G hf hm) n) n :=
    BulkMultiplicityOccurrence.allowedAt_of_injective_intertwiner
      (liftRepresentation (characterLift G hf hm) n)
      (FiniteCharacterMultiplicity.physicalRepresentation (characterLift G hf hm) n)
      (BulkMultiplicityOccurrence.physicalRepresentation_allowedAt n)
      (physicalLiftEquiv (characterLift G hf hm) n).symm.toIntertwiningMap
      (physicalLiftEquiv (characterLift G hf hm) n).symm.toLinearEquiv.injective
  exact BulkMultiplicityOccurrence.allowedAt_subrepresentation
    (bulkLift G hf hm hexact κ n)
    (BulkMultiplicityOccurrence.allowedAt_subrepresentation
      (liftRepresentation (characterLift G hf hm) n) hp (h.liftBulk κ n))
    (Subrepresentation.ofSubmodule' T)

/-- Every simple native Γ-subrepresentation of the actual bulk is one of
the multiplicity modules of an actual allowed simple finite-lift type. -/
theorem native_simple_types_complete (κ : ℝ) (hκpos : 0 < κ) :
    ∀ᶠ n : ℕ in atTop,
      ∀ S : Subrepresentation (bulkGamma G hf hm hexact κ n),
        IsIrreducible S.toRepresentation →
        ∃ T : Submodule ℂ[characterLift G hf hm] (bulkLift G hf hm hexact κ n).asModule,
          IsSimpleModule ℂ[characterLift G hf hm] T ∧
          AllowedAt (Subrepresentation.ofSubmodule' T).toRepresentation n ∧
          Nonempty (Representation.Equiv
            (multiplicity G hf hm hexact κ (Subrepresentation.ofSubmodule' T).toRepresentation n)
            S.toRepresentation) := by
  let h := sourceHypotheses G hf hm hexact
  filter_upwards [h.eventually_bulk_commutant_eq κ hκpos] with n heq
  intro S hS
  have := hS
  obtain ⟨T, hT, e⟩ := unitary_multiplicity_types_complete
    (bulkGamma G hf hm hexact κ n) (bulkLift G hf hm hexact κ n)
    (h.gammaBulk_unitary κ n) (h.liftBulk_unitary κ n) heq S
  exact ⟨T, hT, native_bulk_type_allowed G hf hm hexact κ n T, e⟩

/-- The completeness statement also identifies dimensions of literal
simple group-algebra submodules of the native bulk. -/
theorem native_simple_submodule_finrank (κ : ℝ) (hκpos : 0 < κ) :
    ∀ᶠ n : ℕ in atTop,
      ∀ S : Submodule ℂ[widthGroup G n] (bulkGamma G hf hm hexact κ n).asModule,
        IsSimpleModule ℂ[widthGroup G n] S →
        ∃ T : Submodule ℂ[characterLift G hf hm] (bulkLift G hf hm hexact κ n).asModule,
          IsSimpleModule ℂ[characterLift G hf hm] T ∧
          AllowedAt (Subrepresentation.ofSubmodule' T).toRepresentation n ∧
          Module.finrank ℂ S = Module.finrank ℂ
            (IntertwiningMap (Subrepresentation.ofSubmodule' T).toRepresentation
              (bulkLift G hf hm hexact κ n)) := by
  let h := sourceHypotheses G hf hm hexact
  filter_upwards [h.eventually_bulk_commutant_eq κ hκpos] with n heq
  intro S hS
  have := hS
  obtain ⟨T, hT, he⟩ := unitary_simple_submodule_finrank_eq_multiplicity
    (bulkGamma G hf hm hexact κ n) (bulkLift G hf hm hexact κ n)
    (h.gammaBulk_unitary κ n) (h.liftBulk_unitary κ n) heq S
  exact ⟨T, hT, native_bulk_type_allowed G hf hm hexact κ n T, he⟩

end
end AdditiveDichotomyRebuild.NativeMultiplicityOccurrence
