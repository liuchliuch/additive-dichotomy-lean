import AdditiveDichotomyRebuild.NativeFiniteIrreducibleTypes
import AdditiveDichotomyRebuild.FiniteMultiplicityEvaluation

/-!
# Literal finite-lift tensor decomposition of the canonical native bulk

The simple finite-lift types are constructed from its regular representation.
The direct sum uses the actual Hom spaces into the canonical physical bulk,
and its map is literal evaluation. Completeness, semisimplicity and
bijectivity are derived from the original native hypotheses.
-/
namespace AdditiveDichotomyRebuild.NativeFiniteLiftBulkDecomposition

open GateSemantics ProjectiveTower TensorSquareReduction Representation
open NativeUnaryBootstrapAssembly NativeMultiplicityOccurrence
open NativeFiniteIrreducibleTypes FiniteMultiplicityEvaluation
open ActualUnaryBootstrap FiniteCharacterAsymptotics
open scoped MonoidAlgebra TensorProduct Classical

noncomputable section
set_option backward.isDefEq.respectTransparency false

local instance physicalHilbertInner (n : ℕ) :
    InnerProductSpace ℂ (EuclideanSpace ℂ (Bits n)) :=
  PiLp.innerProductSpace (fun _ : Bits n => ℂ)

variable (G : GateLibrary) (hf : AllWidthsProjectivelyFinite G)
  (hm : ¬ SatisfiesMonomialCondition G)

/-- A single finite complete type index for the actual lift, independent of width. -/
abbrev LiftTypeIndex := NativeFiniteIrreducibleTypes.TypeIndex (characterLift G hf hm)

local instance liftTypeDecEq : DecidableEq (LiftTypeIndex G hf hm) := Classical.decEq _

abbrev LiftTypeCarrier (i : LiftTypeIndex G hf hm) :=
  NativeFiniteIrreducibleTypes.Carrier (characterLift G hf hm) i

abbrev liftTypeRepresentation (i : LiftTypeIndex G hf hm) :
    Representation ℂ (characterLift G hf hm) (LiftTypeCarrier G hf hm i) :=
  NativeFiniteIrreducibleTypes.typeRepresentation (characterLift G hf hm) i

/-- The exact width-dependent allowed subset of that fixed finite type family. -/
def AllowedTypeIndex (n : ℕ) :=
  {i : LiftTypeIndex G hf hm // AllowedAt (liftTypeRepresentation G hf hm i) n}

noncomputable instance allowedTypeFintype (n : ℕ) : Fintype (AllowedTypeIndex G hf hm n) := by
  classical
  unfold AllowedTypeIndex
  infer_instance

abbrev AllowedTypeCarrier (n : ℕ) (i : AllowedTypeIndex G hf hm n) :=
  LiftTypeCarrier G hf hm i.val

abbrev allowedTypeRepresentation (n : ℕ) (i : AllowedTypeIndex G hf hm n) :
    Representation ℂ (characterLift G hf hm) (AllowedTypeCarrier G hf hm n i) :=
  liftTypeRepresentation G hf hm i.val

variable (hexact : HasExactUnaryCharacters G) (κ : ℝ) (n : ℕ)

/-- The actual bulk carries the native width scalar character. -/
theorem bulkLift_allowed : AllowedAt (bulkLift G hf hm hexact κ n) n := by
  let h := sourceHypotheses G hf hm hexact
  have hp : AllowedAt (liftRepresentation (characterLift G hf hm) n) n :=
    BulkMultiplicityOccurrence.allowedAt_of_injective_intertwiner
      (liftRepresentation (characterLift G hf hm) n)
      (FiniteCharacterMultiplicity.physicalRepresentation (characterLift G hf hm) n)
      (BulkMultiplicityOccurrence.physicalRepresentation_allowedAt n)
      (physicalLiftEquiv (characterLift G hf hm) n).symm.toIntertwiningMap
      (physicalLiftEquiv (characterLift G hf hm) n).symm.toLinearEquiv.injective
  exact BulkMultiplicityOccurrence.allowedAt_subrepresentation
    (liftRepresentation (characterLift G hf hm) n) hp (h.liftBulk κ n)

/-- Semisimplicity is a conclusion of the actual restricted unitary action. -/
instance bulkLiftSemisimple :
    IsSemisimpleModule ℂ[characterLift G hf hm] (bulkLift G hf hm hexact κ n).asModule :=
  CanonicalExceptionalSpace.unitary_semisimple_asModule (bulkLift G hf hm hexact κ n)
    ((sourceHypotheses G hf hm hexact).liftBulk_unitary κ n)

theorem liftTypes_pairwise (i j : LiftTypeIndex G hf hm)
    (he : Nonempty (Representation.Equiv
      (liftTypeRepresentation G hf hm i) (liftTypeRepresentation G hf hm j))) : i = j :=
  NativeFiniteIrreducibleTypes.typeRepresentation_injective _ i j he.some

theorem liftTypes_complete (S : Subrepresentation (bulkLift G hf hm hexact κ n))
    (hS : Representation.IsIrreducible S.toRepresentation) :
    ∃ i, Nonempty (Representation.Equiv (liftTypeRepresentation G hf hm i) S.toRepresentation) := by
  have := hS
  exact NativeFiniteIrreducibleTypes.typeRepresentation_complete _ S.toRepresentation

theorem allowedTypes_pairwise (i j : AllowedTypeIndex G hf hm n)
    (he : Nonempty (Representation.Equiv
      (allowedTypeRepresentation G hf hm n i) (allowedTypeRepresentation G hf hm n j))) : i = j := by
  apply Subtype.ext
  exact liftTypes_pairwise G hf hm i.val j.val he

/-- Every simple constituent of the physical bulk is represented in the
allowed subtype of the fixed finite family. -/
theorem allowedTypes_complete (S : Subrepresentation (bulkLift G hf hm hexact κ n))
    (hS : Representation.IsIrreducible S.toRepresentation) :
    ∃ i, Nonempty (Representation.Equiv (allowedTypeRepresentation G hf hm n i) S.toRepresentation) := by
  obtain ⟨i, ⟨e⟩⟩ := liftTypes_complete G hf hm hexact κ n S hS
  have hallowed : AllowedAt (liftTypeRepresentation G hf hm i) n :=
    BulkMultiplicityOccurrence.allowedAt_of_injective_intertwiner
      (liftTypeRepresentation G hf hm i) S.toRepresentation
      (BulkMultiplicityOccurrence.allowedAt_subrepresentation
        (bulkLift G hf hm hexact κ n) (bulkLift_allowed G hf hm hexact κ n) S)
      e.toIntertwiningMap e.toLinearEquiv.injective
  exact ⟨⟨i, hallowed⟩, ⟨e⟩⟩

/-- The actual direct sum over the fixed finite irreducible type family. -/
abbrev BulkDecompositionSource :=
  EvaluationSource (liftTypeRepresentation G hf hm) (bulkLift G hf hm hexact κ n)

/-- The manuscript's direct sum over exactly the allowed types. -/
abbrev AllowedBulkDecompositionSource :=
  EvaluationSource (allowedTypeRepresentation G hf hm n) (bulkLift G hf hm hexact κ n)

/-- Actual evaluation is a linear equivalence onto the canonical physical bulk.
No completeness or decomposition map is an input. -/
def bulkEvaluationEquiv :
    BulkDecompositionSource G hf hm hexact κ n ≃ₗ[ℂ] CanonicalNativeBulk.bulk G κ n :=
  evaluationEquiv (liftTypeRepresentation G hf hm) (bulkLift G hf hm hexact κ n)
    (liftTypes_pairwise G hf hm) (liftTypes_complete G hf hm hexact κ n)

/-- The same literal evaluation restricted to allowed types is already
bijective; nonallowed zero summands need not be included. -/
def allowedBulkEvaluationEquiv :
    AllowedBulkDecompositionSource G hf hm hexact κ n ≃ₗ[ℂ] CanonicalNativeBulk.bulk G κ n :=
  evaluationEquiv (allowedTypeRepresentation G hf hm n) (bulkLift G hf hm hexact κ n)
    (allowedTypes_pairwise G hf hm n) (allowedTypes_complete G hf hm hexact κ n)

@[simp] theorem bulkEvaluationEquiv_lof_tmul (i : LiftTypeIndex G hf hm)
    (v : LiftTypeCarrier G hf hm i)
    (f : IntertwiningMap (liftTypeRepresentation G hf hm i) (bulkLift G hf hm hexact κ n)) :
    bulkEvaluationEquiv G hf hm hexact κ n (DirectSum.lof ℂ _ _ i (v ⊗ₜ[ℂ] f)) = f v := by
  exact evaluationEquiv_lof_tmul (liftTypeRepresentation G hf hm) (bulkLift G hf hm hexact κ n)
    (liftTypes_pairwise G hf hm) (liftTypes_complete G hf hm hexact κ n) i v f

@[simp] theorem allowedBulkEvaluationEquiv_lof_tmul (i : AllowedTypeIndex G hf hm n)
    (v : AllowedTypeCarrier G hf hm n i)
    (f : IntertwiningMap (allowedTypeRepresentation G hf hm n i) (bulkLift G hf hm hexact κ n)) :
    allowedBulkEvaluationEquiv G hf hm hexact κ n (DirectSum.lof ℂ _ _ i (v ⊗ₜ[ℂ] f)) = f v := by
  exact evaluationEquiv_lof_tmul (allowedTypeRepresentation G hf hm n)
    (bulkLift G hf hm hexact κ n)
    (allowedTypes_pairwise G hf hm n) (allowedTypes_complete G hf hm hexact κ n) i v f

/-- On the explicit direct sum, L acts on the type factor only. -/
abbrev bulkLiftOnDecomposition :=
  liftSource (liftTypeRepresentation G hf hm) (bulkLift G hf hm hexact κ n)

/-- On the explicit direct sum, Γ acts on the actual Hom multiplicity only. -/
abbrev bulkGammaOnDecomposition :=
  gammaSource (liftTypeRepresentation G hf hm) (bulkLift G hf hm hexact κ n)
    (bulkGamma G hf hm hexact κ n) ((sourceHypotheses G hf hm hexact).bulk_actions_commute κ n)

abbrev allowedBulkLiftOnDecomposition :=
  liftSource (allowedTypeRepresentation G hf hm n) (bulkLift G hf hm hexact κ n)

abbrev allowedBulkGammaOnDecomposition :=
  gammaSource (allowedTypeRepresentation G hf hm n) (bulkLift G hf hm hexact κ n)
    (bulkGamma G hf hm hexact κ n) ((sourceHypotheses G hf hm hexact).bulk_actions_commute κ n)

/-- The actual evaluation decomposition is L-equivariant. -/
def bulkEvaluationLiftEquiv :
    Representation.Equiv (bulkLiftOnDecomposition G hf hm hexact κ n)
      (bulkLift G hf hm hexact κ n) :=
  evaluationLiftEquiv (liftTypeRepresentation G hf hm) (bulkLift G hf hm hexact κ n)
    (liftTypes_pairwise G hf hm) (liftTypes_complete G hf hm hexact κ n)

/-- The same actual evaluation decomposition is Γ-equivariant. -/
def bulkEvaluationGammaEquiv :
    Representation.Equiv (bulkGammaOnDecomposition G hf hm hexact κ n)
      (bulkGamma G hf hm hexact κ n) :=
  evaluationGammaEquiv (ρ := bulkGamma G hf hm hexact κ n)
    (hcomm := (sourceHypotheses G hf hm hexact).bulk_actions_commute κ n)
    (liftTypeRepresentation G hf hm) (bulkLift G hf hm hexact κ n)
    (liftTypes_pairwise G hf hm) (liftTypes_complete G hf hm hexact κ n)

/-- Restricting the explicit sum to the allowed types preserves L-equivariance. -/
def allowedBulkEvaluationLiftEquiv :
    Representation.Equiv (allowedBulkLiftOnDecomposition G hf hm hexact κ n)
      (bulkLift G hf hm hexact κ n) :=
  evaluationLiftEquiv (allowedTypeRepresentation G hf hm n) (bulkLift G hf hm hexact κ n)
    (allowedTypes_pairwise G hf hm n) (allowedTypes_complete G hf hm hexact κ n)

/-- The allowed-type direct sum carries the actual Γ multiplicity action. -/
def allowedBulkEvaluationGammaEquiv :
    Representation.Equiv (allowedBulkGammaOnDecomposition G hf hm hexact κ n)
      (bulkGamma G hf hm hexact κ n) :=
  evaluationGammaEquiv (ρ := bulkGamma G hf hm hexact κ n)
    (hcomm := (sourceHypotheses G hf hm hexact).bulk_actions_commute κ n)
    (allowedTypeRepresentation G hf hm n) (bulkLift G hf hm hexact κ n)
    (allowedTypes_pairwise G hf hm n) (allowedTypes_complete G hf hm hexact κ n)

/-- These are certificates for one and the same linear map. -/
@[simp] theorem bulkEvaluationLiftEquiv_toLinearEquiv :
    (bulkEvaluationLiftEquiv G hf hm hexact κ n).toLinearEquiv =
      bulkEvaluationEquiv G hf hm hexact κ n := rfl

@[simp] theorem bulkEvaluationGammaEquiv_toLinearEquiv :
    (bulkEvaluationGammaEquiv G hf hm hexact κ n).toLinearEquiv =
      bulkEvaluationEquiv G hf hm hexact κ n := rfl

@[simp] theorem allowedBulkEvaluationLiftEquiv_toLinearEquiv :
    (allowedBulkEvaluationLiftEquiv G hf hm hexact κ n).toLinearEquiv =
      allowedBulkEvaluationEquiv G hf hm hexact κ n := rfl

@[simp] theorem allowedBulkEvaluationGammaEquiv_toLinearEquiv :
    (allowedBulkEvaluationGammaEquiv G hf hm hexact κ n).toLinearEquiv =
      allowedBulkEvaluationEquiv G hf hm hexact κ n := rfl

/-- The lift and width-group certificates use exactly the same evaluation. -/
theorem bulkEvaluation_common_map :
    (bulkEvaluationGammaEquiv G hf hm hexact κ n).toLinearEquiv =
      (bulkEvaluationLiftEquiv G hf hm hexact κ n).toLinearEquiv := rfl

theorem allowedBulkEvaluation_common_map :
    (allowedBulkEvaluationGammaEquiv G hf hm hexact κ n).toLinearEquiv =
      (allowedBulkEvaluationLiftEquiv G hf hm hexact κ n).toLinearEquiv := rfl

end
end AdditiveDichotomyRebuild.NativeFiniteLiftBulkDecomposition
