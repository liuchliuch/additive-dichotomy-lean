import AdditiveDichotomyRebuild.UnaryBootstrapSpectralGap
import AdditiveDichotomyRebuild.RestrictedBulkCommutant
import AdditiveDichotomyRebuild.UnitaryTensorTransport

/-!
# The unary bootstrap on physical actions

In `analytic:unary-bootstrap`, the unitary Γ-action and the finite lift
are represented by matrices. These matrices determine the representations,
dimensions and cutoffs used below.
-/

namespace AdditiveDichotomyRebuild.ActualUnaryBootstrap

open scoped MonoidAlgebra Topology Matrix
open Filter Representation GateSemantics CanonicalExceptionalSpace ExceptionalThresholdStability
open UnaryBootstrapSpectralGap RestrictedBulkCommutant FiniteMomentCommutant
open MutualCommutantMultiplicity FiniteCharacterMultiplicity FiniteCharacterAsymptotics
open ActualUnaryBulkExclusion BulkUnaryOverlap BulkTensorGeometry BulkDensitySpectrum
open CoherentExcitationDecay PolynomialExcitationRecurrence CoherentSphereResolution
open SymmetricOccupationDimension ProjectiveTower PolynomialAnnihilationBridge
open CoherentFiniteZeroCaps ArbitraryVacuumExcitationDecay

noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

local instance physicalHilbertInner (n : ℕ) :
    InnerProductSpace ℂ (EuclideanSpace ℂ (GateSemantics.Bits n)) :=
  PiLp.innerProductSpace (fun _ : GateSemantics.Bits n => ℂ)

/-- Matrix unitarity is the actual Hilbert-space unitary condition. -/
theorem euclideanRepresentation_isUnitary {r Γ : Type*} [Fintype r] [DecidableEq r] [Group Γ]
    (U : Γ →* Matrix r r ℂ) (hU : ∀ g, (U g)ᴴ * U g = 1) :
    CanonicalExceptionalSpace.IsUnitary (euclideanRepresentation U) := by
  intro g x y
  exact UnitaryTensorTransport.matrixAction_inner (U g) (hU g) x y

/-- The finite lift acts by its literal tensor-power matrices. -/
abbrev liftMatrices (L : Subgroup U2) (n : ℕ) := tensorMatrixHom L n

/-- The finite lift on the physical Hilbert space. -/
abbrev liftRepresentation (L : Subgroup U2) (n : ℕ) := euclideanTensorRepresentation L n

/-- Conversion from the literal coordinate functions used by character theory
is a checked representation equivalence, with no basis-identification input. -/
def physicalLiftEquiv (L : Subgroup U2) (n : ℕ) :
    Representation.Equiv (physicalRepresentation L n) (liftRepresentation L n) where
  toLinearEquiv := (WithLp.linearEquiv 2 ℂ (State n)).symm
  isIntertwining' a := by ext x i; rfl

theorem liftRepresentation_isUnitary (L : Subgroup U2) (n : ℕ) :
    CanonicalExceptionalSpace.IsUnitary (liftRepresentation L n) :=
  euclideanRepresentation_isUnitary (liftMatrices L n)
    (fun a => UnitaryTensorTransport.tensorMatrix_unitary n (matrix a.val) (matrix_isUnitary a.val).1)

/-- Actual matrix covariance is exactly the commuting-action premise. -/
theorem actionsCommute_of_matrix_covariance {Γ : Type*} [Group Γ]
    (U : Γ →* QubitMatrix n) (L : Subgroup U2)
    (hc : ∀ g (a : L), U g * tensorPower (matrix a.val) n = tensorPower (matrix a.val) n * U g) :
    ActionsCommute (euclideanRepresentation U) (liftRepresentation L n) := by
  intro g a
  change (Matrix.toEuclideanLin (U g)).comp
    (Matrix.toEuclideanLin (tensorPower (matrix a.val) n)) =
    (Matrix.toEuclideanLin (tensorPower (matrix a.val) n)).comp (Matrix.toEuclideanLin (U g))
  rw [← toEuclideanLin_mul, ← toEuclideanLin_mul, hc g a]

section Symmetry

variable {Γ : Type*} [Group Γ] {n : ℕ}

/-- The actual Γ-commutant embeds in the actual symmetric coefficient sector
because every physical wire permutation occurs in Γ. -/
def commutantSectorEmbedding (U : Γ →* QubitMatrix n)
    (hperm : ∀ s : Equiv.Perm (Fin n), ∃ g, U g = physicalPermutation s) :
    commutant (euclideanRepresentation U) →ₗ[ℂ] symmetricSector (α := Fin 2 × Fin 2) n where
  toFun T := ⟨(unaryMatrixEquiv n).symm (Matrix.toEuclideanLin.symm T.val), by
    apply symmetric_of_commutes_wirePermutations
    intro s
    obtain ⟨g, hg⟩ := hperm s
    have hc := (matrix_commutes_iff U (Matrix.toEuclideanLin.symm T.val)).mpr (by
      simpa using T.property)
    have he : unaryPhysicalMatrix n ((unaryMatrixEquiv n).symm
        (Matrix.toEuclideanLin.symm T.val)) = Matrix.toEuclideanLin.symm T.val :=
      (unaryMatrixEquiv n).apply_symm_apply _
    rw [he, ← hg]
    exact hc g⟩
  map_add' T S := by apply Subtype.ext; simp only [Submodule.coe_add, map_add]
  map_smul' c T := by apply Subtype.ext; simp only [Submodule.coe_smul, map_smul, RingHom.id_apply]

theorem commutantSectorEmbedding_injective (U : Γ →* QubitMatrix n)
    (hperm : ∀ s : Equiv.Perm (Fin n), ∃ g, U g = physicalPermutation s) :
    Function.Injective (commutantSectorEmbedding U hperm) := by
  intro T S h
  apply Subtype.ext
  exact Matrix.toEuclideanLin.symm.injective ((unaryMatrixEquiv n).symm.injective
    (congrArg Subtype.val h))

/-- The source's binomial bound is proved from actual physical permutations. -/
theorem physical_commutant_finrank_le_choose (U : Γ →* QubitMatrix n)
    (hperm : ∀ s : Equiv.Perm (Fin n), ∃ g, U g = physicalPermutation s) :
    Module.finrank ℂ (commutant (euclideanRepresentation U)) ≤ (n + 3).choose 3 := by
  have h := LinearMap.finrank_le_finrank_of_injective (commutantSectorEmbedding_injective U hperm)
  rw [finrank_symmetricSector_eq_dimension] at h
  simpa [symmetricDimension] using h

end Symmetry

section Families

variable {Γ : ℕ → Type*} [∀ n, Group (Γ n)]

/-- A monomial polynomial bound suitable for the uniform character estimate.
The n = 0 issue is handled by an honest eventual statement. -/
theorem physical_commutant_finrank_eventually_le_cubic
    (U : ∀ n, Γ n →* QubitMatrix n)
    (hperm : ∀ n (s : Equiv.Perm (Fin n)), ∃ g, U n g = physicalPermutation s) :
    ∀ᶠ n : ℕ in atTop,
      (Module.finrank ℂ (commutant (euclideanRepresentation (U n))) : ℝ) ≤ 64 * (n : ℝ) ^ 3 := by
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h := (physical_commutant_finrank_le_choose (U n) (hperm n)).trans
    (Nat.choose_le_pow (n + 3) 3)
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hb : (n : ℝ) + 3 ≤ 4 * n := by linarith
  have hc := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ n + 3) hb 3
  have h' : (Module.finrank ℂ (commutant (euclideanRepresentation (U n))) : ℝ) ≤
      ((n : ℝ) + 3) ^ 3 := by exact_mod_cast h
  nlinarith

/-- The actual canonical bulk satisfies the real exponential cutoff exactly,
including floor rounding and equality at an integer threshold. -/
theorem canonical_bulk_dimension_lower
    (U : ∀ n, Γ n →* QubitMatrix n) (hU : ∀ n g, (U n g)ᴴ * U n g = 1)
    (κ : ℝ) (n : ℕ) (S : Submodule ℂ (EuclideanSpace ℂ (GateSemantics.Bits n)))
    (hS : S ≤ (bulk (euclideanRepresentation (U n))
      (euclideanRepresentation_isUnitary (U n) (hU n)) (threshold κ n)).toSubmodule)
    (hS0 : S ≠ ⊥)
    (hSinv : BulkDensitySpectrum.Invariant (fun g => (BulkMatrixDensity.flattening (U n g)).toLinearMap) S) :
    Real.exp (κ * n) ≤ (Module.finrank ℂ S : ℝ) := by
  let P : Subrepresentation (euclideanRepresentation (U n)) :=
    { toSubmodule := S, apply_mem_toSubmodule := hSinv }
  have hP0 : P ≠ ⊥ := by
    intro he
    apply hS0
    exact congrArg Subrepresentation.toSubmodule he
  have hg := bulk_subrepresentation_finrank_gt (euclideanRepresentation (U n))
    (euclideanRepresentation_isUnitary (U n) (hU n)) (threshold κ n) P hP0 hS
  apply le_of_lt
  apply lt_of_not_ge
  intro he
  exact (Nat.not_le_of_lt hg) ((le_threshold_iff _ n κ).mpr he)


/-- Only the original source hypotheses: actual unitaries and permutations,
a commuting finite unary lift, the original common kernel, and its zero-ray
geometry. No commutant equality, multiplicity conclusion, or gap is a field. -/
structure SourceHypotheses (U : ∀ n, Γ n →* QubitMatrix n)
    (L : Subgroup U2) (ν : Type*) [Fintype ν] [DecidableEq ν] where
  unitary_left : ∀ n g, (U n g)ᴴ * U n g = 1
  unitary_right : ∀ n g, U n g * (U n g)ᴴ = 1
  permutations : ∀ n (s : Equiv.Perm (Fin n)), ∃ g, U n g = physicalPermutation s
  covariance : ∀ n g (a : L),
    U n g * tensorPower (matrix a.val) n = tensorPower (matrix a.val) n * U n g
  degree : ν → ℕ
  polynomial : ν → MvPolynomial (Fin 2 × Fin 2) ℂ
  homogeneous : ∀ j, (polynomial j).IsHomogeneous (degree j)
  commonKernel : UnaryCommonKernel (fun n g => U n g) polynomial
  lift_zero : ∀ (a : L) j, MvPolynomial.eval (normalizedUnaryRay a.val).ofLp (polynomial j) = 0
  lift_regular : ∀ a : L,
    ProjectiveJacobianInjective polynomial (normalizedUnaryRay a.val)
  singular : Set (ComplexSphere (Fin 2 × Fin 2))
  zero_cover : ∀ a : ComplexSphere (Fin 2 × Fin 2),
    (∀ j, MvPolynomial.eval a.val.ofLp (polynomial j) = 0) →
      a ∈ singular ∨ ∃ l : L, a ∈ CoherentFiniteZeroCaps.phaseRay (normalizedUnaryRay l.val)
  singular_rank_one : singular ⊆
    RankOneSchmidtNeighborhood.rankOneLegLocus (fun leg : UnaryLeg => unaryLegEquiv leg)

namespace SourceHypotheses

variable {U : ∀ n, Γ n →* QubitMatrix n} {L : Subgroup U2} [Fintype L]
  {ν : Type*} [Fintype ν] [DecidableEq ν]

/-- The canonical source Γ-action. -/
abbrev gamma (_h : SourceHypotheses U L ν) (n : ℕ) := euclideanRepresentation (U n)

/-- Its unitarity is derived from the actual physical matrices. -/
theorem gamma_unitary (h : SourceHypotheses U L ν) (n : ℕ) : IsUnitary (h.gamma n) :=
  euclideanRepresentation_isUnitary (U n) (h.unitary_left n)

/-- Covariance is checked before restricting either action. -/
theorem actions_commute (h : SourceHypotheses U L ν) (n : ℕ) :
    ActionsCommute (h.gamma n) (liftRepresentation L n) :=
  actionsCommute_of_matrix_covariance (U n) L (h.covariance n)

/-- The canonical Γ-bulk with the source's exact inclusive threshold. -/
abbrev gammaBulk (h : SourceHypotheses U L ν) (κ : ℝ) (n : ℕ) :=
  bulk (h.gamma n) (h.gamma_unitary n) (threshold κ n)

/-- The same actual subspace under the commuting finite-lift action. -/
abbrev liftBulk (h : SourceHypotheses U L ν) (κ : ℝ) (n : ℕ) :=
  bulkForCommutingAction (h.gamma n) (h.gamma_unitary n) (liftRepresentation L n)
    (liftRepresentation_isUnitary L n) (h.actions_commute n) (threshold κ n)

/-- Unitarity of the literal restricted Γ-action. -/
theorem gammaBulk_unitary (h : SourceHypotheses U L ν) (κ : ℝ) (n : ℕ) :
    CanonicalExceptionalSpace.IsUnitary (h.gammaBulk κ n).toRepresentation := by
  intro g x y
  exact h.gamma_unitary n g x.val y.val

/-- Unitarity of the literal restricted finite-lift action. -/
theorem liftBulk_unitary (h : SourceHypotheses U L ν) (κ : ℝ) (n : ℕ) :
    CanonicalExceptionalSpace.IsUnitary (h.liftBulk κ n).toRepresentation := by
  intro a x y
  exact liftRepresentation_isUnitary L n a x.val y.val

/-- The original analytic bulk theorem applied to the actual canonical bulk.
This discharges the bulk equality rather than treating it as an oracle. -/
theorem eventually_bulk_commutant_eq (h : SourceHypotheses U L ν)
    (κ : ℝ) (hκ : 0 < κ) :
    ∀ᶠ n : ℕ in atTop, commutant (h.gammaBulk κ n).toRepresentation =
      actionSpan (h.liftBulk κ n).toRepresentation := by
  have hb := analytic_bulk_unary U h.unitary_left h.unitary_right h.permutations
    (fun n => (h.gammaBulk κ n).toSubmodule)
    (fun n => (h.gammaBulk κ n).apply_mem_toSubmodule)
    h.degree h.polynomial h.homogeneous h.commonKernel
    (fun a : L => normalizedUnaryRay a.val) (fun a => normalizedUnaryRay_norm a.val)
    h.lift_zero h.lift_regular h.singular h.zero_cover h.singular_rank_one κ hκ
    (canonical_bulk_dimension_lower U h.unitary_left κ)
  filter_upwards [hb] with n hn
  exact commutant_eq_actionSpan_of_normalized_rays L n (U n) (h.unitary_left n)
    (h.gammaBulk κ n) (fun l x hx => (h.liftBulk κ n).apply_mem_toSubmodule l hx) hn

/-- Source unary-bootstrap spectral gap, with analytic equality and actual
finite-group characters both discharged. All actual Γ-simple submodules occur
in its quantifiers; no finiteness assumption is imposed on Γ. -/
theorem irreducible_dimension_gap (h : SourceHypotheses U L ν) :
    HasIrreducibleDimensionGap h.gamma := by
  exact irreducible_gap_of_actual_bulk h.gamma h.gamma_unitary
    (liftRepresentation L) (liftRepresentation_isUnitary L) h.actions_commute
    (physicalLiftEquiv L) 64 3
    (physical_commutant_finrank_eventually_le_cubic U h.permutations)
    (fun κ hκ _ => h.eventually_bulk_commutant_eq κ hκ)

/-- The threshold-small canonical isotypic sums stabilize separately for
every smaller positive κ, exactly as in the source proof. -/
theorem exceptional_stabilizes (h : SourceHypotheses U L ν)
    (κ₀ κ : ℝ) (hκ : 0 < κ) (hκκ₀ : κ ≤ κ₀) (hκ₀ : κ₀ < Real.log 2) :
    ∀ᶠ n : ℕ in atTop, exceptionalAt h.gamma κ₀ n = exceptionalAt h.gamma κ n :=
  eventually_exceptional_eq h.gamma h.irreducible_dimension_gap κ₀ κ hκ hκκ₀ hκ₀

/-- The original source's intrinsic e^{o(n)} conclusion for the actual
canonical exceptional space, with no spectral-gap or commutant oracle. -/
theorem exceptional_subexponential (h : SourceHypotheses U L ν)
    (κ₀ : ℝ) (hκ₀pos : 0 < κ₀) (hκ₀ : κ₀ < Real.log 2) :
    Subexponential (fun n => Module.finrank ℂ (exceptionalAt h.gamma κ₀ n).toSubmodule) :=
  canonical_exceptional_subexponential_of_actual_bulk h.gamma h.gamma_unitary
    (liftRepresentation L) (liftRepresentation_isUnitary L) h.actions_commute
    (physicalLiftEquiv L) 64 3
    (physical_commutant_finrank_eventually_le_cubic U h.permutations)
    (fun κ hκ _ => h.eventually_bulk_commutant_eq κ hκ) κ₀ hκ₀pos hκ₀

/-- Low-rank commuting families are eventually captured by the very same
canonical exceptional space whose subexponential size was just proved. -/
theorem subexponential_range_capture (h : SourceHypotheses U L ν)
    (T : ∀ n, commutant (h.gamma n))
    (hT : Subexponential (fun n => Module.finrank ℂ (T n).1.range))
    (κ₀ : ℝ) (hκ₀ : 0 < κ₀) :
    ∀ᶠ n : ℕ in atTop, (T n).1.range ≤ (exceptionalAt h.gamma κ₀ n).toSubmodule :=
  subexponential_commutant_range_le_eventually h.gamma h.gamma_unitary T hT κ₀ hκ₀


/-- The exceptional subspace for the actual finite lift, on the same vectors. -/
abbrev liftExceptional (h : SourceHypotheses U L ν) (κ : ℝ) (n : ℕ) :=
  exceptionalForCommutingAction (h.gamma n) (h.gamma_unitary n)
    (liftRepresentation L n) (h.actions_commute n) (threshold κ n)

/-- Literal commuting actions on B, defined before any eventual equality. -/
theorem bulk_actions_commute (h : SourceHypotheses U L ν) (κ : ℝ) (n : ℕ) :
    ActionsCommute (h.gammaBulk κ n).toRepresentation (h.liftBulk κ n).toRepresentation := by
  intro g l
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  exact congrArg (fun f : Module.End ℂ (EuclideanSpace ℂ (GateSemantics.Bits n)) => f x.val)
    (h.actions_commute n g l)

/-- The actual Γ-module carried by a finite-lift multiplicity space. -/
abbrev bulkMultiplicity {V : Type*} [AddCommGroup V] [Module ℂ V]
    (h : SourceHypotheses U L ν) (κ : ℝ) (τ : Representation ℂ L V) (n : ℕ) :=
  multiplicityRepresentation (h.gammaBulk κ n).toRepresentation (h.liftBulk κ n).toRepresentation
    (h.bulk_actions_commute κ n) τ

/-- Exact discarded multiplicity, with no chosen decomposition of types. -/
abbrev discardedMultiplicity {V : Type*} [AddCommGroup V] [Module ℂ V]
    (h : SourceHypotheses U L ν) (κ : ℝ) (τ : Representation ℂ L V) (n : ℕ) : ℕ :=
  Module.finrank ℂ (IntertwiningMap τ (h.liftExceptional κ n).toRepresentation)

/-- The physical multiplicity is exactly the sum of the actual discarded
and bulk Hom dimensions. -/
theorem multiplicity_split {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (h : SourceHypotheses U L ν) (κ : ℝ) (τ : Representation ℂ L V) (n : ℕ) :
    Module.finrank ℂ (multiplicitySpace τ n) = h.discardedMultiplicity κ τ n +
      Module.finrank ℂ (IntertwiningMap τ (h.liftBulk κ n).toRepresentation) := by
  rw [(intertwiningCongrRight τ (physicalLiftEquiv L n)).finrank_eq]
  exact MultiplicityDeficitBounds.multiplicity_finrank_eq_add τ (liftRepresentation L n)
    (h.liftExceptional κ n) (h.liftBulk κ n) (h.liftExceptional κ n).toSubmodule.isCompl_orthogonal

/-- The multiplicity removed from a simple type is bounded by the actual
canonical exceptional-space dimension. -/
theorem discardedMultiplicity_le {V : Type*} [AddCommGroup V] [Module ℂ V]
    (h : SourceHypotheses U L ν) (κ : ℝ) (τ : Representation ℂ L V) [IsIrreducible τ]
    (n : ℕ) : h.discardedMultiplicity κ τ n ≤
      Module.finrank ℂ (exceptionalAt h.gamma κ n).toSubmodule :=
  MultiplicityDeficitBounds.multiplicity_le_finrank τ (h.liftExceptional κ n).toRepresentation

/-- The source's wτ(n) is a genuine nonnegative Hom dimension and is
subexponential for every simple type. -/
theorem discardedMultiplicity_subexponential {V : Type*} [AddCommGroup V] [Module ℂ V]
    (h : SourceHypotheses U L ν) (κ : ℝ) (hκpos : 0 < κ) (hκ : κ < Real.log 2)
    (τ : Representation ℂ L V) [IsIrreducible τ] :
    Subexponential (h.discardedMultiplicity κ τ) := by
  intro ε hε
  filter_upwards [h.exceptional_subexponential κ hκpos hκ ε hε] with n hn
  exact (show (h.discardedMultiplicity κ τ n : ℝ) ≤
    Module.finrank ℂ (exceptionalAt h.gamma κ n).toSubmodule by
      exact_mod_cast h.discardedMultiplicity_le κ τ n).trans hn

/-- Actual bulk multiplicity = physical leading term + strict exponential
error - actual discarded multiplicity. The displayed inequality is the exact
real-valued version of that equality, with ρ < 2 proved for the finite lift. -/
theorem bulk_multiplicity_character_error {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (h : SourceHypotheses U L ν) (κ : ℝ) (τ : Representation ℂ L V) :
    ∃ b : ℝ, 0 < b ∧ b < 2 ∧ ∀ n, AllowedAt τ n →
      |(Module.finrank ℂ (IntertwiningMap τ (h.liftBulk κ n).toRepresentation) : ℝ) -
        (((Module.finrank ℂ V : ℝ) / Nat.card (projectiveImage L)) * 2 ^ n -
          h.discardedMultiplicity κ τ n)| ≤ remainderConstant τ * b ^ n := by
  obtain ⟨b, hb0, hb2, _, he⟩ := BulkMultiplicityOccurrence.physical_multiplicity_real_error τ
  refine ⟨b, hb0, hb2, ?_⟩
  intro n hn
  have he' := he n hn
  rw [h.multiplicity_split κ τ n, Nat.cast_add] at he'
  convert he' using 1 <;> congr 1 <;> ring

/-- The strict exponential trace rate is common to every type and width.
The coefficient is the actual type dimension, so no finite representative
list or maximum of type-dependent remainder rates is needed. -/
theorem uniform_bulk_multiplicity_character_error
    {ι : Type*} {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    [∀ i, FiniteDimensional ℂ (V i)]
    (h : SourceHypotheses U L ν) (κ : ℝ) (τ : ∀ i, Representation ℂ L (V i)) :
    ∃ b : ℝ, 0 < b ∧ b < 2 ∧ ∀ n i, AllowedAt (τ i) n →
      |(Module.finrank ℂ (IntertwiningMap (τ i) (h.liftBulk κ n).toRepresentation) : ℝ) -
        (((Module.finrank ℂ (V i) : ℝ) / Nat.card (projectiveImage L)) * 2 ^ n -
          h.discardedMultiplicity κ (τ i) n)| ≤ (Module.finrank ℂ (V i) : ℝ) * b ^ n := by
  obtain ⟨b, hb0, hb2, hb⟩ := finite_lift_trace_gap L
  refine ⟨b, hb0, hb2, ?_⟩
  intro n i hn
  have he := BulkMultiplicityOccurrence.physical_multiplicity_error_of_trace_gap
    (τ i) hb0.le hb n hn
  rw [h.multiplicity_split κ (τ i) n, Nat.cast_add] at he
  convert he using 1 <;> congr 1 <;> ring

/-- The subexponential discarded bound is uniform over arbitrary families
of simple types, with an eventual index depending only on ε and the fixed W. -/
theorem uniform_discardedMultiplicity_subexponential
    {ι : Type*} {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (h : SourceHypotheses U L ν) (κ : ℝ) (hκpos : 0 < κ) (hκ : κ < Real.log 2)
    (τ : ∀ i, Representation ℂ L (V i)) [∀ i, IsIrreducible (τ i)] :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ i,
      (h.discardedMultiplicity κ (τ i) n : ℝ) ≤ Real.exp (ε * n) := by
  intro ε hε
  filter_upwards [h.exceptional_subexponential κ hκpos hκ ε hε] with n hn
  intro i
  exact (show (h.discardedMultiplicity κ (τ i) n : ℝ) ≤
    Module.finrank ℂ (exceptionalAt h.gamma κ n).toSubmodule by
      exact_mod_cast h.discardedMultiplicity_le κ (τ i) n).trans hn

/-- Uniform positive multiplicity for every allowed simple type. This theorem
also applies to arbitrary width-dependent families of types. -/
theorem uniform_allowed_bulk_lower_bound
    {ι : Type*} {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    [∀ i, FiniteDimensional ℂ (V i)]
    (h : SourceHypotheses U L ν) (κ : ℝ) (hκ : κ < Real.log 2)
    (τ : ∀ i, Representation ℂ L (V i)) [∀ i, IsIrreducible (τ i)] :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ i, AllowedAt (τ i) n →
      c * 2 ^ n ≤ (Module.finrank ℂ (IntertwiningMap (τ i) (h.liftBulk κ n).toRepresentation) : ℝ) := by
  apply uniform_bulk_lower_bound_of_physical_equiv τ (liftRepresentation L) (physicalLiftEquiv L)
    (h.liftExceptional κ) (h.liftBulk κ)
    (fun n => (h.liftExceptional κ n).toSubmodule.isCompl_orthogonal) 64 κ 3 hκ
  filter_upwards [physical_commutant_finrank_eventually_le_cubic U h.permutations] with n hn
  calc
    _ ≤ Real.exp (κ * n) * (Module.finrank ℂ (commutant (h.gamma n)) : ℝ) :=
      exceptionalAt_finrank_le h.gamma h.gamma_unitary κ n
    _ ≤ Real.exp (κ * n) * (64 * (n : ℝ) ^ 3) :=
      mul_le_mul_of_nonneg_left hn (Real.exp_pos _).le
    _ = _ := by ring

/-- Every allowed type actually occurs and its actual Γ-multiplicity module
is irreducible eventually. Occurrence is derived, never postulated. -/
theorem allowed_bulk_multiplicity_irreducible
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (h : SourceHypotheses U L ν) (κ : ℝ) (hκpos : 0 < κ) (hκ : κ < Real.log 2)
    (τ : Representation ℂ L V) [IsIrreducible τ] :
    ∀ᶠ n : ℕ in atTop, AllowedAt τ n → IsIrreducible (h.bulkMultiplicity κ τ n) := by
  obtain ⟨c, hc, hb⟩ := h.uniform_allowed_bulk_lower_bound κ hκ (fun _ : Unit => τ)
  filter_upwards [hb, h.eventually_bulk_commutant_eq κ hκpos] with n hn heq
  intro ha
  have hdim : 0 < Module.finrank ℂ (IntertwiningMap τ (h.liftBulk κ n).toRepresentation) := by
    have hp : (0 : ℝ) < c * 2 ^ n := by positivity
    exact_mod_cast hp.trans_le (hn () ha)
  have := Module.nontrivial_of_finrank_pos hdim
  exact unitary_multiplicity_irreducible (h.gammaBulk κ n).toRepresentation
    (h.liftBulk κ n).toRepresentation
    (h.gammaBulk_unitary κ n) (h.liftBulk_unitary κ n) heq τ


/-- One eventual index suffices for irreducibility of every allowed member
of an arbitrary family of simple types. -/
theorem uniform_allowed_bulk_multiplicity_irreducible
    {ι : Type*} {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    [∀ i, FiniteDimensional ℂ (V i)]
    (h : SourceHypotheses U L ν) (κ : ℝ) (hκpos : 0 < κ) (hκ : κ < Real.log 2)
    (τ : ∀ i, Representation ℂ L (V i)) [∀ i, IsIrreducible (τ i)] :
    ∀ᶠ n : ℕ in atTop, ∀ i, AllowedAt (τ i) n → IsIrreducible (h.bulkMultiplicity κ (τ i) n) := by
  obtain ⟨c, hc, hb⟩ := h.uniform_allowed_bulk_lower_bound κ hκ τ
  filter_upwards [hb, h.eventually_bulk_commutant_eq κ hκpos] with n hn heq
  intro i ha
  have hdim : 0 < Module.finrank ℂ (IntertwiningMap (τ i) (h.liftBulk κ n).toRepresentation) := by
    have hp : (0 : ℝ) < c * 2 ^ n := by positivity
    exact_mod_cast hp.trans_le (hn i ha)
  have := Module.nontrivial_of_finrank_pos hdim
  exact unitary_multiplicity_irreducible (h.gammaBulk κ n).toRepresentation
    (h.liftBulk κ n).toRepresentation
    (h.gammaBulk_unitary κ n) (h.liftBulk_unitary κ n) heq (τ i)

/-- The actual multiplicity modules of distinct allowed types are pairwise
inequivalent, simultaneously for every type in an arbitrary family. -/
theorem uniform_allowed_bulk_multiplicity_inequivalent
    {ι : Type*} {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    [∀ i, FiniteDimensional ℂ (V i)]
    (h : SourceHypotheses U L ν) (κ : ℝ) (hκpos : 0 < κ) (hκ : κ < Real.log 2)
    (τ : ∀ i, Representation ℂ L (V i)) [∀ i, IsIrreducible (τ i)] :
    ∀ᶠ n : ℕ in atTop, ∀ i j, AllowedAt (τ i) n →
      (¬ Nonempty (Representation.Equiv (τ i) (τ j))) →
      ¬ Nonempty (Representation.Equiv (h.bulkMultiplicity κ (τ i) n)
        (h.bulkMultiplicity κ (τ j) n)) := by
  obtain ⟨c, hc, hb⟩ := h.uniform_allowed_bulk_lower_bound κ hκ τ
  filter_upwards [hb, h.eventually_bulk_commutant_eq κ hκpos] with n hn heq
  intro i j ha hne
  have hdim : 0 < Module.finrank ℂ (IntertwiningMap (τ i) (h.liftBulk κ n).toRepresentation) := by
    have hp : (0 : ℝ) < c * 2 ^ n := by positivity
    exact_mod_cast hp.trans_le (hn i ha)
  have := Module.nontrivial_of_finrank_pos hdim
  exact unitary_multiplicity_inequivalent (h.gammaBulk κ n).toRepresentation
    (h.liftBulk κ n).toRepresentation
    (h.gammaBulk_unitary κ n) (h.liftBulk_unitary κ n)
    heq (τ i) (τ j) hne

/-- The source spaces are an actual invariant orthogonal decomposition. -/
theorem canonical_decomposition (h : SourceHypotheses U L ν) (κ : ℝ) (n : ℕ) :
    IsCompl (exceptionalAt h.gamma κ n) (h.gammaBulk κ n) :=
  exceptional_bulk_decomposition (h.gamma n) (h.gamma_unitary n) (threshold κ n)

local instance ringEquivInvPair (s : ℂ ≃+* ℂ) :
    RingHomInvPair s.toRingHom s.symm.toRingHom := RingHomInvPair.of_ringEquiv s

local instance (priority := 1100) ringEquivInvPairSymm (s : ℂ ≃+* ℂ) :
    RingHomInvPair s.symm.toRingHom s.toRingHom := RingHomInvPair.of_ringEquiv_symm s

/-- Every semilinear projective normalizer preserves this same canonical W.
The identity and complex-conjugation scalar maps give the source's unitary and
antiunitary cases. Invariance holds for every n, not only eventually. -/
theorem projective_normalizer_preserves (h : SourceHypotheses U L ν) (κ : ℝ) (n : ℕ)
    (s : ℂ ≃+* ℂ)
    (T : EuclideanSpace ℂ (GateSemantics.Bits n) ≃ₛₗ[s.toRingHom]
      EuclideanSpace ℂ (GateSemantics.Bits n))
    (hT : TransportsProjectiveAction (h.gamma n) s T)
    (hTi : TransportsProjectiveAction (h.gamma n) s.symm T.symm) :
    (exceptionalAt h.gamma κ n).toSubmodule.map T.toLinearMap =
      (exceptionalAt h.gamma κ n).toSubmodule :=
  projectiveNormalizer_preserves_exceptional (h.gamma n) (h.gamma_unitary n)
    (threshold κ n) s T hT hTi

end SourceHypotheses


end Families

section Native

open NativeUnaryBulkExclusion NativeBulkCoordinateTransport ReplicaTensorEquations
open TensorCoordinateRelabeling RankOneSchmidtNeighborhood

/-- The original native unary equations, with only the checked single-bit
coordinate rename into 2 by 2 matrix entries. -/
abbrev nativePolynomials (G : GateLibrary) (j : EquationIndex G 1) :=
  MvPolynomial.rename sourceUnarySiteEquiv (tensorEquationPolynomial G 1 j)

/-- Instantiate the source hypotheses for the actual native width group.
No common-kernel premise is retained: the actual annihilation theorem supplies
it. The remaining hypotheses are exactly lift covariance and zero geometry
of the original native polynomials in the displayed explicit coordinates. -/
def nativeSourceHypotheses (G : GateLibrary) (L : Subgroup U2)
    (hcov : ∀ n (u : widthGroup G n) (a : L),
      (u.val : QubitMatrix n) * tensorPower (matrix a.val) n =
        tensorPower (matrix a.val) n * (u.val : QubitMatrix n))
    (hzero : ∀ (a : L) j, MvPolynomial.eval (normalizedUnaryRay a.val).ofLp (nativePolynomials G j) = 0)
    (hjac : ∀ a : L, ProjectiveJacobianInjective (nativePolynomials G) (normalizedUnaryRay a.val))
    (Y : Set (ComplexSphere (Fin 2 × Fin 2)))
    (hcover : ∀ a : ComplexSphere (Fin 2 × Fin 2),
      (∀ j, MvPolynomial.eval a.val.ofLp (nativePolynomials G j) = 0) →
        a ∈ Y ∨ ∃ l : L, a ∈ phaseRay (normalizedUnaryRay l.val))
    (hYrank : Y ⊆ rankOneLegLocus (fun leg : UnaryLeg => unaryLegEquiv leg)) :
    SourceHypotheses (widthRepresentation G) L (EquationIndex G 1) where
  unitary_left n u := (widthGroup_isUnitary u.property).1
  unitary_right n u := (widthGroup_isUnitary u.property).2
  permutations n s := ⟨⟨physicalPermutationHom n s, physicalPermutation_mem_widthGroup G s⟩, rfl⟩
  covariance := hcov
  degree j := G.arity j.1
  polynomial := nativePolynomials G
  homogeneous j := (NativePolynomialCommutantBridge.tensorEquationPolynomial_isHomogeneous G 1 j).rename_isHomogeneous
  commonKernel := native_unary_commonKernel G
  lift_zero := hzero
  lift_regular := hjac
  singular := Y
  zero_cover := hcover
  singular_rank_one := hYrank

/-- Actual native unary bootstrap, with no spectral-gap, commutant-equality,
common-kernel, or multiplicity hypothesis. -/
theorem native_exceptional_subexponential (G : GateLibrary) (L : Subgroup U2) [Fintype L]
    (hcov : ∀ n (u : widthGroup G n) (a : L),
      (u.val : QubitMatrix n) * tensorPower (matrix a.val) n =
        tensorPower (matrix a.val) n * (u.val : QubitMatrix n))
    (hzero : ∀ (a : L) j, MvPolynomial.eval (normalizedUnaryRay a.val).ofLp (nativePolynomials G j) = 0)
    (hjac : ∀ a : L, ProjectiveJacobianInjective (nativePolynomials G) (normalizedUnaryRay a.val))
    (Y : Set (ComplexSphere (Fin 2 × Fin 2)))
    (hcover : ∀ a : ComplexSphere (Fin 2 × Fin 2),
      (∀ j, MvPolynomial.eval a.val.ofLp (nativePolynomials G j) = 0) →
        a ∈ Y ∨ ∃ l : L, a ∈ phaseRay (normalizedUnaryRay l.val))
    (hYrank : Y ⊆ rankOneLegLocus (fun leg : UnaryLeg => unaryLegEquiv leg))
    (κ₀ : ℝ) (hκ₀pos : 0 < κ₀) (hκ₀ : κ₀ < Real.log 2) :
    Subexponential (fun n => Module.finrank ℂ
      (exceptionalAt (fun n => euclideanRepresentation (widthRepresentation G n)) κ₀ n).toSubmodule) :=
  (nativeSourceHypotheses G L hcov hzero hjac Y hcover hYrank).exceptional_subexponential κ₀ hκ₀pos hκ₀

end Native

end
end AdditiveDichotomyRebuild.ActualUnaryBootstrap
