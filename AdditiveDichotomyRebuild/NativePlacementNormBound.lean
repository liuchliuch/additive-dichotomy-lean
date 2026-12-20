import AdditiveDichotomyRebuild.AncillaCoordinateMaps
import AdditiveDichotomyRebuild.GenericPlacementFrame
import AdditiveDichotomyRebuild.NumberConservingTower

/-!
# Uniform operator norm bounds for placed matrices

For a complex local matrix `U`, the sum `nativeBound U` of the absolute
values of its entries bounds the Euclidean operator norm of every
ordered placement and every excitation-sector restriction. The norm is
that of `Matrix.toEuclideanCLM`. The bound also applies when a field
embedding destroys unitarity.

Zero extension is an isometry and coordinate restriction is a contraction,
so principal compression cannot increase the norm. Expanding the local
matrix in matrix units expresses its action on a register with spectators
as a sum of compositions of ancillary projections and embeddings. The
number of terms depends only on the local dimension. Reindexing the bits
then gives the bound for arbitrary ordered placements.
-/

namespace AdditiveDichotomyRebuild.NativePlacementNormBound

open GateSemantics
open CleanEndpointBlocks (Hilbert ancillaEmbedding ancillaProjection
  ancillaProjection_norm_le)
open MonomialCircuitEstimator (OffWire placementBitsEquiv blockMatrix
  place_placement_blocks)
open TensorMonomialReflection (reindex)
open NumberConservingTower (WeightSector sectorRestriction)
open scoped BigOperators

noncomputable section

set_option backward.isDefEq.respectTransparency false

attribute [local instance] Classical.propDecidable

/-! ## Explicit injective coordinate maps -/

section CoordinateMaps

variable {I J : Type*} [Fintype I] [Fintype J]
  [DecidableEq I] [DecidableEq J]

/-- The literal principal-index matrix, including an empty selected index set. -/
def principalRestriction (e : I ↪ J) (A : Matrix J J ℂ) : Matrix I I ℂ :=
  fun y x => A (e y) (e x)

/-- Copy selected coordinates. -/
def coordinateRestrictionLinear (e : I ↪ J) : Hilbert J →ₗ[ℂ] Hilbert I where
  toFun v := WithLp.toLp 2 (fun i => v.ofLp (e i))
  map_add' _ _ := by apply WithLp.ofLp_injective 2; rfl
  map_smul' _ _ := by apply WithLp.ofLp_injective 2; rfl

/-- Put coordinates at their specified distinct indices and put zero elsewhere. -/
def coordinateExtensionLinear (e : I ↪ J) : Hilbert I →ₗ[ℂ] Hilbert J where
  toFun v := WithLp.toLp 2 (fun j => ∑ i, if e i = j then v.ofLp i else 0)
  map_add' v w := by
    apply WithLp.ofLp_injective 2
    funext j
    change (∑ i, if e i = j then v.ofLp i + w.ofLp i else 0) =
      (∑ i, if e i = j then v.ofLp i else 0) +
        ∑ i, if e i = j then w.ofLp i else 0
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    split_ifs <;> simp
  map_smul' c v := by
    apply WithLp.ofLp_injective 2
    funext j
    change (∑ i, if e i = j then c * v.ofLp i else 0) =
      c * ∑ i, if e i = j then v.ofLp i else 0
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    split_ifs <;> simp

@[simp] theorem coordinateExtensionLinear_on (e : I ↪ J) (v : Hilbert I) (i : I) :
    (coordinateExtensionLinear e v).ofLp (e i) = v.ofLp i := by
  have heq : ∀ a : I, e a = e i ↔ a = i := fun a => e.injective.eq_iff
  simp [coordinateExtensionLinear, heq]

@[simp] theorem coordinateExtensionLinear_off (e : I ↪ J) (v : Hilbert I)
    (j : J) (hj : j ∉ Finset.univ.image e) :
    (coordinateExtensionLinear e v).ofLp j = 0 := by
  have hne : ∀ i : I, e i ≠ j := by
    intro i hi
    exact hj (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩)
  simp [coordinateExtensionLinear, hne]

/-- A small finite-sum transport lemma, with its injection proved explicitly. -/
theorem sum_image_embedding {R : Type*} [AddCommMonoid R]
    (e : I ↪ J) (f : J → R) :
    (∑ j ∈ Finset.univ.image e, f j) = ∑ i : I, f (e i) := by
  symm
  refine Finset.sum_bij (fun i _ => e i) ?_ ?_ ?_ ?_
  · intro i hi
    exact Finset.mem_image.mpr ⟨i, hi, rfl⟩
  · intro i hi i' hi' h
    exact e.injective h
  · intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    exact ⟨i, hi, rfl⟩
  · intro i hi
    rfl

theorem coordinateExtensionLinear_norm (e : I ↪ J) (v : Hilbert I) :
    ‖coordinateExtensionLinear e v‖ = ‖v‖ := by
  have hsq : ‖coordinateExtensionLinear e v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    calc
      (∑ j : J, ‖(coordinateExtensionLinear e v).ofLp j‖ ^ 2) =
          ∑ j ∈ Finset.univ.image e,
            ‖(coordinateExtensionLinear e v).ofLp j‖ ^ 2 := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro j hj hout
        simp [coordinateExtensionLinear_off e v j hout]
      _ = ∑ i : I, ‖(coordinateExtensionLinear e v).ofLp (e i)‖ ^ 2 :=
        sum_image_embedding e _
      _ = ∑ i : I, ‖v.ofLp i‖ ^ 2 := by simp
  nlinarith [norm_nonneg (coordinateExtensionLinear e v), norm_nonneg v]

theorem coordinateRestrictionLinear_norm_le (e : I ↪ J) (v : Hilbert J) :
    ‖coordinateRestrictionLinear e v‖ ≤ ‖v‖ := by
  have hsq : ‖coordinateRestrictionLinear e v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    change (∑ i : I, ‖v.ofLp (e i)‖ ^ 2) ≤ ∑ j : J, ‖v.ofLp j‖ ^ 2
    rw [← sum_image_embedding e (fun j => ‖v.ofLp j‖ ^ 2)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun j _ _ => sq_nonneg ‖v.ofLp j‖)
  nlinarith [norm_nonneg (coordinateRestrictionLinear e v), norm_nonneg v]

def coordinateExtension (e : I ↪ J) : Hilbert I →ₗᵢ[ℂ] Hilbert J where
  toLinearMap := coordinateExtensionLinear e
  norm_map' := coordinateExtensionLinear_norm e

def coordinateRestriction (e : I ↪ J) : Hilbert J →L[ℂ] Hilbert I :=
  (coordinateRestrictionLinear e).mkContinuous 1
    (fun v => by simpa only [one_mul] using coordinateRestrictionLinear_norm_le e v)

@[simp] theorem coordinateExtension_apply (e : I ↪ J) (v : Hilbert I) (j : J) :
    (coordinateExtension e v).ofLp j = ∑ i, if e i = j then v.ofLp i else 0 := rfl

@[simp] theorem coordinateRestriction_apply (e : I ↪ J) (v : Hilbert J) (i : I) :
    (coordinateRestriction e v).ofLp i = v.ofLp (e i) := rfl

/-- Exact identification of the literal principal submatrix, with no
invariance or unitarity premise. -/
theorem principalRestriction_eq_compression (A : Matrix J J ℂ) (e : I ↪ J) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) (n := I) (principalRestriction e A) =
      (coordinateRestriction e).comp
        ((Matrix.toEuclideanCLM (𝕜 := ℂ) (n := J) A).comp (coordinateExtension e).toContinuousLinearMap) := by
  apply ContinuousLinearMap.ext
  intro v
  apply WithLp.ofLp_injective 2
  funext i
  change (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := I) (principalRestriction e A) v).ofLp i =
    (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := J) A (coordinateExtension e v)).ofLp (e i)
  rw [Matrix.ofLp_toEuclideanCLM, Matrix.ofLp_toEuclideanCLM]
  simp only [Matrix.mulVec, dotProduct, principalRestriction,
    coordinateExtension_apply]
  simp_rw [Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  simp

/-- Every injectively indexed principal restriction is an operator-norm
contraction, including restriction to the zero-dimensional space. -/
theorem norm_principalRestriction_le (A : Matrix J J ℂ) (e : I ↪ J) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := I) (principalRestriction e A)‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := J) A‖ := by
  rw [principalRestriction_eq_compression]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  calc
    ‖coordinateRestriction e (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := J) A (coordinateExtension e v))‖ ≤
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := J) A (coordinateExtension e v)‖ :=
      coordinateRestrictionLinear_norm_le e _
    _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := J) A‖ * ‖coordinateExtension e v‖ :=
      (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := J) A).le_opNorm _
    _ = ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := J) A‖ * ‖v‖ := by rw [(coordinateExtension e).norm_map]

end CoordinateMaps

/-! ## Local matrix units tensored with an arbitrary spectator identity -/

/-- The bound counts local entries only, never ambient computational strings. -/
def nativeBound {I : Type*} [Fintype I] (U : Matrix I I ℂ) : ℝ :=
  ∑ y, ∑ x, ‖U y x‖

theorem nativeBound_nonneg {I : Type*} [Fintype I] (U : Matrix I I ℂ) :
    0 ≤ nativeBound U := by
  exact Finset.sum_nonneg (fun y _ => Finset.sum_nonneg (fun x _ => norm_nonneg _))

section Padding

variable {I S : Type*} [Fintype I] [Fintype S]
  [DecidableEq I] [DecidableEq S]

/-- Actual spectator identity tensored with U, with spectators listed first. -/
def spectatorPadding (U : Matrix I I ℂ) : Matrix (S × I) (S × I) ℂ :=
  fun y x => if y.1 = x.1 then U y.2 x.2 else 0

/-- Coordinate sums in `WithLp` are pointwise. Stated explicitly to keep
function-space algebra separate from the Euclidean norm. -/
theorem ofLp_finset_sum {K X : Type*} [Fintype X] (s : Finset K)
    (f : K → Hilbert X) (x : X) :
    (∑ k ∈ s, f k).ofLp x = ∑ k ∈ s, (f k).ofLp x := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert k s hk ih =>
      rw [Finset.sum_insert hk, Finset.sum_insert hk]
      change (f k).ofLp x + (∑ a ∈ s, f a).ofLp x =
        (f k).ofLp x + ∑ a ∈ s, (f a).ofLp x
      rw [ih]

@[simp] theorem ofLp_scalar {X : Type*} [Fintype X]
    (c : ℂ) (v : Hilbert X) (x : X) : (c • v).ofLp x = c * v.ofLp x := rfl

theorem spectatorPadding_apply (U : Matrix I I ℂ)
    (v : Hilbert (S × I)) (s : S) (a : I) :
    (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := S × I) (spectatorPadding U) v).ofLp (s, a) =
      ∑ b : I, U a b * v.ofLp (s, b) := by
  rw [Matrix.ofLp_toEuclideanCLM]
  simp [Matrix.mulVec, dotProduct, spectatorPadding, Fintype.sum_prod_type, ite_mul]

/-- The matrix-unit expansion has only |I|² terms, regardless of |S|. -/
theorem spectatorPadding_action (U : Matrix I I ℂ) (v : Hilbert (S × I)) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) (n := S × I) (spectatorPadding U) v =
      ∑ a : I, ∑ b : I, U a b • ancillaEmbedding a (ancillaProjection b v) := by
  apply WithLp.ofLp_injective 2
  funext z
  rcases z with ⟨s, a⟩
  rw [spectatorPadding_apply, ofLp_finset_sum]
  simp_rw [ofLp_finset_sum, ofLp_scalar, CleanEndpointBlocks.ancillaEmbedding_apply,
    CleanEndpointBlocks.ancillaProjection_apply, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  simp

/-- This is a Euclidean norm estimate: each matrix unit is an isometry after
one contractive ancillary slice, rather than a bound on individual entries. -/
theorem spectatorPadding_norm_apply_le (U : Matrix I I ℂ) (v : Hilbert (S × I)) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := S × I) (spectatorPadding U) v‖ ≤ nativeBound U * ‖v‖ := by
  rw [spectatorPadding_action]
  calc
    ‖∑ a : I, ∑ b : I, U a b • ancillaEmbedding a (ancillaProjection b v)‖ ≤
        ∑ a : I, ‖∑ b : I, U a b • ancillaEmbedding a (ancillaProjection b v)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ a : I, ∑ b : I, ‖U a b • ancillaEmbedding a (ancillaProjection b v)‖ := by
      apply Finset.sum_le_sum
      intro a ha
      exact norm_sum_le _ _
    _ ≤ ∑ a : I, ∑ b : I, ‖U a b‖ * ‖v‖ := by
      apply Finset.sum_le_sum
      intro a ha
      apply Finset.sum_le_sum
      intro b hb
      rw [norm_smul, (ancillaEmbedding a).norm_map]
      exact mul_le_mul_of_nonneg_left (ancillaProjection_norm_le b v) (norm_nonneg _)
    _ = nativeBound U * ‖v‖ := by simp only [nativeBound, Finset.sum_mul]

theorem norm_spectatorPadding_le (U : Matrix I I ℂ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := S × I) (spectatorPadding (S := S) U)‖ ≤ nativeBound U := by
  apply ContinuousLinearMap.opNorm_le_bound _ (nativeBound_nonneg U)
  exact spectatorPadding_norm_apply_le U

end Padding

/-! ## The actual ordered placement and actual excitation sectors -/

/-- All untouched bits first, and local bits in the original ordered ports. -/
def placementSpectatorEquiv {r n : ℕ} (p : Placement r n) :
    Bits n ≃ ((OffWire p → Bit) × Bits r) :=
  (placementBitsEquiv p).trans (Equiv.prodComm _ _)

theorem place_eq_principal_spectatorPadding {r n : ℕ}
    (U : QubitMatrix r) (p : Placement r n) :
    place p U = principalRestriction (placementSpectatorEquiv p).toEmbedding
      (spectatorPadding U) := by
  rw [place_placement_blocks]
  ext y x
  simp [principalRestriction, placementSpectatorEquiv, reindex, blockMatrix,
    spectatorPadding, Matrix.one_apply, mul_ite]

/-- Arbitrary ordered placement, with a constant depending only on local U.
This includes arity zero and does not assume U is unitary. -/
theorem norm_place_le {r n : ℕ} (U : QubitMatrix r) (p : Placement r n) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Bits n) (place p U)‖ ≤ nativeBound U := by
  rw [place_eq_principal_spectatorPadding]
  exact (norm_principalRestriction_le _ _).trans (norm_spectatorPadding_le U)

/-- Main reusable interface: any injective principal index set inherits the
same native, width-independent bound. No preservation hypothesis is needed. -/
theorem norm_reindexed_place_le {r n : ℕ} (U : QubitMatrix r) (p : Placement r n)
    {X : Type*} [Fintype X] [DecidableEq X] (j : X ↪ Bits n) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := X) (fun y x : X => place p U (j y) (j x))‖ ≤ nativeBound U := by
  exact (norm_principalRestriction_le (place p U) j).trans (norm_place_le U p)

/-- The actual sector restriction, even when the sector is empty. -/
theorem norm_sectorRestriction_le {n : ℕ} (U : QubitMatrix n) (s : ℕ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := WeightSector n s) (sectorRestriction s U)‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Bits n) U‖ := by
  exact norm_principalRestriction_le U
    (⟨Subtype.val, Subtype.val_injective⟩ : WeightSector n s ↪ Bits n)

theorem norm_sectorRestriction_place_le {r n : ℕ}
    (U : QubitMatrix r) (p : Placement r n) (s : ℕ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := WeightSector n s) (sectorRestriction s (place p U))‖ ≤ nativeBound U :=
  (norm_sectorRestriction_le (place p U) s).trans (norm_place_le U p)

/-- Relabeling an actual excitation sector by any equivalent finite subset
slice preserves the compression bound. An equivalence is a coordinate
change, not a supplied analytic estimate. -/
theorem norm_reindexed_sectorRestriction_le {n : ℕ} (U : QubitMatrix n) (s : ℕ)
    {X : Type*} [Fintype X] [DecidableEq X] (e : X ≃ WeightSector n s) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := X) (fun y x : X => sectorRestriction s U (e y) (e x))‖ ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Bits n) U‖ := by
  exact norm_principalRestriction_le U
    (e.toEmbedding.trans (⟨Subtype.val, Subtype.val_injective⟩ : WeightSector n s ↪ Bits n))

/-- The finite-subset-slice form used after a field embedding: U is wholly
arbitrary, so no false preservation of the Hermitian structure is invoked. -/
theorem norm_reindexed_sectorRestriction_place_le {r n : ℕ}
    (U : QubitMatrix r) (p : Placement r n) (s : ℕ)
    {X : Type*} [Fintype X] [DecidableEq X] (e : X ≃ WeightSector n s) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := X)
      (fun y x : X => sectorRestriction s (place p U) (e y) (e x))‖ ≤ nativeBound U :=
  (norm_reindexed_sectorRestriction_le (place p U) s e).trans (norm_place_le U p)

end

end AdditiveDichotomyRebuild.NativePlacementNormBound
