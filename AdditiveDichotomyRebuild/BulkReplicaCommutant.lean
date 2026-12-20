import AdditiveDichotomyRebuild.BulkTensorGeometry
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Whole-leg support and equivariance from literal replica commutation

A replica operator is a genuine matrix on the output and input replicas.
Splitting off its first output replica gives a rectangular coefficient
matrix. Its intertwining equation and reduced-density commutation are
proved from the actual replica commutator. Bulk support is proved from
extension by the actual tensor-product projection.
-/

namespace AdditiveDichotomyRebuild.BulkReplicaCommutant

open scoped BigOperators Matrix Kronecker
open BulkMatrixDensity BulkFlatteningOverlap BulkDensitySpectrum

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

variable {r s k G : Type*} [Fintype r] [Fintype s] [Fintype k]
  [DecidableEq r] [DecidableEq s] [DecidableEq k]

/-- Literal first output whole-replica flattening. -/
def firstFlatten (X : Matrix (r × s) k ℂ) : Matrix r (s × k) ℂ :=
  fun i z => X (i, z.1) z.2

theorem firstFlatten_normalization (X : Matrix (r × s) k ℂ) :
    (∑ z, ∑ i, ‖firstFlatten X i z‖ ^ 2) = ∑ j, ∑ y, ‖X y j‖ ^ 2 := by
  simp only [firstFlatten, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]

theorem firstFlatten_left_first (U : Matrix r r ℂ) (X : Matrix (r × s) k ℂ) :
    firstFlatten ((U ⊗ₖ (1 : Matrix s s ℂ)) * X) = U * firstFlatten X := by
  ext i z
  simp [firstFlatten, Matrix.mul_apply, Matrix.kronecker_apply,
    Fintype.sum_prod_type, Matrix.one_apply]

theorem firstFlatten_left_second (V : Matrix s s ℂ) (X : Matrix (r × s) k ℂ) :
    firstFlatten (((1 : Matrix r r ℂ) ⊗ₖ V) * X) =
      firstFlatten X * (V.transpose ⊗ₖ (1 : Matrix k k ℂ)) := by
  ext i z
  simp [firstFlatten, Matrix.mul_apply, Matrix.kronecker_apply,
    Fintype.sum_prod_type, Matrix.one_apply, mul_comm]

theorem firstFlatten_right (X : Matrix (r × s) k ℂ) (W : Matrix k k ℂ) :
    firstFlatten (X * W) = firstFlatten X * ((1 : Matrix s s ℂ) ⊗ₖ W) := by
  ext i z
  simp [firstFlatten, Matrix.mul_apply, Matrix.kronecker_apply,
    Fintype.sum_prod_type, Matrix.one_apply]

/-- The complementary action is constructed from the other output replicas
and the full input action; its transpose/conjugation is not an oracle. -/
theorem firstFlatten_intertwines (X : Matrix (r × s) k ℂ)
    (U : Matrix r r ℂ) (V : Matrix s s ℂ) (W : Matrix k k ℂ)
    (hV : Vᴴ * V = 1) (hcomm : (U ⊗ₖ V) * X = X * W) :
    U * firstFlatten X = firstFlatten X * (Vᴴ.transpose ⊗ₖ W) := by
  have hh : (U ⊗ₖ (1 : Matrix s s ℂ)) * X =
      (((1 : Matrix r r ℂ) ⊗ₖ Vᴴ) * X) * W := by
    calc
      (U ⊗ₖ (1 : Matrix s s ℂ)) * X =
          (((1 : Matrix r r ℂ) ⊗ₖ Vᴴ) * (U ⊗ₖ V)) * X := by
            rw [← Matrix.mul_kronecker_mul, one_mul, hV]
      _ = (((1 : Matrix r r ℂ) ⊗ₖ Vᴴ) * X) * W := by
        rw [Matrix.mul_assoc, hcomm, ← Matrix.mul_assoc]
  have hf := congrArg firstFlatten hh
  rw [firstFlatten_left_first, firstFlatten_right, firstFlatten_left_second,
    Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, mul_one, one_mul] at hf
  exact hf

/-- The complementary action is itself unitary, directly from its factors. -/
theorem complement_mul_adjoint (V : Matrix s s ℂ) (W : Matrix k k ℂ)
    (hV : V * Vᴴ = 1) (hW : W * Wᴴ = 1) :
    (Vᴴ.transpose ⊗ₖ W) * (Vᴴ.transpose ⊗ₖ W)ᴴ = 1 := by
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
  have hv : Vᴴ.transpose * Vᴴ.transposeᴴ = 1 := by
    have ht : Vᴴ.transposeᴴ = V.transpose := by
      ext i j
      simp [Matrix.conjTranspose_apply]
    rw [ht, ← Matrix.transpose_mul, hV, Matrix.transpose_one]
  rw [hv, hW, Matrix.one_kronecker_one]

/-- Actual matrix intertwining and unitarity force commutation of the
constructed row density. -/
theorem density_commutes_of_intertwines {p : Type*} [Fintype p] [DecidableEq p]
    (F : Matrix r p ℂ) (U : Matrix r r ℂ) (C : Matrix p p ℂ)
    (hU : Uᴴ * U = 1) (hC : C * Cᴴ = 1) (hinter : U * F = F * C) :
    (F * Fᴴ) * U = U * (F * Fᴴ) := by
  have hi : (U * F) * (U * F)ᴴ = F * Fᴴ := by
    rw [hinter, Matrix.conjTranspose_mul]
    calc
      (F * C) * (Cᴴ * Fᴴ) = F * (C * Cᴴ) * Fᴴ := by simp only [Matrix.mul_assoc]
      _ = F * Fᴴ := by rw [hC, Matrix.mul_one]
  have hh := congrArg (fun M => M * U) hi
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc, hU, Matrix.mul_one] at hh
  simpa only [Matrix.mul_assoc] using hh.symm

/-- This derives reduced-density commutation from the actual replica
commutator, rather than requiring equivariance as a flattening hypothesis. -/
theorem firstFlatten_density_commutes (X : Matrix (r × s) k ℂ)
    (U : Matrix r r ℂ) (V : Matrix s s ℂ) (W : Matrix k k ℂ)
    (hU : Uᴴ * U = 1) (hVl : Vᴴ * V = 1) (hVr : V * Vᴴ = 1)
    (hW : W * Wᴴ = 1) (hcomm : (U ⊗ₖ V) * X = X * W) :
    (firstFlatten X * (firstFlatten X)ᴴ) * U =
      U * (firstFlatten X * (firstFlatten X)ᴴ) :=
  density_commutes_of_intertwines _ _ _ hU (complement_mul_adjoint V W hVr hW)
    (firstFlatten_intertwines X U V W hVl hcomm)

/-- Extending by the actual tensor product projection puts every flattened
column in the first factor's projected space. -/
theorem firstFlatten_projection (X : Matrix (r × s) k ℂ)
    (P : Matrix r r ℂ) (Q : Matrix s s ℂ)
    (hP : P * P = P) (hsupp : (P ⊗ₖ Q) * X = X) :
    P * firstFlatten X = firstFlatten X := by
  rw [← firstFlatten_left_first]
  congr 1
  calc
    (P ⊗ₖ (1 : Matrix s s ℂ)) * X =
        (P ⊗ₖ (1 : Matrix s s ℂ)) * ((P ⊗ₖ Q) * X) := by rw [hsupp]
    _ = (P ⊗ₖ Q) * X := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hP, one_mul]
    _ = X := hsupp

theorem firstFlatten_supported (X : Matrix (r × s) k ℂ)
    (P : Matrix r r ℂ) (Q : Matrix s s ℂ)
    (hP : P * P = P) (hsupp : (P ⊗ₖ Q) * X = X) :
    LinearMap.range (flattening (firstFlatten X)).toLinearMap ≤
      LinearMap.range (flattening P).toLinearMap := by
  have hf := congrArg flattening (firstFlatten_projection X P Q hP hsupp)
  rw [flattening_mul] at hf
  rintro y ⟨v, rfl⟩
  refine ⟨flattening (firstFlatten X) v, ?_⟩
  exact congrArg (fun T => T v) hf

/-- A genuine source-shaped bulk bound: normalization is on replica
operator entries, support is actual projection extension, and commutation
is the replica operator commutator. Only the manuscript's invariant
subspace dimension hypothesis is representation-theoretic input. -/
theorem firstFlatten_bulk_bounds (X : Matrix (r × s) k ℂ)
    (hunit : ∑ j, ∑ y, ‖X y j‖ ^ 2 = 1)
    (U : G → Matrix r r ℂ) (V : G → Matrix s s ℂ) (W : G → Matrix k k ℂ)
    (hU : ∀ g, (U g)ᴴ * U g = 1)
    (hVl : ∀ g, (V g)ᴴ * V g = 1) (hVr : ∀ g, V g * (V g)ᴴ = 1)
    (hW : ∀ g, W g * (W g)ᴴ = 1)
    (hcomm : ∀ g, (U g ⊗ₖ V g) * X = X * W g)
    (P : Matrix r r ℂ) (Q : Matrix s s ℂ)
    (hP : P * P = P) (hsupp : (P ⊗ₖ Q) * X = X)
    (d : ℝ) (hd : 0 < d)
    (hbulk : ∀ S : Submodule ℂ (EuclideanSpace ℂ r),
      S ≤ LinearMap.range (flattening P).toLinearMap → S ≠ ⊥ →
      Invariant (fun g => (flattening (U g)).toLinearMap) S →
      d ≤ (Module.finrank ℂ S : ℝ)) :
    ‖reducedDensity (flattening (firstFlatten X))‖ ≤ 1 / d ∧
      ‖flattening (firstFlatten X)‖ ≤ 1 / Real.sqrt d := by
  let F := flattening (firstFlatten X)
  have ht := reducedDensity_trace_one F (EuclideanSpace.basisFun (s × k) ℂ)
    (by simpa only [F, flattening_column_norm_sq, firstFlatten_normalization] using hunit)
  have hρ := density_opNorm_le_inv_dimension (reducedDensity F) (reducedDensity_positive F) ht
    (fun g => (flattening (U g)).toLinearMap) (LinearMap.range (flattening P).toLinearMap)
    (by
      intro g
      have hc := congrArg flattening (firstFlatten_density_commutes X (U g) (V g) (W g)
        (hU g) (hVl g) (hVr g) (hW g) (hcomm g))
      simp only [flattening_mul, flattening_conjTranspose] at hc
      exact congrArg ContinuousLinearMap.toLinearMap hc)
    (reducedDensity_supported F _ (firstFlatten_supported X P Q hP hsupp)) d hd hbulk
  refine ⟨hρ, ?_⟩
  rw [norm_reducedDensity] at hρ
  have hh := (Real.le_sqrt (norm_nonneg F) (by positivity : 0 ≤ 1 / d)).mpr hρ
  simpa only [Real.sqrt_div zero_le_one, Real.sqrt_one] using hh

/-- In the actual two-replica application both output factors and the input
tensor square are constructed from the same physical whole-width matrix. -/
theorem twoReplica_bulk_bounds (X : Matrix (r × r) (r × r) ℂ)
    (hunit : ∑ j, ∑ y, ‖X y j‖ ^ 2 = 1)
    (U : G → Matrix r r ℂ)
    (hUl : ∀ g, (U g)ᴴ * U g = 1) (hUr : ∀ g, U g * (U g)ᴴ = 1)
    (hcomm : ∀ g, (U g ⊗ₖ U g) * X = X * (U g ⊗ₖ U g))
    (P : Matrix r r ℂ) (hP : P * P = P) (hsupp : (P ⊗ₖ P) * X = X)
    (d : ℝ) (hd : 0 < d)
    (hbulk : ∀ S : Submodule ℂ (EuclideanSpace ℂ r),
      S ≤ LinearMap.range (flattening P).toLinearMap → S ≠ ⊥ →
      Invariant (fun g => (flattening (U g)).toLinearMap) S →
      d ≤ (Module.finrank ℂ S : ℝ)) :
    ‖reducedDensity (flattening (firstFlatten X))‖ ≤ 1 / d ∧
      ‖flattening (firstFlatten X)‖ ≤ 1 / Real.sqrt d := by
  apply firstFlatten_bulk_bounds X hunit U U (fun g => U g ⊗ₖ U g) hUl hUl hUr
    (fun g => ?_) hcomm P P hP hsupp d hd hbulk
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    hUr, Matrix.one_kronecker_one]

/-! ## All four whole-qubit legs of the actual two-replica operator -/

/-- Exchange the two output replica coordinates only. -/
def swapRows (X : Matrix (r × r) (r × r) ℂ) : Matrix (r × r) (r × r) ℂ :=
  fun y x => X y.swap x

theorem swapRows_left (U : Matrix r r ℂ) (X : Matrix (r × r) (r × r) ℂ) :
    swapRows ((U ⊗ₖ U) * X) = (U ⊗ₖ U) * swapRows X := by
  ext y x
  simp only [swapRows, Matrix.mul_apply, Matrix.kronecker_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change U y.2 j * U y.1 i * X (j, i) x =
    U y.1 i * U y.2 j * X (j, i) x
  ring

theorem swapRows_right (X W : Matrix (r × r) (r × r) ℂ) :
    swapRows (X * W) = swapRows X * W := rfl

theorem swapRows_normalization (X : Matrix (r × r) (r × r) ℂ) :
    (∑ j, ∑ y, ‖swapRows X y j‖ ^ 2) = ∑ j, ∑ y, ‖X y j‖ ^ 2 := by
  apply Finset.sum_congr rfl
  intro j _
  simp only [swapRows, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  rfl

theorem adjoint_normalization (X : Matrix (r × r) (r × r) ℂ) :
    (∑ j, ∑ y, ‖Xᴴ y j‖ ^ 2) = ∑ j, ∑ y, ‖X y j‖ ^ 2 := by
  simp only [Matrix.conjTranspose_apply, norm_star]
  rw [Finset.sum_comm]

/-- Commuting with a unitary also means that the adjoint commutes with it. -/
theorem adjoint_commutes (X W : Matrix k k ℂ)
    (hWl : Wᴴ * W = 1) (hWr : W * Wᴴ = 1) (hc : W * X = X * W) :
    W * Xᴴ = Xᴴ * W := by
  have hh := congrArg Matrix.conjTranspose hc
  simp only [Matrix.conjTranspose_mul] at hh
  calc
    W * Xᴴ = W * (Xᴴ * (Wᴴ * W)) := by rw [hWl, Matrix.mul_one]
    _ = (W * (Xᴴ * Wᴴ)) * W := by simp only [Matrix.mul_assoc]
    _ = (W * (Wᴴ * Xᴴ)) * W := by rw [hh]
    _ = Xᴴ * W := by rw [← Matrix.mul_assoc W Wᴴ, hWr, Matrix.one_mul]

/-- Entrywise conjugation of coordinate vectors is an isometry, proved
from their finite sum of squared absolute values. -/
def conjugateVector {p : Type*} (v : EuclideanSpace ℂ p) : EuclideanSpace ℂ p :=
  WithLp.toLp 2 (fun i => star (v i))

theorem conjugateVector_norm {p : Type*} [Fintype p] (v : EuclideanSpace ℂ p) :
    ‖conjugateVector v‖ = ‖v‖ := by
  have hs : ‖conjugateVector v‖ ^ 2 = ‖v‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, conjugateVector, WithLp.ofLp_toLp, norm_star]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hs

theorem flattening_conjugate_apply (A : Matrix r k ℂ) (v : EuclideanSpace ℂ k) :
    flattening (A.map star) v = conjugateVector (flattening A (conjugateVector v)) := by
  ext i
  change (∑ j, star (A i j) * v j) = star (∑ j, A i j * star (v j))
  simp

theorem flattening_conjugate_norm (A : Matrix r k ℂ) :
    ‖flattening (A.map star)‖ = ‖flattening A‖ := by
  have hle (B : Matrix r k ℂ) : ‖flattening (B.map star)‖ ≤ ‖flattening B‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro v
    rw [flattening_conjugate_apply, conjugateVector_norm]
    simpa only [conjugateVector_norm] using (flattening B).le_opNorm (conjugateVector v)
  apply le_antisymm (hle A)
  have hh := hle (A.map star)
  simpa only [Matrix.map_map, Function.comp_def, star_star, Matrix.map_id', id_eq] using hh

inductive ReplicaLeg where
  | outputFirst | outputSecond | inputFirst | inputSecond
  deriving DecidableEq, Fintype

/-- All four literal flattenings across one *whole* physical replica.
For r = Bits n, each row consists of n qubits, not one physical site. -/
def replicaLegMatrix (X : Matrix (r × r) (r × r) ℂ) :
    ReplicaLeg → Matrix r (r × (r × r)) ℂ
  | .outputFirst => firstFlatten X
  | .outputSecond => firstFlatten (swapRows X)
  | .inputFirst => firstFlatten X.transpose
  | .inputSecond => firstFlatten (swapRows X.transpose)

theorem replica_input_first_adjoint (X : Matrix (r × r) (r × r) ℂ) :
    replicaLegMatrix X .inputFirst = (firstFlatten Xᴴ).map star := by
  ext i z
  simp [replicaLegMatrix, firstFlatten, Matrix.conjTranspose_apply]

theorem replica_input_second_adjoint (X : Matrix (r × r) (r × r) ℂ) :
    replicaLegMatrix X .inputSecond = (firstFlatten (swapRows Xᴴ)).map star := by
  ext i z
  simp [replicaLegMatrix, firstFlatten, swapRows, Matrix.conjTranspose_apply]

/-- The original two-sided zero extension provides the actual support for
all four flattened legs, including both input legs. All four bounds use the
same original invariant-dimension assumption, not a separate assumption
about the conjugate representation. -/
theorem all_twoReplica_legs_bulk_bound (X : Matrix (r × r) (r × r) ℂ)
    (hunit : ∑ j, ∑ y, ‖X y j‖ ^ 2 = 1)
    (U : G → Matrix r r ℂ)
    (hUl : ∀ g, (U g)ᴴ * U g = 1) (hUr : ∀ g, U g * (U g)ᴴ = 1)
    (hcomm : ∀ g, (U g ⊗ₖ U g) * X = X * (U g ⊗ₖ U g))
    (P : Matrix r r ℂ) (hP : P * P = P) (hPh : Pᴴ = P)
    (hsuppl : (P ⊗ₖ P) * X = X) (hsuppr : X * (P ⊗ₖ P) = X)
    (d : ℝ) (hd : 0 < d)
    (hbulk : ∀ S : Submodule ℂ (EuclideanSpace ℂ r),
      S ≤ LinearMap.range (flattening P).toLinearMap → S ≠ ⊥ →
      Invariant (fun g => (flattening (U g)).toLinearMap) S →
      d ≤ (Module.finrank ℂ S : ℝ)) (leg : ReplicaLeg) :
    ‖flattening (replicaLegMatrix X leg)‖ ≤ 1 / Real.sqrt d := by
  have bound (Y : Matrix (r × r) (r × r) ℂ)
      (hn : ∑ j, ∑ y, ‖Y y j‖ ^ 2 = 1)
      (hc : ∀ g, (U g ⊗ₖ U g) * Y = Y * (U g ⊗ₖ U g))
      (hp : (P ⊗ₖ P) * Y = Y) :
      ‖flattening (firstFlatten Y)‖ ≤ 1 / Real.sqrt d :=
    (twoReplica_bulk_bounds Y hn U hUl hUr hc P hP hp d hd hbulk).2
  have swap_bound (Y : Matrix (r × r) (r × r) ℂ)
      (hn : ∑ j, ∑ y, ‖Y y j‖ ^ 2 = 1)
      (hc : ∀ g, (U g ⊗ₖ U g) * Y = Y * (U g ⊗ₖ U g))
      (hp : (P ⊗ₖ P) * Y = Y) :
      ‖flattening (firstFlatten (swapRows Y))‖ ≤ 1 / Real.sqrt d := by
    apply bound (swapRows Y) ((swapRows_normalization Y).trans hn)
    · intro g
      rw [← swapRows_left, hc, swapRows_right]
    · rw [← swapRows_left, hp]
  have hca : ∀ g, (U g ⊗ₖ U g) * Xᴴ = Xᴴ * (U g ⊗ₖ U g) := by
    intro g
    apply adjoint_commutes X _ _ _ (hcomm g)
    · rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
        hUl, Matrix.one_kronecker_one]
    · rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
        hUr, Matrix.one_kronecker_one]
  have hpa : (P ⊗ₖ P) * Xᴴ = Xᴴ := by
    have hh := congrArg Matrix.conjTranspose hsuppr
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, hPh] using hh
  cases leg with
  | outputFirst => exact bound X hunit hcomm hsuppl
  | outputSecond => exact swap_bound X hunit hcomm hsuppl
  | inputFirst =>
      rw [replica_input_first_adjoint, flattening_conjugate_norm]
      exact bound Xᴴ ((adjoint_normalization X).trans hunit) hca hpa
  | inputSecond =>
      rw [replica_input_second_adjoint, flattening_conjugate_norm]
      exact swap_bound Xᴴ ((adjoint_normalization X).trans hunit) hca hpa

end
end AdditiveDichotomyRebuild.BulkReplicaCommutant
