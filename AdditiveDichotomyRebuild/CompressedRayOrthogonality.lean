import AdditiveDichotomyRebuild.BulkUnaryOverlap
import AdditiveDichotomyRebuild.TensorCoordinateRelabeling
import Mathlib.Analysis.InnerProductSpace.Orthogonal

/-!
# Literal compression preserves supported Hilbert--Schmidt overlaps

The compressed-ray span is the span of actual `P A P` matrices pulled back
by an explicit coordinate isometry. Both inner-product orientations and
all site/replica regroupings are proved, not assumed. No idempotence of `P`
is needed for the overlap identity: self-adjointness and two-sided support
suffice. The generic coordinate theorem is independent of replica number.
-/
namespace AdditiveDichotomyRebuild.CompressedRayOrthogonality

open scoped BigOperators Matrix Kronecker InnerProduct
open BulkTensorGeometry BulkPhysicalOverlap BulkUnaryOverlap
open CoherentExcitationDecay TensorCoordinateRelabeling

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

variable {α r c ι : Type*} [Fintype α] [DecidableEq α]
  [Fintype r] [DecidableEq r] [Fintype c] [DecidableEq c]

/-- Actual finite-matrix Hilbert--Schmidt pairing, conjugate-linear on the left. -/
def hsInner (X A : Matrix r c ℂ) : ℂ := (Xᴴ * A).trace

/-- Literal compression can be removed against a two-sided supported matrix. -/
theorem hsInner_compress (X A P : Matrix r r ℂ) (hPh : Pᴴ = P)
    (hl : P * X = X) (hr : X * P = X) :
    hsInner X (P * A * P) = hsInner X A := by
  have hl' : Xᴴ * P = Xᴴ := by
    simpa only [Matrix.conjTranspose_mul, hPh] using congrArg Matrix.conjTranspose hl
  have hr' : P * Xᴴ = Xᴴ := by
    simpa only [Matrix.conjTranspose_mul, hPh] using congrArg Matrix.conjTranspose hr
  unfold hsInner
  calc
    (Xᴴ * (P * A * P)).trace = (Xᴴ * P * A * P).trace := by
      simp only [Matrix.mul_assoc]
    _ = (Xᴴ * A * P).trace := by rw [hl']
    _ = (P * Xᴴ * A).trace := Matrix.trace_mul_cycle _ _ _
    _ = (Xᴴ * A).trace := by rw [hr']

/-- The same identity in the orientation used by coherent localization. -/
theorem hsInner_compress_left (X A P : Matrix r r ℂ) (hPh : Pᴴ = P)
    (hl : P * X = X) (hr : X * P = X) :
    hsInner (P * A * P) X = hsInner A X := by
  unfold hsInner
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hPh]
  calc
    (P * (Aᴴ * P) * X).trace = (P * Aᴴ * (P * X)).trace := by
      simp only [Matrix.mul_assoc]
    _ = (P * Aᴴ * X).trace := by rw [hl]
    _ = (Aᴴ * (X * P)).trace := by
      rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
    _ = (Aᴴ * X).trace := by rw [hr]

/-- Matrix entries viewed in the Hilbert--Schmidt Euclidean coordinate space. -/
def matrixVector (A : Matrix r c ℂ) : EuclideanSpace ℂ (r × c) :=
  WithLp.toLp 2 (fun p => A p.1 p.2)

/-- The actual Hilbert--Schmidt coordinate isometry for an arbitrary regrouping. -/
def legCoordinates (e : α ≃ r × c) :
    EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ (r × c) :=
  coordinateReindex e

@[simp] theorem legCoordinates_apply (e : α ≃ r × c)
    (x : EuclideanSpace ℂ α) (i : r) (j : c) :
    legCoordinates e x (i, j) = legMatrix e x i j := rfl

theorem legCoordinates_matrixVector (e : α ≃ r × c) (x : EuclideanSpace ℂ α) :
    legCoordinates e x = matrixVector (legMatrix e x) := rfl

theorem matrixVector_inner (A B : Matrix r c ℂ) :
    inner ℂ (matrixVector A) (matrixVector B) = hsInner A B :=
  (legMatrix_inner (Equiv.refl _) (matrixVector A) (matrixVector B)).symm

/-- Inverse regrouping, using the inverse of the actual coordinate isometry. -/
def matrixTensor (e : α ≃ r × c) (A : Matrix r c ℂ) : EuclideanSpace ℂ α :=
  (legCoordinates e).symm (matrixVector A)

@[simp] theorem matrixTensor_apply (e : α ≃ r × c) (A : Matrix r c ℂ) (a : α) :
    matrixTensor e A a = A (e a).1 (e a).2 := by
  simp [matrixTensor, legCoordinates, coordinateReindex, matrixVector]

@[simp] theorem legMatrix_matrixTensor (e : α ≃ r × c) (A : Matrix r c ℂ) :
    legMatrix e (matrixTensor e A) = A := by
  ext i j
  simp only [legMatrix, matrixTensor_apply, e.apply_symm_apply]

@[simp] theorem matrixTensor_legMatrix (e : α ≃ r × c) (x : EuclideanSpace ℂ α) :
    matrixTensor e (legMatrix e x) = x :=
  (legCoordinates e).symm_apply_apply x

/-- Pull actual two-sided matrix compression back to tensor coordinates. -/
def compressTensor (e : α ≃ r × r) (P : Matrix r r ℂ)
    (x : EuclideanSpace ℂ α) : EuclideanSpace ℂ α :=
  matrixTensor e (P * legMatrix e x * P)

@[simp] theorem legMatrix_compressTensor (e : α ≃ r × r) (P : Matrix r r ℂ)
    (x : EuclideanSpace ℂ α) :
    legMatrix e (compressTensor e P x) = P * legMatrix e x * P :=
  legMatrix_matrixTensor e _

/-- Matrix regrouping is also a literal linear equivalence. -/
def legMatrixLinearEquiv (e : α ≃ r × c) :
    EuclideanSpace ℂ α ≃ₗ[ℂ] Matrix r c ℂ where
  toFun := legMatrix e
  invFun := matrixTensor e
  left_inv := matrixTensor_legMatrix e
  right_inv := legMatrix_matrixTensor e
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The actual tensor compression endomorphism. -/
def compressLinearMap (e : α ≃ r × r) (P : Matrix r r ℂ) :
    EuclideanSpace ℂ α →ₗ[ℂ] EuclideanSpace ℂ α where
  toFun := compressTensor e P
  map_add' x y := by
    apply (legMatrixLinearEquiv e).injective
    change legMatrix e (compressTensor e P (x + y)) =
      legMatrix e (compressTensor e P x + compressTensor e P y)
    rw [show legMatrix e (compressTensor e P x + compressTensor e P y) =
      legMatrix e (compressTensor e P x) + legMatrix e (compressTensor e P y) from rfl]
    simp only [legMatrix_compressTensor]
    change P * (legMatrix e x + legMatrix e y) * P = _
    rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' a x := by
    apply (legMatrixLinearEquiv e).injective
    change legMatrix e (compressTensor e P (a • x)) =
      legMatrix e (a • compressTensor e P x)
    rw [show legMatrix e (a • compressTensor e P x) =
      a • legMatrix e (compressTensor e P x) from rfl]
    simp only [legMatrix_compressTensor]
    change P * (a • legMatrix e x) * P = _
    rw [Matrix.mul_smul, Matrix.smul_mul]

@[simp] theorem compressLinearMap_apply (e : α ≃ r × r) (P : Matrix r r ℂ)
    (x : EuclideanSpace ℂ α) : compressLinearMap e P x = compressTensor e P x := rfl

/-- Supported tensors have exactly the original overlap with compressed tensors. -/
theorem inner_compressTensor_left (e : α ≃ r × r) (P : Matrix r r ℂ)
    (x y : EuclideanSpace ℂ α) (hPh : Pᴴ = P)
    (hl : P * legMatrix e x = legMatrix e x)
    (hr : legMatrix e x * P = legMatrix e x) :
    inner ℂ (compressTensor e P y) x = inner ℂ y x := by
  rw [← legMatrix_inner e, ← legMatrix_inner e, legMatrix_compressTensor]
  exact hsInner_compress_left _ _ _ hPh hl hr

/-- The right-hand orientation follows with the same literal support conditions. -/
theorem inner_compressTensor_right (e : α ≃ r × r) (P : Matrix r r ℂ)
    (x y : EuclideanSpace ℂ α) (hPh : Pᴴ = P)
    (hl : P * legMatrix e x = legMatrix e x)
    (hr : legMatrix e x * P = legMatrix e x) :
    inner ℂ x (compressTensor e P y) = inner ℂ x y := by
  rw [← legMatrix_inner e, ← legMatrix_inner e, legMatrix_compressTensor]
  exact hsInner_compress _ _ _ hPh hl hr

/-- The actual span of a family of compressed vectors, in tensor coordinates. -/
def compressedSpan (e : α ≃ r × r) (P : Matrix r r ℂ)
    (z : ι → EuclideanSpace ℂ α) : Submodule ℂ (EuclideanSpace ℂ α) :=
  Submodule.span ℂ (Set.range (fun i => compressTensor e P (z i)))

/-- Orthogonality to actual compressed generators implies original orthogonality. -/
theorem inner_eq_zero_of_compressedSpan_orthogonal (e : α ≃ r × r)
    (P : Matrix r r ℂ) (z : ι → EuclideanSpace ℂ α) (x : EuclideanSpace ℂ α)
    (hPh : Pᴴ = P) (hl : P * legMatrix e x = legMatrix e x)
    (hr : legMatrix e x * P = legMatrix e x)
    (horth : x ∈ (compressedSpan e P z)ᗮ) (i : ι) : inner ℂ (z i) x = 0 := by
  rw [← inner_compressTensor_left e P x (z i) hPh hl hr]
  exact Submodule.inner_right_of_mem_orthogonal
    (Submodule.subset_span (Set.mem_range_self i)) horth

/-- An application submodule may contain the compressed span rather than equal it. -/
theorem inner_eq_zero_of_compressedSpan_le (e : α ≃ r × r)
    (P : Matrix r r ℂ) (z : ι → EuclideanSpace ℂ α)
    (S : Submodule ℂ (EuclideanSpace ℂ α)) (hS : compressedSpan e P z ≤ S)
    (x : EuclideanSpace ℂ α) (hPh : Pᴴ = P)
    (hl : P * legMatrix e x = legMatrix e x)
    (hr : legMatrix e x * P = legMatrix e x) (horth : x ∈ Sᗮ) (i : ι) :
    inner ℂ (z i) x = 0 :=
  inner_eq_zero_of_compressedSpan_orthogonal e P z x hPh hl hr
    (Submodule.orthogonal_le hS horth) i

/-! ## Unary site/replica coordinates -/

/-- Literal unary compression on the original site-major tensor space. -/
def unaryCompression (n : ℕ) (P : Matrix (Fin n → r) (Fin n → r) ℂ) :
    TensorHilbert n (r × r) →ₗ[ℂ] TensorHilbert n (r × r) :=
  compressLinearMap (wholeLegEquiv n (Equiv.refl _)) P

theorem unaryPhysicalMatrix_compression (n : ℕ)
    (P : Matrix (Fin n → r) (Fin n → r) ℂ) (x : TensorHilbert n (r × r)) :
    unaryPhysicalMatrix n (unaryCompression n P x) =
      P * unaryPhysicalMatrix n x * P :=
  legMatrix_compressTensor _ _ _

/-- The source coherent vector is definitionally the literal product vector. -/
theorem coherentTensor_eq_productVector (n : ℕ) (z : EuclideanSpace ℂ α) :
    coherentTensor n z = productVector n (fun _ => z) := rfl

/-- The exact unary coherent matrix is the n-fold matrix tensor power. -/
theorem unaryPhysicalMatrix_coherent (n : ℕ) (z : EuclideanSpace ℂ (r × r)) :
    unaryPhysicalMatrix n (coherentTensor n z) = matrixPower n (legMatrix (Equiv.refl _) z) := rfl

/-- Span of actual unary compressed coherent rays, without a normalization hypothesis. -/
def unaryCompressedRaySpan (n : ℕ)
    (P : Matrix (Fin n → r) (Fin n → r) ℂ) (z : ι → EuclideanSpace ℂ (r × r)) :
    Submodule ℂ (TensorHilbert n (r × r)) :=
  compressedSpan (wholeLegEquiv n (Equiv.refl _)) P (fun i => coherentTensor n (z i))

/-- Coherent-ray orthogonality follows from actual unary compression and support. -/
theorem unary_coherent_orthogonal_of_mem_orthogonal (n : ℕ)
    (P : Matrix (Fin n → r) (Fin n → r) ℂ) (z : ι → EuclideanSpace ℂ (r × r))
    (x : TensorHilbert n (r × r)) (hPh : Pᴴ = P)
    (hl : P * unaryPhysicalMatrix n x = unaryPhysicalMatrix n x)
    (hr : unaryPhysicalMatrix n x * P = unaryPhysicalMatrix n x)
    (horth : x ∈ (unaryCompressedRaySpan n P z)ᗮ) (i : ι) :
    inner ℂ (coherentTensor n (z i)) x = 0 :=
  inner_eq_zero_of_compressedSpan_orthogonal _ P _ x hPh hl hr horth i

theorem unary_coherent_orthogonal_of_span_le (n : ℕ)
    (P : Matrix (Fin n → r) (Fin n → r) ℂ) (z : ι → EuclideanSpace ℂ (r × r))
    (S : Submodule ℂ (TensorHilbert n (r × r))) (hS : unaryCompressedRaySpan n P z ≤ S)
    (x : TensorHilbert n (r × r)) (hPh : Pᴴ = P)
    (hl : P * unaryPhysicalMatrix n x = unaryPhysicalMatrix n x)
    (hr : unaryPhysicalMatrix n x * P = unaryPhysicalMatrix n x)
    (horth : x ∈ Sᗮ) (i : ι) : inner ℂ (coherentTensor n (z i)) x = 0 :=
  inner_eq_zero_of_compressedSpan_le _ P _ S hS x hPh hl hr horth i

/-! ## Two actual replica legs -/

/-- Two-replica compression uses the actual Kronecker product `P ⊗ₖ P`. -/
def twoReplicaCompression (n : ℕ) (P : Matrix (Fin n → r) (Fin n → r) ℂ) :
    TensorHilbert n (Four r) →ₗ[ℂ] TensorHilbert n (Four r) :=
  compressLinearMap (fourWordEquiv n) (P ⊗ₖ P)

theorem physicalMatrix_compression (n : ℕ)
    (P : Matrix (Fin n → r) (Fin n → r) ℂ) (x : TensorHilbert n (Four r)) :
    physicalMatrix n (twoReplicaCompression n P x) =
      (P ⊗ₖ P) * physicalMatrix n x * (P ⊗ₖ P) :=
  legMatrix_compressTensor _ _ _

/-- Site-major matrix words regroup to two replica-major bit words. -/
def pairWordEquiv (n : ℕ) : (Fin n → r × r) ≃ (Fin n → r) × (Fin n → r) :=
  wholeLegEquiv n (Equiv.refl _)

/-- The two-replica coherent matrix is the exact tensor-power matrix, with
both row and column indices regrouped by the explicit `pairWordEquiv`. -/
theorem physicalMatrix_coherent (n : ℕ) (z : EuclideanSpace ℂ (Four r)) :
    physicalMatrix n (coherentTensor n z) = fun y x =>
      matrixPower n (legMatrix (Equiv.refl _) z)
        ((pairWordEquiv n).symm y) ((pairWordEquiv n).symm x) := rfl

def twoReplicaCompressedRaySpan (n : ℕ)
    (P : Matrix (Fin n → r) (Fin n → r) ℂ) (z : ι → EuclideanSpace ℂ (Four r)) :
    Submodule ℂ (TensorHilbert n (Four r)) :=
  compressedSpan (fourWordEquiv n) (P ⊗ₖ P) (fun i => coherentTensor n (z i))

theorem twoReplica_coherent_orthogonal_of_mem_orthogonal (n : ℕ)
    (P : Matrix (Fin n → r) (Fin n → r) ℂ) (z : ι → EuclideanSpace ℂ (Four r))
    (x : TensorHilbert n (Four r)) (hPh : Pᴴ = P)
    (hl : (P ⊗ₖ P) * physicalMatrix n x = physicalMatrix n x)
    (hr : physicalMatrix n x * (P ⊗ₖ P) = physicalMatrix n x)
    (horth : x ∈ (twoReplicaCompressedRaySpan n P z)ᗮ) (i : ι) :
    inner ℂ (coherentTensor n (z i)) x = 0 := by
  apply inner_eq_zero_of_compressedSpan_orthogonal _ (P ⊗ₖ P) _ x _ hl hr horth i
  rw [Matrix.conjTranspose_kronecker, hPh]

theorem twoReplica_coherent_orthogonal_of_span_le (n : ℕ)
    (P : Matrix (Fin n → r) (Fin n → r) ℂ) (z : ι → EuclideanSpace ℂ (Four r))
    (S : Submodule ℂ (TensorHilbert n (Four r))) (hS : twoReplicaCompressedRaySpan n P z ≤ S)
    (x : TensorHilbert n (Four r)) (hPh : Pᴴ = P)
    (hl : (P ⊗ₖ P) * physicalMatrix n x = physicalMatrix n x)
    (hr : physicalMatrix n x * (P ⊗ₖ P) = physicalMatrix n x)
    (horth : x ∈ Sᗮ) (i : ι) : inner ℂ (coherentTensor n (z i)) x = 0 := by
  apply inner_eq_zero_of_compressedSpan_le _ (P ⊗ₖ P) _ S hS x _ hl hr horth i
  rw [Matrix.conjTranspose_kronecker, hPh]

end
end AdditiveDichotomyRebuild.CompressedRayOrthogonality
