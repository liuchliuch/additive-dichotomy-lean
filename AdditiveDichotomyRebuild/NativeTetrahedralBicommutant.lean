import AdditiveDichotomyRebuild.ActualUnaryBulkExclusion
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! A finite-dimensional bicommutant argument for actual unitary matrices.
The orthogonal projection onto the span of the vectorized representation
has blocks in the commutant. Evaluating it on the vectorized identity
then puts every element of the bicommutant in the represented span. -/
namespace AdditiveDichotomyRebuild.NativeTetrahedral

open GateSemantics ActualUnaryBulkExclusion BulkMatrixDensity BulkDensitySpectrum
open scoped BigOperators Matrix Kronecker

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

variable {r Γ : Type*} [Fintype r] [DecidableEq r] [Group Γ]

private abbrev Sq (r : Type*) := Matrix r r ℂ

private def packMatrix : Sq r ≃ₗ[ℂ] EuclideanSpace ℂ (r × r) where
  toFun A := WithLp.toLp 2 (fun x => A x.2 x.1)
  invFun x i j := x.ofLp (j,i)
  left_inv A := rfl
  right_inv x := by
    apply WithLp.ofLp_injective 2
    funext a
    rcases a with ⟨c,i⟩
    rfl
  map_add' _ _ := by apply WithLp.ofLp_injective 2; rfl
  map_smul' _ _ := by apply WithLp.ofLp_injective 2; rfl

private def leftLift : Sq r →* Sq (r × r) where
  toFun A := (1 : Sq r) ⊗ₖ A
  map_one' := Matrix.one_kronecker_one
  map_mul' A B := by
    simpa only [one_mul] using Matrix.mul_kronecker_mul (1 : Sq r) (1 : Sq r) A B

private def columnBlock (P : Sq (r × r)) (c d : r) : Sq r := fun i j => P (c,i) (d,j)

private theorem block_leftLift_mul (X : Sq r) (P : Sq (r × r)) (c d : r) :
    columnBlock (leftLift X * P) c d = X * columnBlock P c d := by
  ext i j
  change (∑ z : r × r, ((1 : Sq r) c z.1 * X i z.2) * P z (d,j)) =
    ∑ u : r, X i u * P (c,u) (d,j)
  rw [Fintype.sum_prod_type, Finset.sum_eq_single c]
  · simp
  · intro a _ ha
    simp [Matrix.one_apply_ne (Ne.symm ha)]
  · simp

private theorem block_mul_leftLift (X : Sq r) (P : Sq (r × r)) (c d : r) :
    columnBlock (P * leftLift X) c d = columnBlock P c d * X := by
  ext i j
  change (∑ z : r × r, P (c,i) z * ((1 : Sq r) z.1 d * X z.2 j)) =
    ∑ u : r, P (c,i) (d,u) * X u j
  rw [Fintype.sum_prod_type, Finset.sum_eq_single d]
  · simp
  · intro a _ ha
    simp [Matrix.one_apply_ne ha]
  · simp

private theorem leftLift_pack (X A : Sq r) :
    flattening (leftLift X) (packMatrix A) = packMatrix (X*A) := by
  apply WithLp.ofLp_injective 2
  funext z
  rcases z with ⟨c,i⟩
  change (∑ z : r × r, ((1 : Sq r) c z.1 * X i z.2) * A z.2 z.1) =
    ∑ u : r, X i u * A u c
  rw [Fintype.sum_prod_type, Finset.sum_eq_single c]
  · simp
  · intro a _ ha
    simp [Matrix.one_apply_ne (Ne.symm ha)]
  · simp

theorem mem_matrixSpan_of_commutes_commutant (ρ : Γ →* Sq r)
    (hρ : ∀ g, (ρ g).conjTranspose * ρ g = 1) (X : Sq r)
    (hX : ∀ A : Sq r, (∀ g, Commute (ρ g) A) → Commute X A) :
    X ∈ Submodule.span ℂ (Set.range ρ) := by
  let S := Submodule.span ℂ (Set.range ρ)
  let B := S.map packMatrix.toLinearMap
  let P := orthogonalProjectionMatrix B
  let R := (leftLift (r := r)).comp ρ
  have hStable (g : Γ) (A : Sq r) (hA : A ∈ S) : ρ g * A ∈ S := by
    let L : Sq r →ₗ[ℂ] Sq r := LinearMap.mulLeft ℂ (ρ g)
    have hle : S ≤ S.comap L := by
      apply Submodule.span_le.mpr
      rintro Y ⟨a,rfl⟩
      change ρ g * ρ a ∈ S
      rw [← map_mul]
      exact Submodule.subset_span ⟨g*a,rfl⟩
    exact hle hA
  have hRu (g : Γ) : (R g).conjTranspose * R g = 1 := by
    change ((1 : Sq r) ⊗ₖ ρ g).conjTranspose * ((1 : Sq r) ⊗ₖ ρ g) = 1
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, one_mul, hρ, Matrix.one_kronecker_one]
  have hRange : LinearMap.range (flattening P).toLinearMap = B :=
    range_orthogonalProjectionMatrix B
  have hInv : Invariant (fun g => (flattening (R g)).toLinearMap)
      (LinearMap.range (flattening P).toLinearMap) := by
    rw [hRange]
    rintro g u ⟨A,hA,rfl⟩
    change flattening (leftLift (ρ g)) (packMatrix A) ∈ B
    rw [leftLift_pack]
    exact ⟨_,hStable g A hA,rfl⟩
  have hPR (g : Γ) : leftLift (ρ g) * P = P * leftLift (ρ g) :=
    invariant_projection_commutes R hRu P (orthogonalProjectionMatrix_selfAdjoint B)
      (orthogonalProjectionMatrix_idempotent B) hInv g
  have hBlock (c d : r) (g : Γ) : Commute (ρ g) (columnBlock P c d) := by
    have h := congrArg (fun Q => columnBlock Q c d) (hPR g)
    rwa [block_leftLift_mul, block_mul_leftLift] at h
  have hXP : leftLift X * P = P * leftLift X := by
    ext ⟨c,i⟩ ⟨d,j⟩
    have he : columnBlock (leftLift X * P) c d = columnBlock (P * leftLift X) c d := by
      rw [block_leftLift_mul, block_mul_leftLift]
      exact (hX _ (hBlock c d)).eq
    exact congrFun (congrFun he i) j
  have hOne : (1 : Sq r) ∈ S := Submodule.subset_span ⟨1,map_one ρ⟩
  have hP1 : flattening P (packMatrix (1 : Sq r)) = packMatrix (1 : Sq r) :=
    projection_fixes_range P (orthogonalProjectionMatrix_idempotent B) _ (by
      rw [hRange]
      exact ⟨1,hOne,rfl⟩)
  have he := congrArg (fun Q => flattening Q (packMatrix (1 : Sq r))) hXP
  simp only [flattening_mul, ContinuousLinearMap.comp_apply, hP1, leftLift_pack, mul_one] at he
  have hMem : packMatrix X ∈ B := by
    rw [← hRange, he]
    exact LinearMap.mem_range_self (flattening P).toLinearMap (packMatrix X)
  obtain ⟨A,hA,hAx⟩ := hMem
  exact (packMatrix.injective hAx) ▸ hA

end
end AdditiveDichotomyRebuild.NativeTetrahedral
