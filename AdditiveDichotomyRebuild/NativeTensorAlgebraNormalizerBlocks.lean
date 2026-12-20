import AdditiveDichotomyRebuild.NativeDesignTensorIndecomposability
import Mathlib.RepresentationTheory.Irreducible

/-! # Actual tensor intertwiners factor by Schur's lemma

Every matrix block is an actual intertwiner. A nonzero block is invertible
by irreducibility, and multiplying all other blocks by its inverse produces
commuting endomorphisms. Schur scalarity then constructs the tensor factors.
No tensor factorization or algebra-automorphism implementation is an input.
-/
namespace AdditiveDichotomyRebuild.NativeTensorAlgebraNormalizerBlocks
open FiniteMomentCommutant Representation
open scoped Kronecker BigOperators
noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- The literal block with fixed multiplicity indices. -/
def block (U : Matrix (I × J) (I × J) ℂ) (j k : J) : Matrix I I ℂ :=
  fun i l => U (i, j) (l, k)

omit [DecidableEq I] in
theorem block_mul_left (A : Matrix I I ℂ) (U : Matrix (I × J) (I × J) ℂ) (j k : J) :
    block ((A ⊗ₖ (1 : Matrix J J ℂ)) * U) j k = A * block U j k := by
  ext i l
  simp [block, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.one_apply, mul_ite, ite_mul]

omit [DecidableEq I] in
theorem block_mul_right (A : Matrix I I ℂ) (U : Matrix (I × J) (I × J) ℂ) (j k : J) :
    block (U * (A ⊗ₖ (1 : Matrix J J ℂ))) j k = block U j k * A := by
  ext i l
  simp [block, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.one_apply, mul_ite]

variable {G : Type*} [Group G]

/-- Schur scalarity for actual general-linear matrix representations. -/
theorem commuting_eq_scalar (τ : G →* (Matrix I I ℂ)ˣ)
    [IsIrreducible (matrixRepresentation τ)] (A : Matrix I I ℂ)
    (hA : ∀ g, A * matrixValue τ g = matrixValue τ g * A) :
    ∃ c : ℂ, A = c • (1 : Matrix I I ℂ) := by
  let f : IntertwiningMap (matrixRepresentation τ) (matrixRepresentation τ) :=
    { toLinearMap := Matrix.toLin' A
      isIntertwining' g := by
        change (Matrix.toLin' A).comp (Matrix.toLin' (matrixValue τ g)) =
          (Matrix.toLin' (matrixValue τ g)).comp (Matrix.toLin' A)
        rw [← Matrix.toLin'_mul, ← Matrix.toLin'_mul, hA g] }
  obtain ⟨c, hc⟩ := IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed.surjective f
  refine ⟨c, ?_⟩
  apply Matrix.toLin'.injective
  have he := congrArg IntertwiningMap.toLinearMap hc
  change c • (LinearMap.id : (I → ℂ) →ₗ[ℂ] (I → ℂ)) = Matrix.toLin' A at he
  simpa using he.symm

/-- A nonzero square intertwiner is invertible by irreducibility of its
source; no irreducibility certificate for the target is required. -/
theorem intertwiner_isUnit (τ σ : G →* (Matrix I I ℂ)ˣ)
    [IsIrreducible (matrixRepresentation τ)] (A : Matrix I I ℂ) (hne : A ≠ 0)
    (hA : ∀ g, A * matrixValue τ g = matrixValue σ g * A) : IsUnit A := by
  let f : IntertwiningMap (matrixRepresentation τ) (matrixRepresentation σ) :=
    { toLinearMap := Matrix.toLin' A
      isIntertwining' g := by
        change (Matrix.toLin' A).comp (Matrix.toLin' (matrixValue τ g)) =
          (Matrix.toLin' (matrixValue σ g)).comp (Matrix.toLin' A)
        rw [← Matrix.toLin'_mul, ← Matrix.toLin'_mul, hA g] }
  have hf : Function.Injective f :=
    (IsIrreducible.injective_or_eq_zero f).resolve_right (fun hz => by
      apply hne
      apply Matrix.toLin'.injective
      simpa [f] using congrArg IntertwiningMap.toLinearMap hz)
  apply Matrix.mulVec_surjective_iff_isUnit.mp
  exact LinearMap.injective_iff_surjective.mp (show Function.Injective (Matrix.toLin' A) from hf)

/-- One invertible block determines all square intertwiners up to scalar. -/
theorem intertwiner_scalar_multiple (τ σ : G →* (Matrix I I ℂ)ˣ)
    [IsIrreducible (matrixRepresentation τ)] (A : (Matrix I I ℂ)ˣ) (B : Matrix I I ℂ)
    (hA : ∀ g, (A : Matrix I I ℂ) * matrixValue τ g = matrixValue σ g * (A : Matrix I I ℂ))
    (hB : ∀ g, B * matrixValue τ g = matrixValue σ g * B) :
    ∃ c : ℂ, B = c • (A : Matrix I I ℂ) := by
  have hleft : (↑A⁻¹ : Matrix I I ℂ) * (A : Matrix I I ℂ) = 1 := A.inv_val
  have hright : (A : Matrix I I ℂ) * (↑A⁻¹ : Matrix I I ℂ) = 1 := A.val_inv
  have hInv (g) : (↑A⁻¹ : Matrix I I ℂ) * matrixValue σ g =
      matrixValue τ g * (↑A⁻¹ : Matrix I I ℂ) := by
    calc
      _ = (↑A⁻¹ : Matrix I I ℂ) * matrixValue σ g *
          ((A : Matrix I I ℂ) * (↑A⁻¹ : Matrix I I ℂ)) := by rw [hright, mul_one]
      _ = (↑A⁻¹ : Matrix I I ℂ) * (matrixValue σ g * (A : Matrix I I ℂ)) *
          (↑A⁻¹ : Matrix I I ℂ) := by simp only [mul_assoc]
      _ = _ := by rw [← hA, ← mul_assoc, hleft, one_mul]
  obtain ⟨c, hc⟩ := commuting_eq_scalar τ ((↑A⁻¹ : Matrix I I ℂ) * B) (fun g => by
    rw [mul_assoc, hB, ← mul_assoc, hInv, mul_assoc])
  refine ⟨c, ?_⟩
  calc
    B = (A : Matrix I I ℂ) * ((↑A⁻¹ : Matrix I I ℂ) * B) := by rw [← mul_assoc, hright, one_mul]
    _ = _ := by rw [hc, mul_smul_comm, mul_one]

/-- Literal tensor intertwining plus actual irreducibility forces a tensor
product matrix. The factors are constructed from one nonzero matrix block. -/
theorem tensor_intertwiner_factors (τ σ : G →* (Matrix I I ℂ)ˣ)
    [IsIrreducible (matrixRepresentation τ)] (U : Matrix (I × J) (I × J) ℂ)
    (hne : U ≠ 0)
    (hU : ∀ g, U * (matrixValue τ g ⊗ₖ (1 : Matrix J J ℂ)) =
      (matrixValue σ g ⊗ₖ (1 : Matrix J J ℂ)) * U) :
    ∃ A : (Matrix I I ℂ)ˣ, ∃ B : Matrix J J ℂ, U = (A : Matrix I I ℂ) ⊗ₖ B := by
  classical
  have hblocks (j k : J) (g) : block U j k * matrixValue τ g = matrixValue σ g * block U j k := by
    have h := congrArg (fun M : Matrix (I × J) (I × J) ℂ => block M j k) (hU g)
    simpa only [block_mul_left, block_mul_right] using h
  have hex : ∃ j k : J, block U j k ≠ 0 := by
    by_contra! h
    apply hne
    ext ⟨i, j⟩ ⟨l, k⟩
    exact congrFun (congrFun (h j k) i) l
  obtain ⟨j₀, k₀, h₀⟩ := hex
  obtain ⟨A, hA⟩ := intertwiner_isUnit τ σ (block U j₀ k₀) h₀ (hblocks j₀ k₀)
  have hAs (g) : (A : Matrix I I ℂ) * matrixValue τ g = matrixValue σ g * (A : Matrix I I ℂ) := by
    rw [hA]; exact hblocks j₀ k₀ g
  have hc (j k : J) : ∃ c : ℂ, block U j k = c • (A : Matrix I I ℂ) :=
    intertwiner_scalar_multiple τ σ A (block U j k) hAs (hblocks j k)
  choose B hB using hc
  refine ⟨A, B, ?_⟩
  ext ⟨i, j⟩ ⟨l, k⟩
  have h := congrFun (congrFun (hB j k) i) l
  simpa only [block, Matrix.smul_apply, smul_eq_mul, Matrix.kronecker_apply, mul_comm] using h

end
end AdditiveDichotomyRebuild.NativeTensorAlgebraNormalizerBlocks
