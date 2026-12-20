import AdditiveDichotomyRebuild.NativeMultiTensorAlgebraNormalizerLocal

/-! Literal site-permutation units and their action on full local algebras. -/
namespace AdditiveDichotomyRebuild.NativeMultiTensorAlgebraNormalizer
open NativePermutedTensorObstructionFinite
open scoped Matrix BigOperators
noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
variable {S D : Type*} [Fintype S] [DecidableEq S] [Fintype D] [DecidableEq D]
local notation "C" => Config (S := S) (D := D)

/-- The actual site permutation is invertible. -/
def sitePermutationUnit (σ : Equiv.Perm S) : (Matrix C C ℂ)ˣ where
  val := sitePermutation σ
  inv := sitePermutation σ.symm
  val_inv := by
    ext x y
    simp only [sitePermutation, permMatrix_mul_apply, permMatrix]
    change (if (x ∘ σ) ∘ σ.symm = y then 1 else 0) = (1 : Matrix C C ℂ) x y
    have h : (x ∘ σ) ∘ σ.symm = x := by funext k; simp
    rw [h, Matrix.one_apply]
  inv_val := by
    ext x y
    simp only [sitePermutation, permMatrix_mul_apply, permMatrix]
    change (if (x ∘ σ.symm) ∘ σ = y then 1 else 0) = (1 : Matrix C C ℂ) x y
    have h : (x ∘ σ.symm) ∘ σ = x := by funext k; simp
    rw [h, Matrix.one_apply]

/-- With the matrix convention used here, conjugation takes site `i` to `σ i`. -/
theorem sitePermutationUnit_conjugates_site (σ : Equiv.Perm S) (i : S) (B : Matrix D D ℂ) :
    matrixConjAlgEquiv (sitePermutationUnit (D := D) σ) (siteMatrix i B) =
      siteMatrix (σ i) B := by
  ext x y
  change ((sitePermutation (D := D) σ * siteMatrix i B * sitePermutation σ.symm : Matrix C C ℂ)) x y =
    siteMatrix (σ i) B x y
  simp only [sitePermutation, mul_permMatrix_apply, permMatrix_mul_apply]
  change siteMatrix i B (x ∘ σ) (y ∘ σ) = siteMatrix (σ i) B x y
  simp only [siteMatrix_apply_ite, Function.comp_apply]
  have h : (∀ k, k ≠ i → x (σ k) = y (σ k)) ↔ ∀ k, k ≠ σ i → x k = y k := by
    constructor
    · intro hh k hk
      have hn : σ.symm k ≠ i := fun he => hk (by simpa using congrArg σ he)
      simpa using hh (σ.symm k) hn
    · intro hh k hk
      exact hh (σ k) (fun he => hk (σ.injective he))
  by_cases hh : ∀ k, k ≠ i → x (σ k) = y (σ k)
  · simp only [if_pos hh, if_pos (h.mp hh)]
  · simp only [if_neg hh, if_neg (fun hr => hh (h.mpr hr))]

@[simp] theorem matrixConjAlgEquiv_mul (W V : (Matrix C C ℂ)ˣ) (X : Matrix C C ℂ) :
    matrixConjAlgEquiv (W * V) X = matrixConjAlgEquiv W (matrixConjAlgEquiv V X) := by
  simp [matrixConjAlgEquiv_apply, mul_assoc]

@[simp] theorem matrixConjAlgEquiv_inv_apply (W : (Matrix C C ℂ)ˣ) (X : Matrix C C ℂ) :
    matrixConjAlgEquiv W⁻¹ (matrixConjAlgEquiv W X) = X := by
  simp [matrixConjAlgEquiv_apply, mul_assoc]

@[simp] theorem matrixConjAlgEquiv_apply_inv (W : (Matrix C C ℂ)ˣ) (X : Matrix C C ℂ) :
    matrixConjAlgEquiv W (matrixConjAlgEquiv W⁻¹ X) = X := by
  simp [matrixConjAlgEquiv_apply, mul_assoc]

variable [Nonempty D]

 theorem ConjugatesSite.mul {W V : (Matrix C C ℂ)ˣ} {i j k : S}
    (hW : ConjugatesSite W j k) (hV : ConjugatesSite V i j) :
    ConjugatesSite (W * V) i k := by
  intro X
  rw [matrixConjAlgEquiv_mul]
  exact (hV X).trans (hW _)

 theorem ConjugatesSite.inv {W : (Matrix C C ℂ)ˣ} {i j : S}
    (hW : ConjugatesSite W i j) : ConjugatesSite W⁻¹ j i := by
  intro X
  simpa only [matrixConjAlgEquiv_apply_inv] using (hW (matrixConjAlgEquiv W⁻¹ X)).symm

/-- The site permutation maps the entire local matrix algebra onto the relabeled algebra. -/
theorem sitePermutationUnit_ConjugatesSite (σ : Equiv.Perm S) (i : S) :
    ConjugatesSite (sitePermutationUnit (D := D) σ) i (σ i) := by
  intro X
  constructor
  · rintro ⟨B,rfl⟩
    exact ⟨B, (sitePermutationUnit_conjugates_site σ i B).symm⟩
  · rintro ⟨B,hB⟩
    refine ⟨B, ?_⟩
    apply (matrixConjAlgEquiv (sitePermutationUnit (D := D) σ)).injective
    change matrixConjAlgEquiv (sitePermutationUnit (D := D) σ) (siteMatrix i B) = _
    rw [sitePermutationUnit_conjugates_site]
    exact hB

/-- Removing the induced site permutation leaves an invertible preserving every site. -/
theorem remove_sitePermutation (W : (Matrix C C ℂ)ˣ) (σ : Equiv.Perm S)
    (h : ∀ i, ConjugatesSite W i (σ i)) :
    ∀ i, ConjugatesSite (W * (sitePermutationUnit (D := D) σ)⁻¹) i i := by
  intro i
  have hp := (sitePermutationUnit_ConjugatesSite (D := D) σ (σ.symm i)).inv
  have hw := h (σ.symm i)
  simpa only [Equiv.apply_symm_apply] using hw.mul hp

end
end AdditiveDichotomyRebuild.NativeMultiTensorAlgebraNormalizer
