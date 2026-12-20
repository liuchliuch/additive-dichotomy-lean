import AdditiveDichotomyRebuild.NativePermutedTensorObstructionFinite
import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv

/-! Actual full single-site matrix algebras on arbitrary finite tensor-index
sets. All embeddings and tensor multiplication laws are literal matrices. -/
namespace AdditiveDichotomyRebuild.NativeMultiTensorAlgebraNormalizer
open NativePermutedTensorObstructionFinite
open scoped Matrix BigOperators
noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
variable {S D : Type*} [Fintype S] [DecidableEq S] [Fintype D] [DecidableEq D]
local notation "C" => Config (S := S) (D := D)

theorem tensorFactors_mul (A B : S → Matrix D D ℂ) :
    tensorFactors (fun i => A i * B i) = tensorFactors A * tensorFactors B := by
  ext x y
  simp only [tensorFactors, Matrix.mul_apply, ← Finset.prod_mul_distrib]
  rw [Fintype.prod_sum]

@[simp] theorem tensorFactors_one : tensorFactors (fun _ : S => (1 : Matrix D D ℂ)) = 1 := by
  ext x y
  by_cases h : x = y
  · subst y; simp [tensorFactors]
  · have hn : ∃ i, x i ≠ y i := by simpa [funext_iff] using h
    obtain ⟨i,hi⟩ := hn
    rw [Matrix.one_apply_ne h]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    exact Matrix.one_apply_ne hi

def tensorUnits (A : S → (Matrix D D ℂ)ˣ) : (Matrix C C ℂ)ˣ where
  val := tensorFactors (fun i => (A i : Matrix D D ℂ))
  inv := tensorFactors (fun i => (↑((A i)⁻¹) : Matrix D D ℂ))
  val_inv := by rw [← tensorFactors_mul]; simp
  inv_val := by rw [← tensorFactors_mul]; simp

def siteMatrix (i : S) (A : Matrix D D ℂ) : Matrix C C ℂ :=
  tensorFactors (fun k => if k = i then A else 1)

theorem siteMatrix_apply (i : S) (A : Matrix D D ℂ) (x y : C) :
    siteMatrix i A x y = A (x i) (y i) *
      ∏ k ∈ Finset.univ.erase i, (1 : Matrix D D ℂ) (x k) (y k) := by
  unfold siteMatrix tensorFactors
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  simp only [ite_true]
  congr 1
  apply Finset.prod_congr rfl
  intro k hk
  simp [Finset.ne_of_mem_erase hk]

theorem siteMatrix_apply_ite (i : S) (A : Matrix D D ℂ) (x y : C) :
    siteMatrix i A x y = if (∀ k, k ≠ i → x k = y k) then A (x i) (y i) else 0 := by
  rw [siteMatrix_apply]
  by_cases h : ∀ k, k ≠ i → x k = y k
  · rw [if_pos h]
    have hp : (∏ k ∈ Finset.univ.erase i, (1 : Matrix D D ℂ) (x k) (y k)) = 1 := by
      apply Finset.prod_eq_one
      intro k hk
      rw [h k (Finset.ne_of_mem_erase hk)]
      exact Matrix.one_apply_eq _
    rw [hp,mul_one]
  · rw [if_neg h]
    push_neg at h
    obtain ⟨k,hki,hxy⟩ := h
    have hp : (∏ k ∈ Finset.univ.erase i, (1 : Matrix D D ℂ) (x k) (y k)) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hki,Finset.mem_univ k⟩)
      exact Matrix.one_apply_ne hxy
    rw [hp,mul_zero]

@[simp] theorem siteMatrix_one (i : S) : siteMatrix (D := D) i 1 = 1 := by
  simpa only [siteMatrix, ite_self] using (tensorFactors_one (S := S) (D := D))

@[simp] theorem siteMatrix_zero (i : S) : siteMatrix (D := D) i 0 = 0 := by
  ext x y
  simp [siteMatrix_apply]

theorem siteMatrix_add (i : S) (A B : Matrix D D ℂ) :
    siteMatrix i (A + B) = siteMatrix i A + siteMatrix i B := by
  ext x y
  simp only [siteMatrix_apply, Matrix.add_apply, add_mul]

theorem siteMatrix_smul (i : S) (c : ℂ) (A : Matrix D D ℂ) :
    siteMatrix i (c • A) = c • siteMatrix i A := by
  ext x y
  simp only [siteMatrix_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem siteMatrix_mul (i : S) (A B : Matrix D D ℂ) :
    siteMatrix i (A * B) = siteMatrix i A * siteMatrix i B := by
  unfold siteMatrix
  rw [← tensorFactors_mul]
  congr 1
  funext k
  by_cases h : k = i <;> simp [h]

def siteAlgHom (i : S) : Matrix D D ℂ →ₐ[ℂ] Matrix C C ℂ where
  toFun := siteMatrix i
  map_one' := siteMatrix_one i
  map_mul' := siteMatrix_mul i
  map_zero' := siteMatrix_zero i
  map_add' := siteMatrix_add i
  commutes' c := by
    simp only [Algebra.algebraMap_eq_smul_one]
    rw [siteMatrix_smul,siteMatrix_one]

def siteAlgebra (i : S) : Subalgebra ℂ (Matrix C C ℂ) := (siteAlgHom (D := D) i).range

theorem mem_siteAlgebra (i : S) (U : Matrix C C ℂ) :
    U ∈ siteAlgebra i ↔ ∃ A : Matrix D D ℂ, siteMatrix i A = U := Iff.rfl

variable [Nonempty D]

theorem siteAlgHom_injective (i : S) : Function.Injective (siteAlgHom (D := D) i) := by
  intro A B h
  let d : D := Classical.choice inferInstance
  ext a b
  have he := congrArg (fun U : Matrix C C ℂ => U (Function.update (fun _ => d) i a)
    (Function.update (fun _ => d) i b)) h
  change siteMatrix i A _ _ = siteMatrix i B _ _ at he
  have hh : ∀ k : S, k ≠ i →
      Function.update (fun _ : S => d) i a k = Function.update (fun _ : S => d) i b k := by
    intro k hk
    simp [Function.update_of_ne hk]
  simpa only [siteMatrix_apply_ite, if_pos hh, Function.update_self] using he

/-- The actual tensor product of local invertibles conjugates a single-site
matrix by exactly the corresponding local invertible. -/
theorem tensorUnits_conjugates_site (A : S → (Matrix D D ℂ)ˣ) (i : S) (B : Matrix D D ℂ) :
    (tensorUnits A : Matrix C C ℂ) * siteMatrix i B * (↑((tensorUnits A)⁻¹) : Matrix C C ℂ) =
      siteMatrix i ((A i : Matrix D D ℂ) * B * (↑((A i)⁻¹) : Matrix D D ℂ)) := by
  change tensorFactors (fun k => (A k : Matrix D D ℂ)) *
    tensorFactors (fun k => if k = i then B else 1) *
    tensorFactors (fun k => (↑((A k)⁻¹) : Matrix D D ℂ)) = _
  rw [← tensorFactors_mul,← tensorFactors_mul]
  unfold siteMatrix
  congr 1
  funext k
  by_cases h : k = i
  · subst k; simp
  · simp [h]

end
end AdditiveDichotomyRebuild.NativeMultiTensorAlgebraNormalizer
