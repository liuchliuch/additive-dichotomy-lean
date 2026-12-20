import AdditiveDichotomyRebuild.NativeMultiTensorAlgebraNormalizerBasic

/-! The common centralizer of the actual full single-site matrix algebras
is scalar. Diagonal single-site operators kill off-diagonal entries, and
single-site matrix units identify diagonal entries along coordinate updates. -/
namespace AdditiveDichotomyRebuild.NativeMultiTensorAlgebraNormalizer

open NativePermutedTensorObstructionFinite
open scoped Matrix BigOperators
noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
variable {S D : Type*} [Fintype S] [DecidableEq S] [Fintype D] [DecidableEq D]
local notation "C" => Config (S := S) (D := D)

theorem siteMatrix_diagonal (i : S) (f : D → ℂ) :
    siteMatrix i (Matrix.diagonal f) = Matrix.diagonal (fun x : C => f (x i)) := by
  ext x y
  by_cases hxy : x = y
  · subst y
    simp [siteMatrix_apply_ite,Matrix.diagonal_apply]
  · have hlocal : (∀ k, k ≠ i → x k = y k) → x i ≠ y i := by
      intro h he
      apply hxy
      funext k
      by_cases hk : k = i
      · simpa [hk] using he
      · exact h k hk
    by_cases hoff : ∀ k, k ≠ i → x k = y k
    · simp [siteMatrix_apply_ite,hoff,Matrix.diagonal_apply,hxy,hlocal hoff]
    · simp [siteMatrix_apply_ite,hoff,Matrix.diagonal_apply,hxy]

theorem site_commutant_offDiagonal (W : Matrix C C ℂ)
    (hW : ∀ i A, W * siteMatrix i A = siteMatrix i A * W)
    (x y : C) (hxy : x ≠ y) : W x y = 0 := by
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ y i := by simpa [funext_iff] using hxy
  let f : D → ℂ := fun d => if d = x i then 1 else 0
  have h := congrArg (fun A : Matrix C C ℂ => A x y) (hW i (Matrix.diagonal f))
  rw [siteMatrix_diagonal,Matrix.mul_diagonal,Matrix.diagonal_mul] at h
  simpa [f,hi,hi.symm] using h.symm

theorem site_commutant_diagonal (W : Matrix C C ℂ)
    (hW : ∀ i A, W * siteMatrix i A = siteMatrix i A * W) :
    W = Matrix.diagonal (fun x => W x x) := by
  ext x y
  by_cases h : x = y
  · subst y; simp
  · simp only [Matrix.diagonal_apply_ne _ h]
    exact site_commutant_offDiagonal W hW x y h

theorem site_matrixUnit_update (i : S) (x : C) (d : D) :
    siteMatrix i (Matrix.single d (x i) (1 : ℂ)) (Function.update x i d) x = 1 := by
  have hoff : ∀ k, k ≠ i → Function.update x i d k = x k := by
    intro k hk
    exact Function.update_of_ne hk _ _
  rw [siteMatrix_apply_ite,if_pos hoff]
  simp

theorem site_commutant_diagonal_update (W : Matrix C C ℂ)
    (hW : ∀ i A, W * siteMatrix i A = siteMatrix i A * W)
    (x : C) (i : S) (d : D) :
    W (Function.update x i d) (Function.update x i d) = W x x := by
  have h := congrArg (fun A : Matrix C C ℂ => A (Function.update x i d) x)
    (hW i (Matrix.single d (x i) (1:ℂ)))
  have hd := site_commutant_diagonal W hW
  rw [hd,Matrix.diagonal_mul,Matrix.mul_diagonal,site_matrixUnit_update] at h
  simpa only [mul_one,one_mul] using h

theorem eq_of_update_invariant {E : Type*} (f : C → E)
    (hf : ∀ (x : C) (i : S) (d : D), f (Function.update x i d) = f x) (x y : C) :
    f y = f x := by
  have hfinite (s : Finset S) : f (fun i => if i ∈ s then y i else x i) = f x := by
    induction s using Finset.induction_on with
    | empty => simpa using (rfl : f x = f x)
    | @insert i s hi ih =>
      have he : (fun k => if k ∈ insert i s then y k else x k) =
          Function.update (fun k => if k ∈ s then y k else x k) i (y i) := by
        funext k
        by_cases hk : k = i
        · subst k; simp
        · simp [hk]
      rw [he,hf,ih]
  simpa using hfinite Finset.univ

variable [Nonempty D]

/-- No invertibility or unitarity is needed for the common centralizer. -/
theorem site_commutant_scalar (W : Matrix C C ℂ)
    (hW : ∀ i A, W * siteMatrix i A = siteMatrix i A * W) :
    ∃ c : ℂ, W = c • (1 : Matrix C C ℂ) := by
  let x₀ : C := fun _ => Classical.choice inferInstance
  refine ⟨W x₀ x₀,?_⟩
  rw [site_commutant_diagonal W hW]
  ext x y
  have hx : W x x = W x₀ x₀ :=
    eq_of_update_invariant (fun z => W z z) (site_commutant_diagonal_update W hW) x₀ x
  by_cases h : x = y
  · subst y
    simpa only [Matrix.diagonal_apply_eq,Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one] using hx
  · simp [Matrix.diagonal_apply,h,Matrix.one_apply]

theorem siteMatrix_commutant_scalar (W : Matrix C C ℂ)
    (hW : ∀ i A, W * siteMatrix i A = siteMatrix i A * W) :
    ∃ c : ℂ, W = c • (1 : Matrix C C ℂ) :=
  site_commutant_scalar W hW

end
end AdditiveDichotomyRebuild.NativeMultiTensorAlgebraNormalizer
