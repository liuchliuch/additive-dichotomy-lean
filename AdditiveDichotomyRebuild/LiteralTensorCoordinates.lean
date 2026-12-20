import AdditiveDichotomyRebuild.GateSemantics

/-!
# Tensor coordinates

Entrywise definitions for complex matrices used in tensor reflection
and the native polynomial equations.
-/
open scoped BigOperators
noncomputable section
namespace AdditiveDichotomyRebuild.TensorMonomialReflection
def reindex {ι κ α β : Type*} (e : α ≃ ι) (f : β ≃ κ)
    (A : Matrix ι κ ℂ) : Matrix α β ℂ :=
  fun i k => A (e i) (f k)

end AdditiveDichotomyRebuild.TensorMonomialReflection
namespace AdditiveDichotomyRebuild.TensorFrameReflection
open GateSemantics TensorMonomialReflection
theorem sum_equiv {α β R : Type*} [Fintype α] [Fintype β]
    [AddCommMonoid R] (e : α ≃ β) (f : β → R) :
    (∑ a : α, f (e a)) = ∑ b : β, f b := by
  classical
  refine Finset.sum_bij (fun a _ => e a) ?_ ?_ ?_ ?_
  · intro a ha
    exact Finset.mem_univ _
  · intro a ha a' ha' heq
    exact e.injective heq
  · intro b hb
    exact ⟨e.symm b, Finset.mem_univ _, e.apply_symm_apply b⟩
  · intro a ha
    rfl

theorem prod_equiv {α β R : Type*} [Fintype α] [Fintype β]
    [CommMonoid R] (e : α ≃ β) (f : β → R) :
    (∏ a : α, f (e a)) = ∏ b : β, f b := by
  classical
  refine Finset.prod_bij (fun a _ => e a) ?_ ?_ ?_ ?_
  · intro a ha
    exact Finset.mem_univ _
  · intro a ha a' ha' heq
    exact e.injective heq
  · intro b hb
    exact ⟨e.symm b, Finset.mem_univ _, e.apply_symm_apply b⟩
  · intro a ha
    rfl

theorem reindex_mul {ι κ μ α β γ : Type*} [Fintype κ] [Fintype β]
    (e : α ≃ ι) (f : β ≃ κ) (g : γ ≃ μ)
    (A : Matrix ι κ ℂ) (B : Matrix κ μ ℂ) :
    reindex e g (A * B) = reindex e f A * reindex f g B := by
  classical
  ext i j
  change (∑ k : κ, A (e i) k * B k (g j)) =
    ∑ b : β, A (e i) (f b) * B (f b) (g j)
  exact (sum_equiv f (fun k => A (e i) k * B k (g j))).symm

@[simp] theorem reindex_one {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (e : α ≃ ι) : reindex e e (1 : Matrix ι ι ℂ) = 1 := by
  classical
  ext i j
  by_cases hij : i = j
  · subst j
    simp [reindex, Matrix.one_apply]
  · have he : e i ≠ e j := fun h => hij (e.injective h)
    simp [reindex, Matrix.one_apply, hij, he]

@[simp] theorem reindex_conjTranspose {ι κ α β : Type*}
    (e : α ≃ ι) (f : β ≃ κ) (A : Matrix ι κ ℂ) :
    reindex f e A.conjTranspose = (reindex e f A).conjTranspose := rfl

theorem reindex_isUnitary {ι α : Type*} [Fintype ι] [Fintype α]
    [DecidableEq ι] [DecidableEq α] (e : α ≃ ι)
    {U : Matrix ι ι ℂ} (hU : IsUnitary U) : IsUnitary (reindex e e U) := by
  rcases hU with ⟨hl, hr⟩
  constructor
  · rw [← reindex_conjTranspose, ← reindex_mul, hl, reindex_one]
  · rw [← reindex_conjTranspose, ← reindex_mul, hr, reindex_one]

end AdditiveDichotomyRebuild.TensorFrameReflection
namespace AdditiveDichotomyRebuild.HomogeneousRayReflection
def matrixTensorPower {ι κ : Type*} (U : Matrix ι κ ℂ) (ell : ℕ) :
    Matrix (Fin ell → ι) (Fin ell → κ) ℂ :=
  fun y x => ∏ k : Fin ell, U (y k) (x k)

theorem matrixTensorPower_smul {ι κ : Type*} (z : ℂ)
    (A : Matrix ι κ ℂ) (ell : ℕ) :
    matrixTensorPower (z • A) ell = (z ^ ell) • matrixTensorPower A ell := by
  ext y x
  simp [matrixTensorPower, smul_eq_mul, Finset.prod_mul_distrib]

end AdditiveDichotomyRebuild.HomogeneousRayReflection
end
