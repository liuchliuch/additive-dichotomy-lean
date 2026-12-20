import AdditiveDichotomyRebuild.BellCrosspointKernel

/-! Nonzero rescaling preserves actual Bell tensor tangent scalar kernels. -/
namespace AdditiveDichotomyRebuild.BellScalarRayTransport

open BellProjectorTangentCore BellJacobianTransport
open scoped BigOperators Matrix.Norms.Elementwise
set_option backward.isDefEq.respectTransparency false
noncomputable section
variable {α : Type*} [Fintype α] [DecidableEq α]

theorem tensorPower_smul (c : ℂ) (A : Mat α) (n : ℕ) :
    tensorPower (c • A) n = c ^ n • tensorPower A n := by
  ext y x
  simp [tensorPower, Matrix.smul_apply, Finset.prod_mul_distrib]

theorem tangent_smul_base (c : ℂ) (A H : Mat α) (n : ℕ) :
    tangent (c • A) n H = c ^ (n - 1) • tangent A n H := by
  classical
  ext y x
  simp only [tangent_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem linearResidual_smul_base (c : ℂ) (A H : Mat α) (n : ℕ) (R : TensorMat α n) :
    linearResidual n R (c • A) H = c ^ (n - 1) • linearResidual n R A H := by
  simp only [linearResidual, tangent_smul_base, mul_smul_comm, smul_mul_assoc, smul_sub]

theorem scalar_kernel_smul {J : Type*} (arity : J → ℕ)
    (R : (g : J) → TensorMat α (arity g)) (A : Mat α)
    (hA : ScalarKernel arity R A) (c : ℂ) (hc : c ≠ 0) : ScalarKernel arity R (c • A) := by
  intro H hH
  have hk : ∀ g, linearResidual (arity g) (R g) A H = 0 := by
    intro g
    have he := hH g
    rw [linearResidual_smul_base, smul_eq_zero] at he
    exact he.resolve_left (pow_ne_zero _ hc)
  obtain ⟨z, hz⟩ := hA H hk
  refine ⟨z / c, ?_⟩
  rw [smul_smul, div_mul_cancel₀ z hc]
  exact hz

theorem commutes_tensorPower_of_smul (c : ℂ) (hc : c ≠ 0)
    (A : Mat α) (n : ℕ) (R : TensorMat α n)
    (h : R * tensorPower (c • A) n = tensorPower (c • A) n * R) :
    R * tensorPower A n = tensorPower A n * R := by
  rw [tensorPower_smul, mul_smul_comm, smul_mul_assoc] at h
  exact smul_right_injective _ (pow_ne_zero _ hc) h

end
end AdditiveDichotomyRebuild.BellScalarRayTransport
