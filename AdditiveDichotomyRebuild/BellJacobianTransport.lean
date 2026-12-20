import AdditiveDichotomyRebuild.BellProjectorTangentCore

/-!
# Genuine native Jacobian transport for Bell forms and crosspoints

The residuals below are the literal tensor commutators, and their derivatives
are proved Fréchet derivatives. Left translation by an exact tensor symmetry
preserves scalar-only tangent kernels. Unitary coordinate changes carry the
actual derivative to the conjugated native action. These are transport
lemmas, not assumptions that any Bell point already has a scalar kernel.
-/

namespace AdditiveDichotomyRebuild.BellJacobianTransport

open BellProjectorTangentCore
open scoped BigOperators Matrix.Norms.Elementwise
set_option backward.isDefEq.respectTransparency false
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

@[simp] theorem tensorPower_one (n : ℕ) : tensorPower (1 : Mat ι) n = 1 := by
  classical
  ext y x
  by_cases h : y = x
  · subst x; simp [tensorPower, Matrix.one_apply]
  · obtain ⟨i, hi⟩ : ∃ i, y i ≠ x i := Function.ne_iff.mp h
    simp only [tensorPower, Matrix.one_apply, if_neg h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

theorem tensorPower_adjoint (A : Mat ι) (n : ℕ) :
    tensorPower A.conjTranspose n = (tensorPower A n).conjTranspose := by
  ext y x
  simp [tensorPower, Matrix.conjTranspose_apply]

def residual (n : ℕ) (R : TensorMat ι n) (A : Mat ι) : TensorMat ι n :=
  R * tensorPower A n - tensorPower A n * R

def linearResidual (n : ℕ) (R : TensorMat ι n) (A H : Mat ι) : TensorMat ι n :=
  R * tangent A n H - tangent A n H * R

def residualDerivative (n : ℕ) (R : TensorMat ι n) (A : Mat ι) :
    Mat ι →L[ℂ] TensorMat ι n :=
  (leftMul R - rightMul R).comp (tangent A n)

@[simp] theorem residualDerivative_apply (n : ℕ) (R : TensorMat ι n) (A H : Mat ι) :
    residualDerivative n R A H = linearResidual n R A H := by
  simp [residualDerivative, linearResidual]

theorem hasFDerivAt_residual (n : ℕ) (R : TensorMat ι n) (A : Mat ι) :
    HasFDerivAt (residual n R) (residualDerivative n R A) A := by
  have h := (leftMul R - rightMul R).hasFDerivAt.comp A (hasFDerivAt_tensorPower A n)
  convert h using 1 <;> first
    | rfl
    | (funext X; simp [residual, Function.comp_def])

theorem fderiv_residual_apply (n : ℕ) (R : TensorMat ι n) (A H : Mat ι) :
    fderiv ℂ (residual n R) A H = linearResidual n R A H := by
  rw [(hasFDerivAt_residual n R A).fderiv, residualDerivative_apply]

/-- Exact intertwining identity, not just a comparison of formal kernels. -/
theorem linearResidual_left_translate (n : ℕ) (R : TensorMat ι n) (L A H : Mat ι)
    (hR : R * tensorPower L n = tensorPower L n * R) :
    linearResidual n R (L * A) (L * H) = tensorPower L n * linearResidual n R A H := by
  simp only [linearResidual, tangent_mul_left, mul_sub]
  rw [← mul_assoc R (tensorPower L n) (tangent A n H), hR]
  simp only [mul_assoc]

theorem linearResidual_left_translate_eq_zero_iff (n : ℕ) (R : TensorMat ι n)
    (L M A H : Mat ι) (hML : M * L = 1)
    (hR : R * tensorPower L n = tensorPower L n * R) :
    linearResidual n R (L * A) (L * H) = 0 ↔ linearResidual n R A H = 0 := by
  rw [linearResidual_left_translate n R L A H hR]
  constructor
  · intro h
    have he := congrArg (fun X : TensorMat ι n => tensorPower M n * X) h
    simpa only [← mul_assoc, ← tensorPower_mul, hML, tensorPower_one,
      one_mul, mul_zero] using he
  · intro h; rw [h, mul_zero]

/-- Scalar-only kernel of the actual family of native Fréchet derivatives. -/
def ScalarKernel {J : Type*} (arity : J → ℕ) (R : (g : J) → TensorMat ι (arity g))
    (A : Mat ι) : Prop :=
  ∀ H : Mat ι, (∀ g, linearResidual (arity g) (R g) A H = 0) → ∃ c : ℂ, H = c • A

/-- The source's equal-character crosspoint translation preserves the exact
projective nondegeneracy condition. No finite-set or isolation oracle enters. -/
theorem scalar_kernel_left_translate_iff {J : Type*} (arity : J → ℕ)
    (R : (g : J) → TensorMat ι (arity g)) (L M A : Mat ι)
    (hML : M * L = 1) (hLM : L * M = 1)
    (hR : ∀ g, R g * tensorPower L (arity g) = tensorPower L (arity g) * R g) :
    ScalarKernel arity R (L * A) ↔ ScalarKernel arity R A := by
  constructor
  · intro hk H hH
    have hLH : ∀ g, linearResidual (arity g) (R g) (L * A) (L * H) = 0 := by
      intro g
      rw [linearResidual_left_translate _ _ _ _ _ (hR g), hH g, mul_zero]
    obtain ⟨c, hc⟩ := hk (L * H) hLH
    refine ⟨c, ?_⟩
    have he := congrArg (fun X : Mat ι => M * X) hc
    simpa only [mul_smul_comm, ← mul_assoc, hML, one_mul] using he
  · intro hk H hH
    have hLMH : L * (M * H) = H := by rw [← mul_assoc, hLM, one_mul]
    have hMH : ∀ g, linearResidual (arity g) (R g) A (M * H) = 0 := by
      intro g
      apply (linearResidual_left_translate_eq_zero_iff _ _ L M A (M * H) hML (hR g)).mp
      rw [hLMH]
      exact hH g
    obtain ⟨c, hc⟩ := hk (M * H) hMH
    refine ⟨c, ?_⟩
    calc
      H = L * (M * H) := hLMH.symm
      _ = L * (c • A) := by rw [hc]
      _ = c • (L * A) := mul_smul_comm _ _ _

/-- Tensor derivative under a true local coordinate conjugation. -/
theorem tangent_conjugate (C A H : Mat ι) (n : ℕ) :
    tangent (C.conjTranspose * A * C) n (C.conjTranspose * H * C) =
      (tensorPower C n).conjTranspose * tangent A n H * tensorPower C n := by
  rw [tangent_mul_right, tangent_mul_left, tensorPower_adjoint]

/-- Native-action and variable conjugation must be transported together. -/
theorem linearResidual_conjugate (n : ℕ) (R : TensorMat ι n) (C A H : Mat ι)
    (hC : C * C.conjTranspose = 1) :
    linearResidual n ((tensorPower C n).conjTranspose * R * tensorPower C n)
      (C.conjTranspose * A * C) (C.conjTranspose * H * C) =
        (tensorPower C n).conjTranspose * linearResidual n R A H * tensorPower C n := by
  have hCn : tensorPower C n * (tensorPower C n).conjTranspose = 1 := by
    rw [← tensorPower_adjoint, ← tensorPower_mul, hC, tensorPower_one]
  simp only [linearResidual, tangent_conjugate, mul_sub, sub_mul]
  congr 1 <;> simp only [mul_assoc, ← mul_assoc (tensorPower C n), hCn, one_mul, mul_one]

/-- Character scalars cannot change a native Jacobian kernel when nonzero. -/
theorem linearResidual_smul_action_eq_zero_iff (n : ℕ) (R : TensorMat ι n)
    (β : ℂ) (hβ : β ≠ 0) (A H : Mat ι) :
    linearResidual n (β • R) A H = 0 ↔ linearResidual n R A H = 0 := by
  have he : linearResidual n (β • R) A H = β • linearResidual n R A H := by
    simp only [linearResidual, smul_mul_assoc, mul_smul_comm, smul_sub]
  rw [he, smul_eq_zero]
  simp [hβ]

end

end AdditiveDichotomyRebuild.BellJacobianTransport
