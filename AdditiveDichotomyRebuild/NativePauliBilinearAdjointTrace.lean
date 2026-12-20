import AdditiveDichotomyRebuild.NativeExtraspecialOperatorBasis

/-! Trace of the ordinary bilinear adjoint on the full operator algebra. -/
namespace AdditiveDichotomyRebuild.NativeExtraspecialOperatorBasis

open Matrix Module
open scoped BigOperators
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def bilinearAdjoint (B : MatUnit ι) : Mat ι →ₗ[ℂ] Mat ι :=
  (conjugateLinear B⁻¹).comp (Matrix.transposeLinearEquiv ι ι ℂ ℂ).toLinearMap

@[simp] theorem bilinearAdjoint_apply (B : MatUnit ι) (X : Mat ι) :
    bilinearAdjoint B X = (B⁻¹ : MatUnit ι).val * X.transpose * B.val := by
  change (B⁻¹ : MatUnit ι).val * X.transpose * ((B⁻¹)⁻¹ : MatUnit ι).val = _
  rw [inv_inv]

omit [DecidableEq ι] in
private theorem stdBasis_repr_apply (X : Mat ι) (i j : ι) :
    (Matrix.stdBasis ℂ ι ι).repr X (i,j) = X i j := by
  simp [Matrix.stdBasis,Matrix.ofLinearEquiv]

/-- The diagonal coefficient uses the transposed matrix unit. -/
theorem bilinearAdjoint_trace (B : MatUnit ι) :
    LinearMap.trace ℂ (Mat ι) (bilinearAdjoint B) =
      Matrix.trace ((B⁻¹ : MatUnit ι).val * B.val.transpose) := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (Matrix.stdBasis ℂ ι ι)]
  simp only [Matrix.trace,Matrix.diag_apply,LinearMap.toMatrix_apply,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [stdBasis_repr_apply,Matrix.stdBasis_eq_single,bilinearAdjoint_apply,Matrix.transpose_single]
  simp [Matrix.mul_apply,Matrix.single_apply,ite_and]

theorem bilinearAdjoint_trace_of_transpose (B : MatUnit ι) (ε : ℂ)
    (h : B.val.transpose = ε • B.val) :
    LinearMap.trace ℂ (Mat ι) (bilinearAdjoint B) = ε * (Fintype.card ι : ℂ) := by
  rw [bilinearAdjoint_trace,h,mul_smul_comm,B.inv_mul,Matrix.trace_smul,Matrix.trace_one,
    smul_eq_mul]

/-- Involutory similitudes are bilinear adjoint eigenvectors with the
similitude coefficient as their eigenvalue. -/
theorem bilinearAdjoint_of_involution (B : MatUnit ι) (X : Mat ι) (ε : ℂ)
    (hsq : X * X = 1) (h : X.transpose * B.val * X = ε • B.val) :
    bilinearAdjoint B X = ε • X := by
  have h' : X.transpose * B.val = ε • (B.val * X) := by
    simpa only [mul_assoc,hsq,mul_one,smul_mul_assoc] using
      congrArg (fun M : Mat ι => M * X) h
  rw [bilinearAdjoint_apply,mul_assoc,h',mul_smul_comm,← mul_assoc,B.inv_mul,one_mul]

variable {P : Type*} [CommGroup P] [Fintype P] [DecidableEq P] [Nonempty ι]

/-- The trace of the bilinear adjoint is the sum of its Pauli signs. -/
theorem bilinearAdjoint_trace_of_operatorBasis (s : System P ι) (B : MatUnit ι) (ε : P → ℂ)
    (h : ∀ p, bilinearAdjoint B (s.representative p : Mat ι) =
      ε p • (s.representative p : Mat ι)) :
    LinearMap.trace ℂ (Mat ι) (bilinearAdjoint B) = ∑ p, ε p := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (operatorBasis s)]
  simp only [Matrix.trace,Matrix.diag_apply,LinearMap.toMatrix_apply]
  apply Finset.sum_congr rfl
  intro p _
  rw [operatorBasis_apply,h,map_smul]
  simp only [Finsupp.smul_apply,smul_eq_mul]
  conv_lhs => rw [← operatorBasis_apply s p, Basis.repr_self]
  simp

end
end AdditiveDichotomyRebuild.NativeExtraspecialOperatorBasis
