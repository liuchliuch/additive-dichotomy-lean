import AdditiveDichotomyRebuild.NativeAlgebraicCliffordFrameTensorIntertwiner
import AdditiveDichotomyRebuild.NativeDeterminantNormalization

/-!
# Tensor intertwiners for common Clifford frames

Conjugation by a homogeneous tensor power preserves the determinant and
gives the tensor intertwining equations. Once the unary intertwiner is
unitary, these equations recover the framed matrices.
-/
namespace AdditiveDichotomyRebuild.NativeAlgebraicCliffordFrameTransport
open GateSemantics CollectiveConservation NativeFrameTowerTransport TensorFrameReflection
open NativeAlgebraicCliffordFrameTensorIntertwiner NativeDeterminantNormalization
noncomputable section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

theorem det_inFrame (V : UnaryFrame) {n : ℕ} (U : QubitMatrix n) :
    (inFrame V U).det=U.det := by
  have he := congrArg Matrix.det (tensorPower_isUnitary V.unitary n).1
  rw [Matrix.det_mul,Matrix.det_one] at he
  change ((tensorPower V.matrix n).conjTranspose*U*tensorPower V.matrix n).det=U.det
  rw [Matrix.det_mul,Matrix.det_mul]
  calc
    _ = U.det*((tensorPower V.matrix n).conjTranspose.det*(tensorPower V.matrix n).det) := by ring
    _ = U.det := by rw [he,mul_one]

/-- Even before algebraicity of the common frame has been proved, every
actual framed native determinant is algebraic. -/
theorem algebraic_native_framed_det (G : GateLibrary) (V : UnaryFrame) (g : Fin G.size) :
    IsAlgebraic ℚ (inFrame V (G.matrix g)).det := by
  rw [det_inFrame]
  exact matrix_det_algebraic (G.matrix g) (G.algebraic g)

theorem tensor_intertwines_inFrame (V : UnaryFrame) {n : ℕ} (U : QubitMatrix n) :
    U*tensorPower V.matrix n=tensorPower V.matrix n*inFrame V U := by
  unfold inFrame
  rw [← mul_assoc,← mul_assoc,(tensorPower_isUnitary V.unitary n).2,one_mul]

theorem inFrame_of_tensor_intertwines (V : UnaryFrame) {n : ℕ} (U C : QubitMatrix n)
    (h : U*tensorPower V.matrix n=tensorPower V.matrix n*C) : inFrame V U=C := by
  unfold inFrame
  rw [mul_assoc,h,← mul_assoc,(tensorPower_isUnitary V.unitary n).1,one_mul]

/-- Once actual framed matrices are known algebraic, the original common
unitary frame gives a common algebraic GL2 intertwiner, constructed by
the actual finite-variable polynomial descent theorem. -/
theorem native_algebraic_GL_intertwiner (G : GateLibrary) (V : UnaryFrame)
    (hC : ∀ g, AlgebraicMatrix (inFrame V (G.matrix g))) :
    ∃ A : UnaryMatrix, AlgebraicMatrix A ∧ IsUnit A ∧
      ∀ g, G.matrix g*tensorPower A (G.arity g)=
        tensorPower A (G.arity g)*inFrame V (G.matrix g) := by
  have hV : IsUnit V.matrix :=
    ⟨⟨V.matrix,V.matrix.conjTranspose,V.unitary.2,V.unitary.1⟩,rfl⟩
  exact exists_algebraic_tensor_intertwiner G.arity G.matrix
    (fun g => inFrame V (G.matrix g)) (G.algebraic) hC V.matrix hV
    (fun g => tensor_intertwines_inFrame V (G.matrix g))

end
end AdditiveDichotomyRebuild.NativeAlgebraicCliffordFrameTransport
