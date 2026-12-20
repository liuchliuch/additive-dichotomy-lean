import AdditiveDichotomyRebuild.NativeAlgebraicPauliLinePolarSqrt
import AdditiveDichotomyRebuild.NativeAlgebraicCliffordFrameTensorPositive

/-! Polar normalization preserves every actual tensor intertwining
identity between unitary native matrices. In dimension two the positive
factor and its inverse have algebraic entries, so one common algebraic
unary unitary is obtained without an algebraic spectral basis. -/
namespace AdditiveDichotomyRebuild.NativeAlgebraicPauliLine
open GateSemantics CollectiveConservation NativeDeterminantNormalization
open TensorFrameReflection
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator ComplexOrder
noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

theorem algebraic_unary_inverse (A : UnaryMatrix) (hA : AlgebraicMatrix A) :
    AlgebraicMatrix A⁻¹ := by
  rw [Matrix.inv_def,Ring.inverse_eq_inv]
  have hd := (matrix_det_algebraic A hA).inv
  intro i j
  apply hd.mul
  rw [Matrix.adjugate_fin_two]
  fin_cases i <;> fin_cases j <;> simp only [Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.head_cons,Matrix.cons_val]
  · exact hA 1 1
  · exact (hA 0 1).neg
  · exact (hA 1 0).neg
  · exact hA 0 0

theorem gram_commutes_of_intertwiner {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U C A : Matrix ι ι ℂ) (hU : IsUnitary U) (hC : IsUnitary C)
    (h : U*A = A*C) : Commute (A.conjTranspose*A) C := by
  have hg : C.conjTranspose*(A.conjTranspose*A)*C = A.conjTranspose*A := by
    calc
      _ = (A*C).conjTranspose*(A*C) := by simp only [Matrix.conjTranspose_mul,mul_assoc]
      _ = (U*A).conjTranspose*(U*A) := congrArg (fun M => M.conjTranspose*M) h.symm
      _ = A.conjTranspose*(U.conjTranspose*U)*A := by
        simp only [Matrix.conjTranspose_mul,mul_assoc]
      _ = A.conjTranspose*A := by rw [hU.1]; simp
  have he := congrArg (fun M : Matrix ι ι ℂ => C*M) hg
  have he' : (A.conjTranspose*A)*C = C*(A.conjTranspose*A) := by
    simpa only [← mul_assoc,hC.2,one_mul] using he
  exact he'

theorem commute_inverse_of_two_sided {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B C : Matrix ι ι ℂ) (hAB : A*B = 1) (hBA : B*A = 1)
    (h : Commute A C) : Commute B C := by
  change B*C = C*B
  calc
    B*C = B*C*(A*B) := by rw [hAB,mul_one]
    _ = B*(C*A)*B := by simp only [mul_assoc]
    _ = B*(A*C)*B := by rw [← h.eq]
    _ = (B*A)*C*B := by simp only [mul_assoc]
    _ = C*B := by rw [hBA,one_mul]

/-- One common algebraic GL₂ intertwiner yields one common algebraic
unitary intertwiner at every arity in the actual native family. No square
root, positive factor, or commutant certificate is supplied by the caller. -/
theorem exists_algebraic_unitary_tensor_intertwiner {I : Type*}
    (arity : I → ℕ) (U C : ∀ i, QubitMatrix (arity i))
    (hU : ∀ i, IsUnitary (U i)) (hC : ∀ i, IsUnitary (C i))
    (A : UnaryMatrix) (hAa : AlgebraicMatrix A) (hA : IsUnit A)
    (hinter : ∀ i, U i * tensorPower A (arity i) = tensorPower A (arity i) * C i) :
    ∃ V : UnaryFrame, AlgebraicMatrix V.matrix ∧
      ∀ i, U i * tensorPower V.matrix (arity i) = tensorPower V.matrix (arity i) * C i := by
  let G := A.conjTranspose*A
  have hGa : AlgebraicMatrix G :=
    AlgebraicMatrix.mul (fun i j => algebraic_star (hAa j i)) hAa
  have hG : G.PosDef :=
    Matrix.PosDef.conjTranspose_mul_self A (Matrix.mulVec_injective_of_isUnit hA)
  let H := CFC.sqrt G
  have hHn : 0 ≤ H := CFC.sqrt_nonneg G
  have hHp : H.PosSemidef := Matrix.nonneg_iff_posSemidef.mp hHn
  have hHu : IsUnit H := (CFC.isUnit_sqrt_iff G hG.posSemidef.nonneg).mpr hG.isUnit
  have hHiH : H⁻¹*H = 1 := Matrix.nonsing_inv_mul H (Matrix.isUnit_iff_isUnit_det H |>.mp hHu)
  have hHHi : H*H⁻¹ = 1 := Matrix.mul_nonsing_inv H (Matrix.isUnit_iff_isUnit_det H |>.mp hHu)
  have hHsq : H*H = G := CFC.sqrt_mul_sqrt_self G hG.posSemidef.nonneg
  have hHH : H.conjTranspose = H := hHp.isHermitian
  have hHa : AlgebraicMatrix H := positive_sqrt_algebraic G hG hGa
  let V : UnaryMatrix := A*H⁻¹
  have hVleft : V.conjTranspose*V = 1 := by
    change (A*H⁻¹).conjTranspose*(A*H⁻¹) = 1
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_nonsing_inv,hHH]
    calc
      H⁻¹*A.conjTranspose*(A*H⁻¹) = H⁻¹*(A.conjTranspose*A)*H⁻¹ := by simp only [mul_assoc]
      _ = H⁻¹*(H*H)*H⁻¹ := by rw [hHsq]
      _ = (H⁻¹*H)*(H*H⁻¹) := by simp only [mul_assoc]
      _ = 1 := by rw [hHiH,hHHi,one_mul]
  have hV : IsUnitary V := ⟨hVleft,mul_eq_one_comm.mp hVleft⟩
  refine ⟨⟨V,hV⟩,hAa.mul (algebraic_unary_inverse H hHa),?_⟩
  intro i
  have hgram : Commute (tensorPower G (arity i)) (C i) := by
    change Commute (tensorPower (A.conjTranspose*A) (arity i)) (C i)
    rw [tensorPower_mul,tensorPower_conjTranspose]
    exact gram_commutes_of_intertwiner (U i) (C i) (tensorPower A (arity i)) (hU i) (hC i)
      (hinter i)
  have hroot : Commute (tensorPower H (arity i)) (C i) :=
    commuting_tensorPower_sqrt G hG.posSemidef (arity i) (C i) hgram
  have hTHi : tensorPower H⁻¹ (arity i)*tensorPower H (arity i) = 1 := by
    rw [← tensorPower_mul,hHiH,tensorPower_one]
  have hTH : tensorPower H (arity i)*tensorPower H⁻¹ (arity i) = 1 := by
    rw [← tensorPower_mul,hHHi,tensorPower_one]
  have hinv := commute_inverse_of_two_sided (tensorPower H (arity i))
    (tensorPower H⁻¹ (arity i)) (C i) hTH hTHi hroot
  change U i * tensorPower (A*H⁻¹) (arity i) = tensorPower (A*H⁻¹) (arity i)*C i
  rw [tensorPower_mul]
  calc
    U i*(tensorPower A (arity i)*tensorPower H⁻¹ (arity i)) =
        (U i*tensorPower A (arity i))*tensorPower H⁻¹ (arity i) := by simp only [mul_assoc]
    _ = (tensorPower A (arity i)*C i)*tensorPower H⁻¹ (arity i) := by rw [hinter]
    _ = tensorPower A (arity i)*(C i*tensorPower H⁻¹ (arity i)) := by simp only [mul_assoc]
    _ = tensorPower A (arity i)*(tensorPower H⁻¹ (arity i)*C i) := by rw [hinv.eq]
    _ = (tensorPower A (arity i)*tensorPower H⁻¹ (arity i))*C i := by simp only [mul_assoc]

end
end AdditiveDichotomyRebuild.NativeAlgebraicPauliLine
