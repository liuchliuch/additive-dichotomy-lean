import AdditiveDichotomyRebuild.NativeFixedMatrixPowerError
import AdditiveDichotomyRebuild.BinaryFixedAlgebraicMatrix

/-! Stable rounded powers near a contraction. The conservative factor 2^k
is charged by a precision clock linear in the physical exponent bound;
this keeps both the precision and the integer arithmetic polynomial. -/
namespace AdditiveDichotomyRebuild.BinaryFixedComplexMatrix
open NativeLocalMatrixLog
open scoped Matrix.Norms.L2Operator
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

theorem powerData_near_contraction_error {d : ℕ} [NeZero d] (B : Data d) (m : ℕ)
    (U : Matrix (Fin d) (Fin d) ℂ) {η : ℝ}
    (hη : 0 ≤ η) (hη1 : η ≤ 1) (hU : ‖U‖ ≤ 1)
    (hBU : ‖matrixValue B m - U‖ ≤ η) (k : ℕ) :
    ‖matrixValue (powerData B m k) m - U^k‖ ≤
      (k : ℝ) * 2^k * (2*(d : ℝ)^3/(2:ℝ)^m + η) := by
  let δ : ℝ := 2*(d : ℝ)^3/(2:ℝ)^m
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hB : ‖matrixValue B m‖ ≤ 2 := by
    calc
      ‖matrixValue B m‖ ≤ ‖matrixValue B m-U‖+‖U‖ := by
        simpa using norm_add_le (matrixValue B m-U) U
      _ ≤ η+1 := add_le_add hBU hU
      _ ≤ 2 := by linarith
  have hUk (j : ℕ) : ‖U^j‖ ≤ 1 :=
    (norm_pow_le U j).trans (pow_le_one₀ (norm_nonneg U) hU)
  induction k with
  | zero => simp [powerData]
  | succ k ih =>
    simp only [powerData]
    have hr := multiplyData_operator_error (powerData B m k) B m
    change ‖matrixValue (multiplyData (powerData B m k) B m) m -
      matrixValue (powerData B m k) m * matrixValue B m‖ ≤ δ at hr
    have he : matrixValue (powerData B m k) m * matrixValue B m-U^(k+1) =
        (matrixValue (powerData B m k) m-U^k)*matrixValue B m+U^k*(matrixValue B m-U) := by
      rw [pow_succ]
      noncomm_ring
    have hC : 0 ≤ δ+η := add_nonneg hδ hη
    calc
      ‖matrixValue (multiplyData (powerData B m k) B m) m-U^(k+1)‖ ≤
          δ + ‖matrixValue (powerData B m k) m * matrixValue B m-U^(k+1)‖ :=
        (norm_sub_le_norm_sub_add_norm_sub (matrixValue (multiplyData (powerData B m k) B m) m)
          (matrixValue (powerData B m k) m * matrixValue B m) (U^(k+1))).trans
          (add_le_add hr (le_refl _))
      _ ≤ δ + (‖matrixValue (powerData B m k) m-U^k‖*‖matrixValue B m‖+
          ‖U^k‖*‖matrixValue B m-U‖) := by
        rw [he]
        exact add_le_add (le_refl _) ((norm_add_le _ _).trans
          (add_le_add (norm_mul_le _ _) (norm_mul_le _ _)))
      _ ≤ δ + (((k:ℝ)*2^k*(δ+η))*2+1*η) := by
        exact add_le_add (le_refl _) (add_le_add
          (mul_le_mul ih hB (norm_nonneg _) (by positivity))
          (mul_le_mul (hUk k) hBU (norm_nonneg _) (by norm_num)))
      _ = (δ+η)+2*(k:ℝ)*2^k*(δ+η) := by ring
      _ ≤ 2^(k+1)*(δ+η)+2*(k:ℝ)*2^k*(δ+η) := by
        apply add_le_add _ (le_refl _)
        simpa using mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num : (1:ℝ)≤2)) hC
      _ = ((k+1:ℕ):ℝ)*2^(k+1)*(2*(d:ℝ)^3/(2:ℝ)^m+η) := by
        dsimp [δ]
        rw [pow_succ]
        push_cast
        ring

end
end AdditiveDichotomyRebuild.BinaryFixedComplexMatrix
