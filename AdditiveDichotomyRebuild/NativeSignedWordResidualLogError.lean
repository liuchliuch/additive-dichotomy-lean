import AdditiveDichotomyRebuild.BinaryVariableMatrixLogInterior

/-! Error of the actual rounded product of the target and the adjoint
word approximation, after converting both to one physical exponent. -/
namespace AdditiveDichotomyRebuild.NativeSignedWordResidualLog
open NativeLocalMatrixLog BinaryFixedComplexMatrix
open FixedMatrixLogPrecision (δ coefficientExponent C)
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

def precision (d L : ℕ) : ℕ := L + coefficientExponent d + 8

theorem residual_precision_budget (d L : ℕ) :
    (2*(d:ℝ)^3+6*(d:ℝ)^2+1)*δ (precision d L) ≤ δ L/64 := by
  have hc := FixedMatrixLogPrecision.coefficient_le_two_pow d
  have ht : (1:ℝ) ≤ 2^coefficientExponent d := one_le_pow₀ (by norm_num)
  have hcoef : 2*(d:ℝ)^3+6*(d:ℝ)^2+1 ≤ 4*(2:ℝ)^coefficientExponent d := by
    unfold C at hc
    nlinarith [show (0:ℝ) ≤ (d:ℝ)^3 by positivity]
  have hpow : (2:ℝ)^precision d L = (2:ℝ)^L*(2:ℝ)^coefficientExponent d*256 := by
    norm_num [precision,pow_add]
  unfold δ
  rw [hpow]
  calc
    _ ≤ (4*(2:ℝ)^coefficientExponent d)*(1/((2:ℝ)^L*(2:ℝ)^coefficientExponent d*256)) :=
      mul_le_mul_of_nonneg_right hcoef (by positivity)
    _ = _ := by field_simp; norm_num

theorem delta_le_one (m : ℕ) : δ m ≤ 1 := by
  unfold δ
  exact (div_le_one (by positivity)).2 (one_le_pow₀ (by norm_num))

theorem delta_succ (m : ℕ) : δ (m+1) = δ m/2 := by
  unfold δ
  rw [pow_succ]
  ring

theorem scaled_residual_error {d : ℕ} (A B : Data d) (sourceM wordM L : ℕ)
    (U W : Matrix (Fin d) (Fin d) ℂ)
    (hU : ‖U‖ ≤ 1) (hW : ‖W‖ ≤ 1)
    (hB : ‖matrixValue B wordM-W‖ ≤ δ (precision d L)) :
    let M := precision d L
    let R := multiplyData (rescaleData A sourceM M) (adjointData (rescaleData B wordM M)) M
    ‖matrixValue R M-U*W.conjTranspose‖ ≤
      2*‖matrixValue A sourceM-U‖ + δ L/64 := by
  dsimp only
  let M := precision d L
  let X := matrixValue (rescaleData A sourceM M) M
  let Y := matrixValue (rescaleData B wordM M) M
  let Z := matrixValue
    (multiplyData (rescaleData A sourceM M) (adjointData (rescaleData B wordM M)) M) M
  let e := ‖matrixValue A sourceM-U‖
  let r := 2*(d:ℝ)^2*δ M
  let q := 2*(d:ℝ)^3*δ M
  have hXround : ‖X-matrixValue A sourceM‖ ≤ r := by
    simpa only [X,r,δ,mul_one_div,operatorNorm_eq] using rescaleData_operator_error A sourceM M
  have hYround : ‖Y-matrixValue B wordM‖ ≤ r := by
    simpa only [Y,r,δ,mul_one_div,operatorNorm_eq] using rescaleData_operator_error B wordM M
  have hround : ‖Z-X*Y.conjTranspose‖ ≤ q := by
    simpa only [Z,X,Y,q,δ,mul_one_div,matrixValue_adjoint,operatorNorm_eq] using
      multiplyData_operator_error (rescaleData A sourceM M) (adjointData (rescaleData B wordM M)) M
  have hX : ‖X-U‖ ≤ r+e :=
    (norm_sub_le_norm_sub_add_norm_sub X (matrixValue A sourceM) U).trans
      (add_le_add hXround (le_refl _))
  have hY : ‖Y-W‖ ≤ r+δ M :=
    (norm_sub_le_norm_sub_add_norm_sub Y (matrixValue B wordM) W).trans (add_le_add hYround hB)
  have hbudget : q+3*r+δ M ≤ δ L/64 := by
    have hid : q+3*r+δ M = (2*(d:ℝ)^3+6*(d:ℝ)^2+1)*δ M := by dsimp [q,r]; ring
    rw [hid]
    exact residual_precision_budget d L
  have hYnorm : ‖Y‖ ≤ 2 := by
    have h := norm_add_le (Y-W) W
    rw [sub_add_cancel] at h
    have hr : 0 ≤ r := by dsimp [r,δ]; positivity
    have hq : 0 ≤ q := by dsimp [q,δ]; positivity
    linarith [delta_le_one L]
  have hprod : ‖X*Y.conjTranspose-U*W.conjTranspose‖ ≤ 2*(r+e)+(r+δ M) := by
    have hid : X*Y.conjTranspose-U*W.conjTranspose =
        (X-U)*Y.conjTranspose+U*(Y-W).conjTranspose := by
      rw [Matrix.conjTranspose_sub,sub_mul,mul_sub]
      abel
    rw [hid]
    apply (norm_add_le _ _).trans
    apply add_le_add
    · have h := norm_mul_le (X-U) Y.conjTranspose
      rw [show ‖Y.conjTranspose‖=‖Y‖ from norm_star Y] at h
      have hnonneg : 0 ≤ r+e := by dsimp [r,e,δ]; positivity
      have hm := mul_le_mul hX hYnorm (norm_nonneg Y) hnonneg
      exact h.trans (hm.trans_eq (mul_comm _ _))
    · have h := norm_mul_le U (Y-W).conjTranspose
      rw [show ‖(Y-W).conjTranspose‖=‖Y-W‖ from norm_star (Y-W)] at h
      have hm := mul_le_mul hU hY (norm_nonneg _) (show (0:ℝ) ≤ 1 by norm_num)
      exact h.trans (hm.trans_eq (one_mul _))
  have htotal := norm_sub_le_norm_sub_add_norm_sub Z (X*Y.conjTranspose) (U*W.conjTranspose)
  change ‖Z-U*W.conjTranspose‖ ≤ 2*e+δ L/64
  linarith

end
end AdditiveDichotomyRebuild.NativeSignedWordResidualLog
