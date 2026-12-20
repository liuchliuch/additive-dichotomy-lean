import AdditiveDichotomyRebuild.BinaryNativeWordFlowTaylor

namespace AdditiveDichotomyRebuild.BinaryNativeWordFlow
open ComputationalBitModel BinaryFixedComplexMatrix NativeLocalMatrixLog
open scoped BigOperators Matrix.Norms.L2Operator
noncomputable section
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false

def roundError (d m : ℕ) : ℝ := 2*(d:ℝ)^3/(2:ℝ)^m+2*(d:ℝ)^2/(2:ℝ)^m

theorem dividedMultiply_error {d : ℕ} (T B : Data d) (m j : ℕ) (hj : 0<j)
    (S X : Matrix (Fin d) (Fin d) ℂ) (hS : ‖S‖ ≤ 1) (hB : ‖matrixValue B m‖ ≤ 1)
    (e ε : ℝ) (hT : ‖matrixValue T m-S‖ ≤ e) (hinput : ‖matrixValue B m-X‖ ≤ ε) :
    ‖matrixValue (divideData (multiplyData T B m) j m) m-(j:ℂ)⁻¹ • (S*X)‖ ≤
      e+ε+roundError d m := by
  have hd := divideData_operator_error (multiplyData T B m) j m hj
  have hm := multiplyData_operator_error T B m
  change ‖matrixValue (divideData (multiplyData T B m) j m) m-
    (j:ℂ)⁻¹ • matrixValue (multiplyData T B m) m‖ ≤ _ at hd
  change ‖matrixValue (multiplyData T B m) m-matrixValue T m*matrixValue B m‖ ≤ _ at hm
  have hinv : ‖(j:ℂ)⁻¹‖ ≤ 1 := by
    rw [norm_inv,Complex.norm_natCast]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast hj)
  have hp : ‖matrixValue T m*matrixValue B m-S*X‖ ≤ e+ε := by
    have he : matrixValue T m*matrixValue B m-S*X =
        (matrixValue T m-S)*matrixValue B m+S*(matrixValue B m-X) := by noncomm_ring
    rw [he]
    calc
      _ ≤ ‖(matrixValue T m-S)*matrixValue B m‖+‖S*(matrixValue B m-X)‖ := norm_add_le _ _
      _ ≤ ‖matrixValue T m-S‖*‖matrixValue B m‖+‖S‖*‖matrixValue B m-X‖ :=
        add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ ≤ e*1+1*ε := add_le_add
        (mul_le_mul hT hB (norm_nonneg _) ((norm_nonneg _).trans hT))
        (mul_le_mul hS hinput (norm_nonneg _) (by norm_num))
      _ = _ := by ring
  have hdiff : ‖matrixValue (multiplyData T B m) m-S*X‖ ≤
      2*(d:ℝ)^3/(2:ℝ)^m+e+ε := by
    apply (norm_sub_le_norm_sub_add_norm_sub (matrixValue (multiplyData T B m) m)
      (matrixValue T m*matrixValue B m) (S*X)).trans
    simpa only [add_assoc] using add_le_add hm hp
  have hs : ‖(j:ℂ)⁻¹ • matrixValue (multiplyData T B m) m-(j:ℂ)⁻¹ • (S*X)‖ ≤
      2*(d:ℝ)^3/(2:ℝ)^m+e+ε := by
    rw [← smul_sub,norm_smul]
    exact (mul_le_mul_of_nonneg_right hinv (norm_nonneg _)).trans (by simpa using hdiff)
  apply (norm_sub_le_norm_sub_add_norm_sub (matrixValue (divideData (multiplyData T B m) j m) m)
    ((j:ℂ)⁻¹ • matrixValue (multiplyData T B m) m) ((j:ℂ)⁻¹ • (S*X))).trans
  convert add_le_add hd hs using 1 <;> unfold roundError <;> ring

theorem termData_error {d : ℕ} [NeZero d] (B : Data d) (m : ℕ)
    (X : Matrix (Fin d) (Fin d) ℂ) (hX : ‖X‖ ≤ 1) (hB : ‖matrixValue B m‖ ≤ 1)
    (ε : ℝ) (hinput : ‖matrixValue B m-X‖ ≤ ε) (j : ℕ) :
    ‖matrixValue (termData B m j) m-exactTerm X j‖ ≤ (j:ℝ)*(ε+roundError d m) := by
  induction j with
  | zero => simp [termData,matrixValue_identity]
  | succ j ih =>
    have h := dividedMultiply_error (termData B m j) B m (j+1) (by omega)
      (exactTerm X j) X (exactTerm_norm_le_one X hX j) hB
      ((j:ℝ)*(ε+roundError d m)) ε ih hinput
    rw [termData,exactTerm_succ]
    convert h using 1 <;> push_cast <;> ring

theorem taylorData_error {d : ℕ} [NeZero d] (B : Data d) (m count : ℕ)
    (X : Matrix (Fin d) (Fin d) ℂ) (hX : ‖X‖ ≤ 1) (hB : ‖matrixValue B m‖ ≤ 1)
    (ε : ℝ) (hinput : ‖matrixValue B m-X‖ ≤ ε) :
    ‖matrixValue (taylorData B m count) m-exactTaylor X count‖ ≤
      (count:ℝ)^2*(ε+roundError d m) := by
  have he : 0 ≤ ε+roundError d m := by
    have hε : 0 ≤ ε := (norm_nonneg _).trans hinput
    unfold roundError
    positivity
  rw [taylorData,matrixValue_sum,exactTaylor,← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ j ∈ Finset.range count, ‖matrixValue (termData B m j) m-exactTerm X j‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.range count, (count:ℝ)*(ε+roundError d m) := by
      apply Finset.sum_le_sum
      intro j hj
      exact (termData_error B m X hX hB ε hinput j).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.mem_range.mp hj).le) he)
    _ = _ := by simp; ring

theorem taylorData_exp_error {d : ℕ} [NeZero d] (B : Data d) (m k : ℕ)
    (X : Matrix (Fin d) (Fin d) ℂ) (hX : ‖X‖ ≤ 1) (hB : ‖matrixValue B m‖ ≤ 1)
    (ε : ℝ) (hinput : ‖matrixValue B m-X‖ ≤ ε) :
    operatorNorm (matrixValue (taylorData B m (k+1)) m-NormedSpace.exp X) ≤
      3/(2:ℝ)^k+((k+1:ℕ):ℝ)^2*(ε+roundError d m) := by
  have ht := taylorData_error B m (k+1) X hX hB ε hinput
  have he := exp_tail_le X hX k
  rw [norm_sub_rev] at he
  apply (norm_sub_le_norm_sub_add_norm_sub (matrixValue (taylorData B m (k+1)) m)
    (exactTaylor X (k+1)) (NormedSpace.exp X)).trans
  simpa only [add_comm] using add_le_add ht he

end
end AdditiveDichotomyRebuild.BinaryNativeWordFlow
