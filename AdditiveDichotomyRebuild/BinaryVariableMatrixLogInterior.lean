import AdditiveDichotomyRebuild.BinaryVariableMatrixLog

/-! Uniform stability of the existing logarithm machine on a smaller chart.
The Taylor terms give a geometric bound on input errors independent of the
encoded matrix length and of the number of terms evaluated. -/
namespace AdditiveDichotomyRebuild.BinaryVariableMatrixLog
open ComputationalBitModel NativeLocalMatrixLog BinaryFixedComplexMatrix
open FixedMatrixLogPrecision (δ coefficientExponent basePrecision workingPrecision terms)
open scoped BigOperators Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

private theorem norm_pow_sub_pow_interior {A : Type*} [CStarAlgebra A] [NormOneClass A]
    (X Y : A) (hX : ‖X‖ ≤ 3/4) (hY : ‖Y‖ ≤ 3/4) (j : ℕ) :
    ‖X^(j+1)-Y^(j+1)‖ ≤ ((j+1:ℕ):ℝ)*(3/4:ℝ)^j*‖X-Y‖ := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hy : ‖Y^(j+1)‖ ≤ (3/4:ℝ)^(j+1) :=
      (norm_pow_le Y (j+1)).trans (pow_le_pow_left₀ (norm_nonneg Y) hY _)
    have hid : X^(j+1+1)-Y^(j+1+1) = (X^(j+1)-Y^(j+1))*X+Y^(j+1)*(X-Y) := by
      rw [pow_succ X (j+1),pow_succ Y (j+1),sub_mul,mul_sub]
      abel
    calc
      _ ≤ ‖(X^(j+1)-Y^(j+1))*X‖+‖Y^(j+1)*(X-Y)‖ := by rw [hid]; exact norm_add_le _ _
      _ ≤ ‖X^(j+1)-Y^(j+1)‖*‖X‖+‖Y^(j+1)‖*‖X-Y‖ :=
        add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ ≤ (((j+1:ℕ):ℝ)*(3/4:ℝ)^j*‖X-Y‖)*(3/4)+ (3/4:ℝ)^(j+1)*‖X-Y‖ :=
        add_le_add (mul_le_mul ih hX (norm_nonneg _) (by positivity))
          (mul_le_mul_of_nonneg_right hy (norm_nonneg _))
      _ = _ := by simp only [Nat.cast_add,Nat.cast_one,pow_succ (3/4:ℝ) j]; ring

private theorem geometric_three_quarters (k : ℕ) :
    ∑ j ∈ Finset.range k, (3/4:ℝ)^j ≤ 4 := by
  have he : (∑ j ∈ Finset.range k, (3/4:ℝ)^j)+4*(3/4:ℝ)^k = 4 := by
    induction k with
    | zero => norm_num
    | succ k ih => rw [Finset.sum_range_succ,pow_succ]; linarith
  linarith [show (0:ℝ) ≤ 4*(3/4:ℝ)^k by positivity]

theorem logTaylor_lipschitz_interior {A : Type*} [CStarAlgebra A] [NormOneClass A]
    (k : ℕ) (X Y : A) (hX : ‖X‖ ≤ 3/4) (hY : ‖Y‖ ≤ 3/4) :
    ‖logTaylor k X-logTaylor k Y‖ ≤ 4*‖X-Y‖ := by
  have hterm (j : ℕ) : ‖((-1)^(j+1+1)/((j+1:ℕ):ℂ):ℂ) • (X^(j+1)-Y^(j+1))‖ ≤
      (3/4:ℝ)^j*‖X-Y‖ := by
    have hc : ‖((-1)^(j+1+1)/((j+1:ℕ):ℂ):ℂ)‖*((j+1:ℕ):ℝ) = 1 := by
      rw [norm_div,norm_pow,norm_neg,norm_one,one_pow,Complex.norm_natCast]
      exact one_div_mul_cancel (by positivity)
    rw [norm_smul]
    calc
      _ ≤ ‖((-1)^(j+1+1)/((j+1:ℕ):ℂ):ℂ)‖*
          (((j+1:ℕ):ℝ)*(3/4:ℝ)^j*‖X-Y‖) :=
        mul_le_mul_of_nonneg_left (norm_pow_sub_pow_interior X Y hX hY j) (norm_nonneg _)
      _ = _ := by rw [← mul_assoc,← mul_assoc,hc,one_mul]
  rw [logTaylor,logTaylor,← Finset.sum_sub_distrib]
  simp_rw [← smul_sub]
  cases k with
  | zero => simp
  | succ k =>
    apply (norm_sum_le _ _).trans
    rw [Finset.sum_range_succ']
    simp only [pow_zero,sub_self,smul_zero,norm_zero,add_zero]
    calc
      _ ≤ ∑ j ∈ Finset.range k, (3/4:ℝ)^j*‖X-Y‖ := Finset.sum_le_sum (fun j _ => hterm j)
      _ ≤ _ := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (geometric_three_quarters k) (norm_nonneg _)

private theorem dyadic_error_le_one (m : ℕ) : δ m ≤ 1 := by
  unfold δ
  exact (div_le_one (by positivity)).2 (one_le_pow₀ (by norm_num))

attribute [local irreducible] matrixValue rescaleData logTaylorData shiftData

theorem logData_error_interior {d : ℕ} (A : Data d) (inputM L : ℕ)
    (U : Matrix (Fin d) (Fin d) ℂ) [IsStarNormal U]
    (hnear : operatorNorm (U-1) ≤ 1/2)
    (hin : operatorNorm (matrixValue A inputM-U) ≤ 1/8) :
    operatorNorm (matrixValue (logData A inputM L)
      (workingPrecision L (coefficientExponent d))-principalLog U) ≤
        δ L+4*operatorNorm (matrixValue A inputM-U) := by
  by_cases hd : d = 0
  · subst d
    have he : matrixValue (logData A inputM L) (workingPrecision L (coefficientExponent 0)) =
        principalLog U := Subsingleton.elim _ _
    simp only [he,sub_self,operatorNorm_eq,norm_zero]
    unfold δ
    positivity
  let : NeZero d := ⟨hd⟩
  let : Nonempty (Fin d) := ⟨⟨0,Nat.pos_of_ne_zero hd⟩⟩
  let b := basePrecision L (coefficientExponent d)
  let M := workingPrecision L (coefficientExponent d)
  let k := terms L
  let V := matrixValue A inputM
  let B := matrixValue (rescaleData A inputM M) M
  let ρ : ℝ := 2*(d:ℝ)^2/(2:ℝ)^M
  let q : ℝ := ρ+2*(d:ℝ)^3/(2:ℝ)^M
  have hρ : 0 ≤ ρ := by dsimp [ρ]; positivity
  have hρeq : (d:ℝ)^2*δ b = 2*ρ := by
    change (d:ℝ)^2*δ b = 2*(2*(d:ℝ)^2/(2:ℝ)^(b+2))
    rw [pow_add]
    norm_num [δ]
    ring
  have hq : ρ ≤ q := by dsimp only [q]; exact le_add_of_nonneg_right (by positivity)
  have hbudget : δ k+((k+1:ℕ):ℝ)*(2*ρ+q) ≤ δ L := by
    rw [← hρeq]
    simpa only [k,M,b,q,ρ,Nat.cast_add,Nat.cast_one,add_assoc] using
      FixedMatrixLogPrecision.chosen_precision_error d L
  have hcount : (4:ℝ) ≤ ((k+1:ℕ):ℝ) := by
    exact_mod_cast (show 4 ≤ k+1 by dsimp [k,terms]; omega)
  have hgrew := mul_le_mul hcount (show 3*ρ ≤ 2*ρ+q by linarith)
    (show 0 ≤ 3*ρ by positivity) (show 0 ≤ ((k+1:ℕ):ℝ) by positivity)
  have hρsmall : ρ ≤ 1/8 := by
    linarith [hbudget, hgrew, dyadic_error_le_one L, show 0 ≤ δ k by unfold δ; positivity]
  have hBV : ‖B-V‖ ≤ ρ := rescaleData_operator_error A inputM M
  have hBVU : ‖B-U‖ ≤ ρ+‖V-U‖ :=
    (norm_sub_le_norm_sub_add_norm_sub B V U).trans (add_le_add hBV (le_refl _))
  have hB : ‖B-1‖ ≤ 3/4 := by
    have ht := norm_sub_le_norm_sub_add_norm_sub B U 1
    change ‖U-1‖ ≤ 1/2 at hnear
    change ‖V-U‖ ≤ 1/8 at hin
    linarith
  have hP : ‖logTaylor (k+1) (B-1)-principalLog U‖ ≤ δ k+4*(ρ+‖V-U‖) := by
    have hl := logTaylor_lipschitz_interior (k+1) (B-1) (U-1) hB
      (hnear.trans (by norm_num))
    rw [show B-1-(U-1) = B-U by abel] at hl
    have ht := NativeLocalMatrixLogApproximation.robust_principalLog_taylor U U hnear
      (hnear.trans (by norm_num)) k
    rw [sub_self,norm_zero,mul_zero,add_zero,← FixedMatrixLogPrecision.δ_eq_zpow,norm_sub_rev] at ht
    have ht' := norm_sub_le_norm_sub_add_norm_sub (logTaylor (k+1) (B-1))
      (logTaylor (k+1) (U-1)) (principalLog U)
    linarith
  have hshift : matrixValue (shiftData A inputM M) M = B-1 := matrixValue_shiftData _ _ _
  have hr := logTaylorData_operator_error (shiftData A inputM M) M (k+1)
    (by rw [hshift]; exact hB.trans (by norm_num))
  rw [hshift] at hr
  have hR := norm_sub_le_norm_sub_add_norm_sub
    (matrixValue (logTaylorData (shiftData A inputM M) M (k+1)) M)
    (logTaylor (k+1) (B-1)) (principalLog U)
  have hρweight := mul_le_mul_of_nonneg_right hcount hρ
  have hρtwice := mul_le_mul_of_nonneg_left (show ρ ≤ 2*ρ by linarith)
    (show 0 ≤ ((k+1:ℕ):ℝ) by positivity)
  change ‖matrixValue (logTaylorData (shiftData A inputM M) M (k+1)) M-
      logTaylor (k+1) (B-1)‖ ≤ ((k+1:ℕ):ℝ)*q at hr
  change ‖matrixValue (logTaylorData (shiftData A inputM M) M (k+1)) M-
      principalLog U‖ ≤ δ L+4*‖V-U‖
  linarith

theorem output_correct_interior (d : ℕ) (bits : Binary) (U : Matrix (Fin d) (Fin d) ℂ)
    [IsStarNormal U] (hnear : operatorNorm (U-1) ≤ 1/2)
    (hin : operatorNorm (inputValue d bits-U) ≤ 1/8) :
    operatorNorm (matrixValue (data d bits) (precisionClock d bits).length-principalLog U) ≤
      δ (accuracyClock bits).length + 4*operatorNorm (inputValue d bits-U) := by
  have he := logData_error_interior (rawMatrix d (inputWord bits)) (inputClock bits).length
    bits.length U hnear hin
  have hd : δ bits.length ≤ δ (accuracyClock bits).length := by
    unfold δ
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (BinaryNaturalPower.firstPayload_length_le bits))
  rw [precisionClock_length]
  exact he.trans (add_le_add hd (le_refl _))

end
end AdditiveDichotomyRebuild.BinaryVariableMatrixLog
