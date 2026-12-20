import AdditiveDichotomyRebuild.BinaryFixedComplexMatrixLinear
import AdditiveDichotomyRebuild.NativeFixedMatrixPowerError
import AdditiveDichotomyRebuild.NativeLocalMatrixLogApproximation

/-! The logarithm polynomial evaluated by actual shared-exponent integer
matrix arithmetic. Division by j cancels the j-fold accumulated power
error, giving a linear error budget for the whole finite sum. -/
namespace AdditiveDichotomyRebuild.BinaryFixedComplexMatrix
open ComputationalBitModel BinaryComplexFixedPrecision NativeLocalMatrixLog
open scoped BigOperators Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

def matrixValueHom (d m : ℕ) : Data d →+ Matrix (Fin d) (Fin d) ℂ where
  toFun A := matrixValue A m
  map_zero' := by ext i j; exact value_zero m
  map_add' := fun A B => matrixValue_add A B m

theorem matrixValue_zsmul {d : ℕ} (A : Data d) (m : ℕ) (z : ℤ) :
    matrixValue (z • A) m = (z:ℂ) • matrixValue A m := by
  have h := map_zsmul (matrixValueHom d m) z A
  change matrixValue (z • A) m = z • matrixValue A m at h
  simpa only [Int.cast_smul_eq_zsmul] using h

theorem matrixValue_sum {d : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Data d) (m : ℕ) :
    matrixValue (∑ j ∈ s, f j) m = ∑ j ∈ s, matrixValue (f j) m :=
  map_sum (matrixValueHom d m) f s

def logTermData {d : ℕ} (B : Data d) (m j : ℕ) : Data d :=
  ((-1:ℤ)^(j+1)) • divideData (powerData B m j) j m

def logTaylorData {d : ℕ} (B : Data d) (m count : ℕ) : Data d :=
  ∑ j ∈ Finset.range count, logTermData B m j

theorem dividedPower_operator_error {d : ℕ} (B : Data d) (m j : ℕ) (hj : 0<j)
    (hB : operatorNorm (matrixValue B m) ≤ 1) :
    operatorNorm (matrixValue (divideData (powerData B m j) j m) m-
      (j:ℂ)⁻¹ • (matrixValue B m)^j) ≤
        2*(d:ℝ)^2/(2:ℝ)^m+2*(d:ℝ)^3/(2:ℝ)^m := by
  have hd := divideData_operator_error (powerData B m j) j m hj
  have hp := powerData_operator_error B m hB j
  have hc : ‖(j:ℂ)⁻¹‖*(j:ℝ) = 1 := by
    rw [norm_inv,Complex.norm_natCast,inv_mul_cancel₀ (by exact_mod_cast Nat.ne_of_gt hj)]
  have hs : ‖(j:ℂ)⁻¹ • matrixValue (powerData B m j) m-
      (j:ℂ)⁻¹ • (matrixValue B m)^j‖ ≤ 2*(d:ℝ)^3/(2:ℝ)^m := by
    rw [← smul_sub,norm_smul]
    have hm := mul_le_mul_of_nonneg_left hp (norm_nonneg (j:ℂ)⁻¹)
    change ‖(j:ℂ)⁻¹‖*‖matrixValue (powerData B m j) m-(matrixValue B m)^j‖ ≤ _ at hm
    simpa only [← mul_assoc,hc,one_mul] using hm
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hd hs)

theorem logTermData_operator_error {d : ℕ} (B : Data d) (m j : ℕ)
    (hB : operatorNorm (matrixValue B m) ≤ 1) :
    operatorNorm (matrixValue (logTermData B m j) m-
      ((-1)^(j+1)/(j:ℂ):ℂ) • (matrixValue B m)^j) ≤
        2*(d:ℝ)^2/(2:ℝ)^m+2*(d:ℝ)^3/(2:ℝ)^m := by
  rw [operatorNorm_eq]
  cases j with
  | zero =>
      simp only [logTermData,divideData,ite_true,smul_zero]
      simp only [Nat.cast_zero,div_zero,zero_smul,sub_zero]
      have hz : matrixValue (0:Data d) m = 0 := (matrixValueHom d m).map_zero
      rw [hz,norm_zero]
      positivity
  | succ j =>
      unfold logTermData
      rw [matrixValue_zsmul]
      simp only [Int.cast_pow,Int.cast_neg,Int.cast_one]
      rw [div_eq_mul_inv,mul_smul,← smul_sub]
      rw [norm_smul]
      simp only [norm_pow,norm_neg,norm_one,one_pow,one_mul]
      exact dividedPower_operator_error B m (j+1) (by omega) hB

theorem logTaylorData_operator_error {d : ℕ} (B : Data d) (m count : ℕ)
    (hB : operatorNorm (matrixValue B m) ≤ 1) :
    operatorNorm (matrixValue (logTaylorData B m count) m-
      logTaylor count (matrixValue B m)) ≤
        (count:ℝ)*(2*(d:ℝ)^2/(2:ℝ)^m+2*(d:ℝ)^3/(2:ℝ)^m) := by
  rw [logTaylorData,matrixValue_sum,logTaylor,← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ j ∈ Finset.range count, ‖matrixValue (logTermData B m j) m-
        ((-1)^(j+1)/(j:ℂ):ℂ) • (matrixValue B m)^j‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ Finset.range count, (2*(d:ℝ)^2/(2:ℝ)^m+2*(d:ℝ)^3/(2:ℝ)^m) :=
      Finset.sum_le_sum (fun j _ => logTermData_operator_error B m j hB)
    _ = _ := by simp; ring

theorem logTaylorData_approximates_matrixLog {d : ℕ} [NeZero d]
    (U : Matrix (Fin d) (Fin d) ℂ) (B : Data d) (m k : ℕ)
    (hleft : U.conjTranspose*U = 1) (hright : U*U.conjTranspose = 1)
    (hU : operatorNorm (U-1) ≤ 1/2) (ε : ℝ)
    (hentries : ∀ i j, ‖(U-1) i j-matrixValue B m i j‖ ≤ ε)
    (hprecision : (d:ℝ)^2*ε ≤ 1/2) :
    operatorNorm (matrixValue (logTaylorData B m (k+1)) m-matrixLog U) ≤
      (2:ℝ)^(-(k:ℤ))+((k+1:ℕ):ℝ)*
        ((d:ℝ)^2*ε+2*(d:ℝ)^2/(2:ℝ)^m+2*(d:ℝ)^3/(2:ℝ)^m) := by
  have he := NativeFixedMatrixEntryError.operatorNorm_sub_le_of_fin_entries d
    (U-1) (matrixValue B m) ε hentries
  change ‖(U-1)-matrixValue B m‖ ≤ _ at he
  have hB : operatorNorm (matrixValue B m) ≤ 1 := by
    change ‖matrixValue B m‖ ≤ _
    change ‖U-1‖ ≤ _ at hU
    have ht := norm_add_le (matrixValue B m-(U-1)) (U-1)
    rw [sub_add_cancel,norm_sub_rev (matrixValue B m) (U-1)] at ht
    linarith
  have hentries' : ∀ i j, ‖U i j-(matrixValue B m+1) i j‖ ≤ ε := by
    intro i j
    convert hentries i j using 1; congr 1
    simp only [Matrix.sub_apply,Matrix.add_apply]; ring
  have hp := NativeLocalMatrixLogApproximation.matrixLog_taylor_from_entries U
    (matrixValue B m+1) hleft hright hU ε hentries'
      (by simpa only [Fintype.card_fin] using hprecision) k
  simp only [add_sub_cancel_right,Fintype.card_fin] at hp
  have hr := logTaylorData_operator_error B m (k+1) hB
  change ‖matrixValue (logTaylorData B m (k+1)) m-logTaylor (k+1) (matrixValue B m)‖ ≤ _ at hr
  have hp' : ‖logTaylor (k+1) (matrixValue B m)-matrixLog U‖ ≤
      (2:ℝ)^(-(k:ℤ))+((k+1:ℕ):ℝ)*(d:ℝ)^2*ε := by
    rw [norm_sub_rev]
    exact hp
  rw [operatorNorm_eq]
  apply (norm_sub_le_norm_sub_add_norm_sub
    (matrixValue (logTaylorData B m (k+1)) m)
    (logTaylor (k+1) (matrixValue B m)) (matrixLog U)).trans
  have ht := add_le_add hr hp'
  convert ht using 1; ring

end
end AdditiveDichotomyRebuild.BinaryFixedComplexMatrix
