import AdditiveDichotomyRebuild.BinaryFixedComplexMatrixError

/-! Exact identity initialization and stable rounded powers for the
fixed-dimension finite matrix machine. Operator errors are charged at
every physical multiplication, without an entrywise norm substitution. -/
namespace AdditiveDichotomyRebuild.BinaryFixedComplexMatrix
open ComputationalBitModel BinaryComplexFixedPrecision NativeLocalMatrixLog
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

def identityData (d m : ℕ) : Data d :=
  fun i j => if i = j then (((2^m:ℕ):ℤ),0) else (0,0)

@[simp] theorem matrixValue_identity (d m : ℕ) :
    matrixValue (identityData d m) m = 1 := by
  ext i j
  by_cases h : i = j <;>
    simp [matrixValue,identityData,Matrix.one_apply,h,value,BinaryDyadicFixedPrecision.fixedValue]

def powerData {d : ℕ} (B : Data d) (m : ℕ) : ℕ → Data d
  | 0 => identityData d m
  | k+1 => multiplyData (powerData B m k) B m

section Error
variable {d : ℕ} [NeZero d]

omit [NeZero d] in
theorem powerData_operator_error (B : Data d) (m : ℕ)
    (hB : operatorNorm (matrixValue B m) ≤ 1) (k : ℕ) :
    operatorNorm (matrixValue (powerData B m k) m-(matrixValue B m)^k) ≤
      (k:ℝ)*(2*(d:ℝ)^3/(2:ℝ)^m) := by
  change ‖matrixValue (powerData B m k) m-(matrixValue B m)^k‖ ≤ _
  change ‖matrixValue B m‖ ≤ 1 at hB
  induction k with
  | zero => simp [powerData]
  | succ k ih =>
      have hr := multiplyData_operator_error (powerData B m k) B m
      change ‖matrixValue (multiplyData (powerData B m k) B m) m-
        matrixValue (powerData B m k) m*matrixValue B m‖ ≤ _ at hr
      have he : matrixValue (powerData B m k) m*matrixValue B m-(matrixValue B m)^(k+1) =
          (matrixValue (powerData B m k) m-(matrixValue B m)^k)*matrixValue B m := by
        rw [pow_succ,sub_mul]
      calc
        _ ≤ ‖matrixValue (multiplyData (powerData B m k) B m) m-
              matrixValue (powerData B m k) m*matrixValue B m‖+
            ‖matrixValue (powerData B m k) m*matrixValue B m-(matrixValue B m)^(k+1)‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ 2*(d:ℝ)^3/(2:ℝ)^m+
            ‖matrixValue (powerData B m k) m-(matrixValue B m)^k‖*‖matrixValue B m‖ := by
          rw [he]
          exact add_le_add hr (norm_mul_le _ _)
        _ ≤ 2*(d:ℝ)^3/(2:ℝ)^m+((k:ℝ)*(2*(d:ℝ)^3/(2:ℝ)^m))*1 :=
          add_le_add (le_refl _) (mul_le_mul ih hB (norm_nonneg _) (by positivity))
        _ = _ := by push_cast; ring

theorem powerData_operator_norm_le_one (B : Data d) (m : ℕ)
    (hB : operatorNorm (matrixValue B m) ≤ 3/4)
    (hm : 2*(d:ℝ)^3/(2:ℝ)^m ≤ 1/4) (k : ℕ) :
    operatorNorm (matrixValue (powerData B m k) m) ≤ 1 := by
  change ‖matrixValue (powerData B m k) m‖ ≤ _
  change ‖matrixValue B m‖ ≤ 3/4 at hB
  induction k with
  | zero => simp [powerData]
  | succ k ih =>
      have hr := multiplyData_operator_error (powerData B m k) B m
      change ‖matrixValue (multiplyData (powerData B m k) B m) m-
        matrixValue (powerData B m k) m*matrixValue B m‖ ≤ _ at hr
      calc
        _ ≤ ‖matrixValue (multiplyData (powerData B m k) B m) m-
              matrixValue (powerData B m k) m*matrixValue B m‖+
            ‖matrixValue (powerData B m k) m*matrixValue B m‖ := by
          simpa only [powerData,sub_add_cancel] using norm_add_le
            (matrixValue (multiplyData (powerData B m k) B m) m-
              matrixValue (powerData B m k) m*matrixValue B m)
            (matrixValue (powerData B m k) m*matrixValue B m)
        _ ≤ 2*(d:ℝ)^3/(2:ℝ)^m+1*(3/4) :=
          add_le_add hr ((norm_mul_le _ _).trans
            (mul_le_mul ih hB (norm_nonneg _) (by norm_num)))
        _ ≤ 1 := by linarith

end Error
end
end AdditiveDichotomyRebuild.BinaryFixedComplexMatrix
