import AdditiveDichotomyRebuild.BinaryFixedComplexMatrixPowersSize
import AdditiveDichotomyRebuild.BinaryFixedComplexMatrixError
import AdditiveDichotomyRebuild.NativeFixedMatrixEntryError

/-! A physical input-length bound for arbitrary decoded matrix values.
This includes malformed words and every nonnegative shared exponent,
and allows numerical programs to choose precision without a norm oracle. -/
namespace AdditiveDichotomyRebuild.NativeFixedMatrixRawNorm
open ComputationalBitModel BinaryComplexFixedPrecision BinaryComplexFixedPrecisionIteration
open BinaryFixedComplexMatrix NativeLocalMatrixLog
open AdditiveDichotomyReconstruction.AlgebraicBisectionBits (fits)
open scoped BigOperators
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

theorem abs_cast_le_of_fits {b : ℕ} {z : ℤ} (hz : fits b z) :
    |(z:ℝ)| ≤ (2:ℝ)^b := by
  apply abs_le.mpr
  constructor
  · exact_mod_cast hz.1
  · exact_mod_cast hz.2.le

theorem abs_fixedValue_le_of_fits {b : ℕ} {z : ℤ} (hz : fits b z) (m : ℕ) :
    |BinaryDyadicFixedPrecision.fixedValue z m| ≤ (2:ℝ)^b := by
  have hp : 1 ≤ (2:ℝ)^m := one_le_pow₀ (by norm_num)
  rw [BinaryDyadicFixedPrecision.fixedValue,abs_div,abs_of_pos (by positivity : (0:ℝ)<2^m)]
  exact (div_le_self (abs_nonneg (z:ℝ)) hp).trans (abs_cast_le_of_fits hz)

theorem value_norm_le_of_fits {b : ℕ} {a : Numerator} (ha : fitsPair b a) (m : ℕ) :
    ‖value a m‖ ≤ (2:ℝ)^(b+1) := by
  have hr := abs_fixedValue_le_of_fits ha.1 m
  have hi := abs_fixedValue_le_of_fits ha.2 m
  unfold value
  calc
    _ ≤ ‖(BinaryDyadicFixedPrecision.fixedValue a.1 m:ℂ)‖+
        ‖(BinaryDyadicFixedPrecision.fixedValue a.2 m:ℂ)*Complex.I‖ := norm_add_le _ _
    _ ≤ (2:ℝ)^b+(2:ℝ)^b := by
      simpa only [Complex.norm_real,Real.norm_eq_abs,norm_mul,Complex.norm_I,mul_one] using
        add_le_add hr hi
    _ = _ := by rw [pow_succ]; ring

theorem rawMatrix_operatorNorm_le (d : ℕ) (bits : Binary) (m : ℕ) :
    operatorNorm (matrixValue (rawMatrix d bits) m) ≤
      (d:ℝ)^2*(2:ℝ)^(2*bits.length+4) := by
  have hentry (i j : Fin d) : ‖matrixValue (rawMatrix d bits) m i j‖ ≤
      (2:ℝ)^(2*bits.length+4) := by
    exact value_norm_le_of_fits (rawMatrix_fits d bits i j) m
  have h := NativeFixedMatrixEntryError.operatorNorm_sub_le_of_fin_entries d
    (matrixValue (rawMatrix d bits) m) 0 ((2:ℝ)^(2*bits.length+4))
      (fun i j => by simpa only [Matrix.zero_apply,sub_zero] using hentry i j)
  simpa only [sub_zero] using h

theorem rawMatrix_operatorNorm_le_of_length (d : ℕ) (bits : Binary) (m L : ℕ)
    (hlen : bits.length ≤ L) :
    operatorNorm (matrixValue (rawMatrix d bits) m) ≤ (d:ℝ)^2*(2:ℝ)^(2*L+4) := by
  apply (rawMatrix_operatorNorm_le d bits m).trans
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)

end
end AdditiveDichotomyRebuild.NativeFixedMatrixRawNorm
