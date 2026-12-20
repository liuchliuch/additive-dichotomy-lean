import AdditiveDichotomyRebuild.BinaryFixedComplexMatrixMachine
import AdditiveDichotomyRebuild.NativeFixedMatrixEntryError

/-! Exact adjoint semantics and uniform entrywise error for the actual
fixed-dimension rounded product. No input norm restriction is needed for
the rounding bound; contraction estimates are supplied separately. -/
namespace AdditiveDichotomyRebuild.BinaryFixedComplexMatrix
open ComputationalBitModel BinaryComplexFixedPrecision
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

def matrixValue {d : ℕ} (A : Data d) (m : ℕ) : Matrix (Fin d) (Fin d) ℂ :=
  fun i j => value (A i j) m

theorem value_zero (m : ℕ) : value (0 : Numerator) m = 0 := by
  simp [value,BinaryDyadicFixedPrecision.fixedValue]

theorem value_add (a b : Numerator) (m : ℕ) :
    value (a+b) m = value a m+value b m := by
  simp only [value,BinaryDyadicFixedPrecision.fixedValue,Prod.fst_add,Prod.snd_add,
    Int.cast_add,add_div,Complex.ofReal_add]
  ring

theorem value_sum {ι : Type*} (s : Finset ι) (f : ι → Numerator) (m : ℕ) :
    value (∑ k ∈ s, f k) m = ∑ k ∈ s, value (f k) m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [value_zero]
  | @insert a s ha ih => rw [Finset.sum_insert ha,Finset.sum_insert ha,value_add,ih]

theorem value_conjugatePair (a : Numerator) (m : ℕ) :
    value (conjugatePair a) m = star (value a m) := by
  apply Complex.ext <;>
    simp [value_re,value_im,conjugatePair,BinaryDyadicFixedPrecision.fixedValue,neg_div]

/-- The actual adjoint program is exact at the shared exponent. -/
theorem matrixValue_adjoint {d : ℕ} (A : Data d) (m : ℕ) :
    matrixValue (adjointData A) m = (matrixValue A m).conjTranspose := by
  ext i j
  exact value_conjugatePair (A j i) m

theorem matrixValue_multiply_entry {d : ℕ} (A B : Data d) (m : ℕ) (i j : Fin d) :
    matrixValue (multiplyData A B m) m i j = ∑ k, value (multiply (A i k) (B k j) m) m :=
  value_sum Finset.univ _ m

/-- Every complex multiplication rounds by less than two scaled units;
the fixed row sum adds at most d such errors. -/
theorem multiplyData_entry_error {d : ℕ} (A B : Data d) (m : ℕ) (i j : Fin d) :
    ‖matrixValue (multiplyData A B m) m i j-(matrixValue A m*matrixValue B m) i j‖ ≤
      (d:ℝ)*(2/(2:ℝ)^m) := by
  rw [matrixValue_multiply_entry,Matrix.mul_apply,← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ k : Fin d, ‖value (multiply (A i k) (B k j) m) m-
        value (A i k) m*value (B k j) m‖ := norm_sum_le _ _
    _ ≤ ∑ _k : Fin d, 2/(2:ℝ)^m :=
      Finset.sum_le_sum (fun k _ => (multiply_error (A i k) (B k j) m).le)
    _ = _ := by simp

/-- Rounded entries retain the scalar multiplier's norm contraction. -/
theorem multiplyData_entry_norm {d : ℕ} (A B : Data d) (m : ℕ) (i j : Fin d) :
    ‖matrixValue (multiplyData A B m) m i j‖ ≤
      ∑ k, ‖matrixValue A m i k‖*‖matrixValue B m k j‖ := by
  rw [matrixValue_multiply_entry]
  exact (norm_sum_le _ _).trans
    (Finset.sum_le_sum (fun k _ => multiply_norm_le (A i k) (B k j) m))

theorem multiplyData_entry_norm_le {d : ℕ} (A B : Data d) (m : ℕ)
    (a b : ℝ) (ha : 0 ≤ a) (_hb : 0 ≤ b)
    (hA : ∀ i j, ‖matrixValue A m i j‖ ≤ a) (hB : ∀ i j, ‖matrixValue B m i j‖ ≤ b)
    (i j : Fin d) : ‖matrixValue (multiplyData A B m) m i j‖ ≤ (d:ℝ)*a*b := by
  apply (multiplyData_entry_norm A B m i j).trans
  have hh := Finset.sum_le_sum (fun k (_ : k ∈ (Finset.univ : Finset (Fin d))) =>
    mul_le_mul (hA i k) (hB k j) (norm_nonneg _) ha)
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_assoc] using hh

/-- A dimension-polynomial total entrywise bound, suitable for subsequent
conversion to an operator norm in the compiler's analytic error proof. -/
theorem multiplyData_total_error {d : ℕ} (A B : Data d) (m : ℕ) :
    (∑ i : Fin d, ∑ j : Fin d,
      ‖matrixValue (multiplyData A B m) m i j-(matrixValue A m*matrixValue B m) i j‖) ≤
      (d:ℝ)^3*(2/(2:ℝ)^m) := by
  have hh := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin d))) =>
    Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin d))) =>
      multiplyData_entry_error A B m i j))
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  convert hh using 1; ring

/-- The genuine Euclidean operator norm used by the native compiler. -/
theorem multiplyData_operator_error {d : ℕ} (A B : Data d) (m : ℕ) :
    NativeLocalMatrixLog.operatorNorm
      (matrixValue (multiplyData A B m) m-matrixValue A m*matrixValue B m) ≤
      2*(d:ℝ)^3/(2:ℝ)^m := by
  have h := NativeFixedMatrixEntryError.operatorNorm_sub_le_of_fin_entries d
    (matrixValue (multiplyData A B m) m) (matrixValue A m*matrixValue B m)
    ((d:ℝ)*(2/(2:ℝ)^m)) (multiplyData_entry_error A B m)
  convert h using 1; ring

end
end AdditiveDichotomyRebuild.BinaryFixedComplexMatrix
