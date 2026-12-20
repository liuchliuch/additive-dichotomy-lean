import AdditiveDichotomyRebuild.BinaryNativeFiniteWordNetMachine
import AdditiveDichotomyRebuild.NativeWordCoordinateComputationError

/-! The scaled integer score of the actual comparison machine sandwiches
the Euclidean operator distance. This also applies to arbitrary raw decoded
matrix data, without a norm or unitarity condition. -/
namespace AdditiveDichotomyRebuild.BinaryNativeFiniteWordNet

open BinaryFixedComplexMatrix BinaryComplexFixedPrecision NativeLocalMatrixLog
open NativeFixedMatrixEntryError NativeWordCoordinateComputation
open scoped BigOperators Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false

private theorem abs_fixedValue_sub (a b : ℤ) (m : ℕ) :
    |BinaryDyadicFixedPrecision.fixedValue a m -
      BinaryDyadicFixedPrecision.fixedValue b m| = ((a-b).natAbs : ℝ) / (2:ℝ)^m := by
  have habs : |((a-b : ℤ) : ℝ)| = ((a-b).natAbs : ℝ) := by
    simpa only [Int.cast_natCast,Int.cast_abs] using
      congrArg (fun z : ℤ => (z : ℝ)) (Int.natCast_natAbs (a-b)).symm
  simp only [BinaryDyadicFixedPrecision.fixedValue, ← sub_div, ← Int.cast_sub, abs_div,
    abs_of_pos (show (0:ℝ) < 2^m from by positivity), habs]

theorem matrixL1Data_div_eq {d : ℕ} (A B : Data d) (m : ℕ) :
    (matrixL1Data A B : ℝ) / (2:ℝ)^m =
      ∑ i, ∑ j, (|((matrixValue A m - matrixValue B m) i j).re| +
        |((matrixValue A m - matrixValue B m) i j).im|) := by
  unfold matrixL1Data
  push_cast
  simp only [add_div,Finset.sum_div,Matrix.sub_apply,matrixValue,Complex.sub_re,Complex.sub_im,
    value_re,value_im,abs_fixedValue_sub]
  let f (p : Fin d × Fin d) : ℝ :=
    (((A p.1 p.2).1-(B p.1 p.2).1).natAbs : ℝ) / 2^m +
      (((A p.1 p.2).2-(B p.1 p.2).2).natAbs : ℝ) / 2^m
  change (∑ k : Fin (d*d), f (finProdFinEquiv.symm k)) = ∑ i, ∑ j, f (i,j)
  rw [Equiv.sum_comp, Fintype.sum_prod_type]

theorem matrixL1Data_operatorNorm_le {d : ℕ} (A B : Data d) (m : ℕ) :
    operatorNorm (matrixValue A m - matrixValue B m) ≤
      (matrixL1Data A B : ℝ) / (2:ℝ)^m := by
  rw [matrixL1Data_div_eq]
  apply (operatorNorm_le_entry_sum _).trans
  exact Finset.sum_le_sum (fun _ _ =>
    Finset.sum_le_sum (fun _ _ => Complex.norm_le_abs_re_add_abs_im _))

theorem matrixL1Data_div_le_operatorNorm {d : ℕ} (A B : Data d) (m : ℕ) :
    (matrixL1Data A B : ℝ) / (2:ℝ)^m ≤
      2*(d:ℝ)^2*operatorNorm (matrixValue A m - matrixValue B m) := by
  rw [matrixL1Data_div_eq]
  let D := matrixValue A m - matrixValue B m
  calc
    _ ≤ ∑ _i : Fin d, ∑ _j : Fin d, (operatorNorm D + operatorNorm D) := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      have h := norm_matrix_entry_le D i j
      exact add_le_add ((Complex.abs_re_le_norm _).trans h) ((Complex.abs_im_le_norm _).trans h)
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      ring

end
end AdditiveDichotomyRebuild.BinaryNativeFiniteWordNet
