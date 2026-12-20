import AdditiveDichotomyRebuild.BinaryAlgebraicComplexFixedPrecisionCoordinates
import AdditiveDichotomyRebuild.BinaryUnaryFixedPrecisionUpdate
import AdditiveDichotomyRebuild.GateSemantics
import Mathlib.Analysis.CStarAlgebra.Matrix

namespace AdditiveDichotomyRebuild.BinaryAlgebraicUnaryUpdate
noncomputable section
open GateSemantics ComputationalBitModel BinaryAlgebraicComplexFixedPrecision
open BinaryComplexFixedPrecision BinaryUnaryFixedPrecisionUpdate
open scoped BigOperators
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

def delta (m : ℕ) : ℝ := 1/(2:ℝ)^m

theorem delta_pos (m : ℕ) : 0 < delta m := by unfold delta; positivity

def matrixNumerators (V : UnaryFrame) (ha : ∀ b c, IsAlgebraic ℚ (V.matrix b c))
    (m : ℕ) : MatrixData :=
  ((commonNumerator (V.matrix 0 0) (ha 0 0) m,
    commonNumerator (V.matrix 0 1) (ha 0 1) m),
   (commonNumerator (V.matrix 1 0) (ha 1 0) m,
    commonNumerator (V.matrix 1 1) (ha 1 1) m))

theorem matrixNumerators_entry_error (V : UnaryFrame)
    (ha : ∀ b c, IsAlgebraic ℚ (V.matrix b c)) (m : ℕ) (i j : Bit) :
    ‖matrixValue (matrixNumerators V ha m) (m+2) i j - V.matrix i j‖ ≤ delta m := by
  have h (b c : Bit) := commonNumerator_error (V.matrix b c) (ha b c) (List.replicate m false)
  simp only [List.length_replicate,zpow_neg,zpow_natCast,← one_div] at h
  fin_cases i <;> fin_cases j <;>
    simpa [matrixValue,matrixNumerators,delta] using h _ _

/-- A bound in the genuine Hilbert operator norm, not an entrywise matrix norm. -/
theorem unary_operator_norm_le_of_entries (A : UnaryMatrix) (ε : ℝ) (hε : 0 ≤ ε)
    (hA : ∀ i j, ‖A i j‖ ≤ ε) : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ ≤ 4*ε := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  have hrow (i : Bit) : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A x i‖ ≤ (2*ε)*‖x‖ := by
    have he : Matrix.toEuclideanCLM (𝕜 := ℂ) A x i = A i 0*x 0 + A i 1*x 1 := by
      change (A.mulVec x.ofLp) i = _
      simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two]
    rw [he]
    calc
      _ ≤ ‖A i 0*x 0‖ + ‖A i 1*x 1‖ := norm_add_le _ _
      _ = ‖A i 0‖*‖x 0‖ + ‖A i 1‖*‖x 1‖ := by rw [norm_mul,norm_mul]
      _ ≤ ε*‖x‖ + ε*‖x‖ := add_le_add
        (mul_le_mul (hA i 0) (PiLp.norm_apply_le x 0) (norm_nonneg _) hε)
        (mul_le_mul (hA i 1) (PiLp.norm_apply_le x 1) (norm_nonneg _) hε)
      _ = _ := by ring
  calc
    _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A x 0‖ +
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A x 1‖ := euclidean_two_norm_le _
    _ ≤ (2*ε)*‖x‖ + (2*ε)*‖x‖ := add_le_add (hrow 0) (hrow 1)
    _ = _ := by ring

theorem matrixNumerators_operator_error (V : UnaryFrame)
    (ha : ∀ b c, IsAlgebraic ℚ (V.matrix b c)) (m : ℕ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ)
      (matrixValue (matrixNumerators V ha m) (m+2) - V.matrix)‖ ≤ 4*delta m := by
  apply unary_operator_norm_le_of_entries _ _ (delta_pos m).le
  exact matrixNumerators_entry_error V ha m

theorem matrixNumerators_action_error (V : UnaryFrame)
    (ha : ∀ b c, IsAlgebraic ℚ (V.matrix b c)) (m : ℕ)
    (x : EuclideanSpace ℂ Bit) :
    ‖Matrix.toEuclideanLin (matrixValue (matrixNumerators V ha m) (m+2)) x -
      Matrix.toEuclideanLin V.matrix x‖ ≤ (4*delta m)*‖x‖ := by
  have h := (Matrix.toEuclideanCLM (𝕜 := ℂ)
    (matrixValue (matrixNumerators V ha m) (m+2) - V.matrix)).le_opNorm x
  have hn := mul_le_mul_of_nonneg_right (matrixNumerators_operator_error V ha m) (norm_nonneg x)
  have he : Matrix.toEuclideanCLM (𝕜 := ℂ)
      (matrixValue (matrixNumerators V ha m) (m+2) - V.matrix) x =
      Matrix.toEuclideanLin (matrixValue (matrixNumerators V ha m) (m+2)) x -
        Matrix.toEuclideanLin V.matrix x := by
    rw [map_sub]
    rfl
  rw [he] at h
  exact h.trans hn

/-- The actual integer update applied to the internally generated matrix table. -/
def updatedNumerators (V : UnaryFrame) (ha : ∀ b c, IsAlgebraic ℚ (V.matrix b c))
    (m : ℕ) (v : VectorData) : VectorData := update (matrixNumerators V ha m) v (m+2)

theorem updatedNumerators_error (V : UnaryFrame)
    (ha : ∀ b c, IsAlgebraic ℚ (V.matrix b c)) (m : ℕ) (v : VectorData) :
    ‖vectorValue (updatedNumerators V ha m v) (m+2) -
      Matrix.toEuclideanLin V.matrix (vectorValue v (m+2))‖ ≤
        8/(2:ℝ)^(m+2) + (4*delta m)*‖vectorValue v (m+2)‖ := by
  have hr := (update_error (matrixNumerators V ha m) v (m+2)).le
  have hm := matrixNumerators_action_error V ha m (vectorValue v (m+2))
  have ht := norm_sub_le_norm_sub_add_norm_sub (vectorValue (updatedNumerators V ha m v) (m+2))
    (Matrix.toEuclideanLin (matrixValue (matrixNumerators V ha m) (m+2)) (vectorValue v (m+2)))
    (Matrix.toEuclideanLin V.matrix (vectorValue v (m+2)))
  exact ht.trans (add_le_add hr hm)

theorem updatedNumerators_error_coarse (V : UnaryFrame)
    (ha : ∀ b c, IsAlgebraic ℚ (V.matrix b c)) (m : ℕ) (v : VectorData) :
    ‖vectorValue (updatedNumerators V ha m v) (m+2) -
      Matrix.toEuclideanLin V.matrix (vectorValue v (m+2))‖ ≤
        (4*delta m)*(‖vectorValue v (m+2)‖+1) := by
  have he : 8/(2:ℝ)^(m+2) = 2*delta m := by
    rw [pow_add]
    norm_num [delta]
    ring
  have h := updatedNumerators_error V ha m v
  rw [he] at h
  nlinarith [delta_pos m]

end
end AdditiveDichotomyRebuild.BinaryAlgebraicUnaryUpdate
