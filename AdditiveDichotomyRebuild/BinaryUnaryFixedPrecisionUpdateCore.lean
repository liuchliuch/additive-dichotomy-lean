import AdditiveDichotomyRebuild.BinaryComplexFixedPrecisionMachine
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Actual two-coordinate unary updates at shared fixed precision. Each
coordinate uses two rounded complex multiplications and exact signed addition. -/
namespace AdditiveDichotomyRebuild.BinaryUnaryFixedPrecisionUpdate
noncomputable section
open ComputationalBitModel BinaryComplexFixedPrecision
open scoped BigOperators
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

abbrev VectorData := Numerator × Numerator
abbrev MatrixData := VectorData × VectorData

def vectorCodec : Codec VectorData := pairCodec.pair pairCodec
def matrixCodec : Codec MatrixData := vectorCodec.pair vectorCodec

def add (a b : Numerator) : Numerator := (a.1+b.1,a.2+b.2)

def rowUpdate (a : VectorData) (v : VectorData) (m : ℕ) : Numerator :=
  add (multiply a.1 v.1 m) (multiply a.2 v.2 m)

def update (a : MatrixData) (v : VectorData) (m : ℕ) : VectorData :=
  (rowUpdate a.1 v m,rowUpdate a.2 v m)

def vectorValue (v : VectorData) (m : ℕ) : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 ![value v.1 m,value v.2 m]

def matrixValue (a : MatrixData) (m : ℕ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![value a.1.1 m,value a.1.2 m; value a.2.1 m,value a.2.2 m]

def rowValue (a : VectorData) (v : VectorData) (m : ℕ) : ℂ :=
  value a.1 m * value v.1 m + value a.2 m * value v.2 m

theorem value_add (a b : Numerator) (m : ℕ) :
    value (add a b) m = value a m + value b m := by
  simp only [add,value,BinaryDyadicFixedPrecision.fixedValue,Int.cast_add,
    add_div,Complex.ofReal_add]
  ring

theorem rowUpdate_error (a v : VectorData) (m : ℕ) :
    ‖value (rowUpdate a v m) m - rowValue a v m‖ < 4/(2:ℝ)^m := by
  have h₀ := multiply_error a.1 v.1 m
  have h₁ := multiply_error a.2 v.2 m
  rw [rowUpdate,value_add,rowValue]
  have he : value (multiply a.1 v.1 m) m + value (multiply a.2 v.2 m) m -
      (value a.1 m * value v.1 m + value a.2 m * value v.2 m) =
      (value (multiply a.1 v.1 m) m - value a.1 m * value v.1 m) +
      (value (multiply a.2 v.2 m) m - value a.2 m * value v.2 m) := by ring
  rw [he]
  calc
    _ ≤ _ := norm_add_le _ _
    _ < 2/(2:ℝ)^m + 2/(2:ℝ)^m := add_lt_add h₀ h₁
    _ = _ := by ring

theorem rowUpdate_norm_le (a v : VectorData) (m : ℕ) :
    ‖value (rowUpdate a v m) m‖ ≤
      ‖value a.1 m‖ * ‖value v.1 m‖ + ‖value a.2 m‖ * ‖value v.2 m‖ := by
  rw [rowUpdate,value_add]
  exact (norm_add_le _ _).trans (add_le_add (multiply_norm_le a.1 v.1 m)
    (multiply_norm_le a.2 v.2 m))

@[simp] theorem exact_update_zero (a : MatrixData) (v : VectorData) (m : ℕ) :
    Matrix.toEuclideanLin (matrixValue a m) (vectorValue v m) 0 = rowValue a.1 v m := by
  simp [matrixValue,vectorValue,Matrix.toLpLin_apply,rowValue,mul_comm]

@[simp] theorem exact_update_one (a : MatrixData) (v : VectorData) (m : ℕ) :
    Matrix.toEuclideanLin (matrixValue a m) (vectorValue v m) 1 = rowValue a.2 v m := by
  simp [matrixValue,vectorValue,Matrix.toLpLin_apply,rowValue,mul_comm]

theorem euclidean_two_norm_le (z : EuclideanSpace ℂ (Fin 2)) :
    ‖z‖ ≤ ‖z 0‖ + ‖z 1‖ := by
  have hsq := EuclideanSpace.norm_sq_eq z
  rw [Fin.sum_univ_two] at hsq
  nlinarith [norm_nonneg z,norm_nonneg (z 0),norm_nonneg (z 1)]

/-- Error in the genuine Euclidean vector norm, against the exact product
of the represented input matrix and represented input state. -/
theorem update_error (a : MatrixData) (v : VectorData) (m : ℕ) :
    ‖vectorValue (update a v m) m -
      Matrix.toEuclideanLin (matrixValue a m) (vectorValue v m)‖ < 8/(2:ℝ)^m := by
  have h₀ := rowUpdate_error a.1 v m
  have h₁ := rowUpdate_error a.2 v m
  have hn := euclidean_two_norm_le (vectorValue (update a v m) m -
    Matrix.toEuclideanLin (matrixValue a m) (vectorValue v m))
  simp only [PiLp.sub_apply,exact_update_zero,exact_update_one] at hn
  change ‖vectorValue (update a v m) m -
    Matrix.toEuclideanLin (matrixValue a m) (vectorValue v m)‖ ≤
      ‖value (rowUpdate a.1 v m) m - rowValue a.1 v m‖ +
      ‖value (rowUpdate a.2 v m) m - rowValue a.2 v m‖ at hn
  calc
    _ ≤ _ := hn
    _ < 4/(2:ℝ)^m + 4/(2:ℝ)^m := add_lt_add h₀ h₁
    _ = _ := by ring

end
end AdditiveDichotomyRebuild.BinaryUnaryFixedPrecisionUpdate
