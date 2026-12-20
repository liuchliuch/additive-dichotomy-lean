import AdditiveDichotomyRebuild.BinaryFixedComplexMatrixCodec
import AdditiveDichotomyRebuild.BinaryAlgebraicComplexFixedPrecision
import AdditiveDichotomyRebuild.NativeFixedMatrixEntryError

/-! Actual common-precision approximation machines for a fixed algebraic
matrix. The original matrix selects the finite root codes internally; the
only varying input is the physical precision word. Every output is the
literal fixed-dimension signed-pair matrix codec. -/
namespace AdditiveDichotomyRebuild.BinaryFixedAlgebraicMatrix
open ComputationalBitModel CollectiveConservation
open BinaryFixedComplexMatrix BinaryComplexFixedPrecision
open BinaryAlgebraicComplexFixedPrecision
open NativeFixedMatrixEntryError NativeLocalMatrixLog
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {d : ℕ}

/-- Interpret the literal common-exponent signed integer matrix. -/
def matrixValue (A : Data d) (precision : ℕ) : Matrix (Fin d) (Fin d) ℂ :=
  fun i j => value (A i j) precision

/-- The finite numeric data are obtained from the actual algebraic entries,
using the already constructed algebraic-number bit machines. -/
def fixedMatrixData (U : Matrix (Fin d) (Fin d) ℂ) (hU : AlgebraicMatrix U)
    (precision : ℕ) : Data d :=
  fun i j => commonNumerator (U i j) (hU i j) precision

def fixedMatrixOutput (U : Matrix (Fin d) (Fin d) ℂ) (hU : AlgebraicMatrix U) :
    Binary → Binary :=
  matrixAssemble d (fun i j => pairOutput (U i j) (hU i j))

/-- Includes every actual algebraic approximation, signed encoding and
matrix concatenation cost on all raw precision words. -/
theorem bitPolyTime_fixedMatrixOutput (U : Matrix (Fin d) (Fin d) ℂ)
    (hU : AlgebraicMatrix U) : BitPolyTime (fixedMatrixOutput U hU) :=
  bitPolyTime_matrixAssemble d _ (fun i j => bitPolyTime_pairOutput (U i j) (hU i j))

theorem fixedMatrixOutput_formula (U : Matrix (Fin d) (Fin d) ℂ)
    (hU : AlgebraicMatrix U) (clock : Binary) :
    fixedMatrixOutput U hU clock =
      (matrixCodec d).put (fixedMatrixData U hU clock.length) :=
  matrixAssemble_formula d _ clock _ (fun i j => pairOutput_formula (U i j) (hU i j) clock)

theorem fixedMatrixOutput_decode (U : Matrix (Fin d) (Fin d) ℂ)
    (hU : AlgebraicMatrix U) (clock : Binary) :
    (matrixCodec d).decode (fixedMatrixOutput U hU clock) =
      some (fixedMatrixData U hU clock.length) := by
  rw [fixedMatrixOutput_formula]
  exact (matrixCodec d).decode_put _

theorem fixedMatrixOutput_raw (U : Matrix (Fin d) (Fin d) ℂ)
    (hU : AlgebraicMatrix U) (clock : Binary) :
    rawMatrix d (fixedMatrixOutput U hU clock) = fixedMatrixData U hU clock.length := by
  rw [fixedMatrixOutput_formula,rawMatrix_put]

theorem fixedMatrixData_entry_error (U : Matrix (Fin d) (Fin d) ℂ)
    (hU : AlgebraicMatrix U) (clock : Binary) (i j : Fin d) :
    ‖matrixValue (fixedMatrixData U hU clock.length) (clock.length + 2) i j - U i j‖ ≤
      (2 : ℝ)^(-(clock.length : ℤ)) :=
  commonNumerator_error (U i j) (hU i j) clock

/-- The error is measured in the genuine Euclidean operator norm. -/
theorem fixedMatrixData_operator_error (U : Matrix (Fin d) (Fin d) ℂ)
    (hU : AlgebraicMatrix U) (clock : Binary) :
    operatorNorm (matrixValue (fixedMatrixData U hU clock.length) (clock.length + 2) - U) ≤
      (d : ℝ)^2 * (2 : ℝ)^(-(clock.length : ℤ)) :=
  operatorNorm_sub_le_of_fin_entries d _ U _ (fixedMatrixData_entry_error U hU clock)

/-- Direct decoder-facing numerical semantics of the actual output word. -/
theorem fixedMatrixOutput_operator_error (U : Matrix (Fin d) (Fin d) ℂ)
    (hU : AlgebraicMatrix U) (clock : Binary) :
    operatorNorm
      (matrixValue (rawMatrix d (fixedMatrixOutput U hU clock)) (clock.length + 2) - U) ≤
      (d : ℝ)^2 * (2 : ℝ)^(-(clock.length : ℤ)) := by
  rw [fixedMatrixOutput_raw]
  exact fixedMatrixData_operator_error U hU clock

theorem exists_bitPolyTime_fixed_matrix (U : Matrix (Fin d) (Fin d) ℂ)
    (hU : AlgebraicMatrix U) :
    ∃ f : Binary → Binary, BitPolyTime f ∧ ∀ clock,
      ∃ A : Data d, f clock = (matrixCodec d).put A ∧
        operatorNorm (matrixValue A (clock.length + 2) - U) ≤
          (d : ℝ)^2 * (2 : ℝ)^(-(clock.length : ℤ)) :=
  ⟨fixedMatrixOutput U hU,bitPolyTime_fixedMatrixOutput U hU,fun clock =>
    ⟨fixedMatrixData U hU clock.length,fixedMatrixOutput_formula U hU clock,
      fixedMatrixData_operator_error U hU clock⟩⟩

end
end AdditiveDichotomyRebuild.BinaryFixedAlgebraicMatrix
