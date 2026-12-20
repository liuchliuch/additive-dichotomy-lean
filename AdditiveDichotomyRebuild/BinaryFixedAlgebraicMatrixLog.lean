import AdditiveDichotomyRebuild.BinaryFixedAlgebraicMatrixLogMachine
import AdditiveDichotomyRebuild.FixedMatrixLogPrecision

/-! Polynomial-time approximation of the genuine principal logarithm of
a fixed algebraic unitary in the half-radius chart. The matrix dimension
determines a fixed program constant; all precision and iteration budgets
are generated internally from the physical input word. -/
namespace AdditiveDichotomyRebuild.BinaryFixedAlgebraicMatrixLog
open ComputationalBitModel CollectiveConservation NativeLocalMatrixLog
open BinaryFixedComplexMatrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {d : ℕ}

def algorithm (U : Matrix (Fin d) (Fin d) ℂ) (hU : AlgebraicMatrix U) : Binary → Binary :=
  output U hU (FixedMatrixLogPrecision.coefficientExponent d)

theorem bitPolyTime_algorithm (U : Matrix (Fin d) (Fin d) ℂ) (hU : AlgebraicMatrix U) :
    BitPolyTime (algorithm U hU) := bitPolyTime_output U hU _

theorem algorithm_correct [NeZero d] (U : Matrix (Fin d) (Fin d) ℂ)
    (hU : AlgebraicMatrix U) (hleft : U.conjTranspose*U = 1)
    (hright : U*U.conjTranspose = 1) (hnear : operatorNorm (U-1) ≤ 1/2) (bits : Binary) :
    ∃ A : Data d, algorithm U hU bits = (matrixCodec d).put A ∧
      operatorNorm (matrixValue A
        (3*bits.length+FixedMatrixLogPrecision.coefficientExponent d+12)-matrixLog U) ≤
          (2:ℝ)^(-(bits.length:ℤ)) := by
  let c := FixedMatrixLogPrecision.coefficientExponent d
  refine ⟨data U hU c bits,output_encoded U hU c bits,?_⟩
  have hs := FixedMatrixLogPrecision.chosen_precision_small d bits.length
  rw [FixedMatrixLogPrecision.δ_eq_zpow] at hs
  have hs' : (d:ℝ)^2*(2:ℝ)^(-((entryClock c bits).length:ℤ)) ≤ 1/2 := by
    simpa only [entryClock_length,FixedMatrixLogPrecision.basePrecision,c] using hs
  have he := data_error_bound U hU hleft hright hnear c bits hs'
  rw [precisionClock_length] at he
  apply he.trans
  have hp := FixedMatrixLogPrecision.chosen_precision_error d bits.length
  simp only [FixedMatrixLogPrecision.δ_eq_zpow,FixedMatrixLogPrecision.terms,
    FixedMatrixLogPrecision.workingPrecision,FixedMatrixLogPrecision.basePrecision] at hp
  have hcount : ((bits.length+4:ℕ):ℝ)+1 = ((bits.length+5:ℕ):ℝ) := by push_cast; ring
  rw [hcount] at hp
  simpa only [entryClock_length,c,show 3*bits.length+c+10+2=3*bits.length+c+12 by omega] using hp

/-- No logarithm oracle or caller-supplied approximation code is used. -/
theorem exists_bitPolyTime_principal_log [NeZero d] (U : Matrix (Fin d) (Fin d) ℂ)
    (hU : AlgebraicMatrix U) (hleft : U.conjTranspose*U = 1)
    (hright : U*U.conjTranspose = 1) (hnear : operatorNorm (U-1) ≤ 1/2) :
    ∃ f : Binary → Binary, BitPolyTime f ∧ ∀ bits,
      ∃ A : Data d, f bits = (matrixCodec d).put A ∧
        operatorNorm (matrixValue A
          (3*bits.length+FixedMatrixLogPrecision.coefficientExponent d+12)-matrixLog U) ≤
            (2:ℝ)^(-(bits.length:ℤ)) :=
  ⟨algorithm U hU,bitPolyTime_algorithm U hU,algorithm_correct U hU hleft hright hnear⟩

end
end AdditiveDichotomyRebuild.BinaryFixedAlgebraicMatrixLog
