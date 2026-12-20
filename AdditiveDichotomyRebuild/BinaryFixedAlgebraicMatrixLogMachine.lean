import AdditiveDichotomyRebuild.BinaryFixedAlgebraicMatrix
import AdditiveDichotomyRebuild.BinaryFixedComplexMatrixLogTaylor
import AdditiveDichotomyRebuild.BinaryProductStateSizeClock

/-! A real finite bit program for a fixed algebraic matrix logarithm.
It evaluates the algebraic entries of U-1, then runs the actual rounded
Taylor machine with physically generated linear precision/count clocks. -/
namespace AdditiveDichotomyRebuild.BinaryFixedAlgebraicMatrixLog
open ComputationalBitModel CollectiveConservation NativeLocalMatrixLog
open BinaryFixedComplexMatrix
open BinaryProductStateSize (repeatFixed bitPolyTime_repeatFixed repeatFixed_length)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {d : ℕ}

theorem algebraic_sub_one (U : Matrix (Fin d) (Fin d) ℂ) (hU : AlgebraicMatrix U) :
    AlgebraicMatrix (U-1) := by
  apply hU.sub
  intro i j
  by_cases hij : i = j
  · subst j
    simpa only [Matrix.one_apply_eq] using (isAlgebraic_one : IsAlgebraic ℚ (1:ℂ))
  · simpa only [Matrix.one_apply_ne hij] using (isAlgebraic_zero : IsAlgebraic ℚ (0:ℂ))

def entryClock (c : ℕ) (bits : Binary) : Binary :=
  repeatFixed 3 bits ++ List.replicate (c+10) true

def precisionClock (c : ℕ) (bits : Binary) : Binary := entryClock c bits ++ [true,true]
def countClock (bits : Binary) : Binary := bits ++ List.replicate 5 true

theorem bitPolyTime_entryClock (c : ℕ) : BitPolyTime (entryClock c) :=
  (bitPolyTime_repeatFixed 3).append (BinaryNaturalDivision.bitPolyTime_const _)

theorem bitPolyTime_precisionClock (c : ℕ) : BitPolyTime (precisionClock c) :=
  (bitPolyTime_entryClock c).append (BinaryNaturalDivision.bitPolyTime_const _)

theorem bitPolyTime_countClock : BitPolyTime countClock :=
  bitPolyTime_id.append (BinaryNaturalDivision.bitPolyTime_const _)

@[simp] theorem entryClock_length (c : ℕ) (bits : Binary) :
    (entryClock c bits).length = 3*bits.length+c+10 := by
  simp only [entryClock,List.length_append,repeatFixed_length,List.length_replicate]
  omega

@[simp] theorem precisionClock_length (c : ℕ) (bits : Binary) :
    (precisionClock c bits).length = 3*bits.length+c+12 := by
  simp only [precisionClock,List.length_append,List.length_cons,List.length_nil,entryClock_length]

@[simp] theorem countClock_length (bits : Binary) : (countClock bits).length = bits.length+5 := by
  simp only [countClock,List.length_append,List.length_replicate]

def output (U : Matrix (Fin d) (Fin d) ℂ) (hU : AlgebraicMatrix U)
    (c : ℕ) (bits : Binary) : Binary :=
  logTaylorOutput d (request (precisionClock c bits) (countClock bits)
    (BinaryFixedAlgebraicMatrix.fixedMatrixOutput (U-1) (algebraic_sub_one U hU)
      (entryClock c bits)))

theorem bitPolyTime_output (U : Matrix (Fin d) (Fin d) ℂ) (hU : AlgebraicMatrix U) (c : ℕ) :
    BitPolyTime (output U hU c) := by
  have hentry := (BinaryFixedAlgebraicMatrix.bitPolyTime_fixedMatrixOutput (U-1)
    (algebraic_sub_one U hU)).comp (bitPolyTime_entryClock c)
  unfold output request
  simpa only [Function.comp_def,BinaryNaturalPower.pack,binaryCodec] using
    (bitPolyTime_logTaylorOutput d).comp
      ((bitPolyTime_precisionClock c).pair (bitPolyTime_countClock.pair hentry))

def data (U : Matrix (Fin d) (Fin d) ℂ) (hU : AlgebraicMatrix U) (c : ℕ) (bits : Binary) : Data d :=
  logTaylorData
    (BinaryFixedAlgebraicMatrix.fixedMatrixData (U-1) (algebraic_sub_one U hU)
      (entryClock c bits).length)
    (precisionClock c bits).length (countClock bits).length

theorem output_encoded (U : Matrix (Fin d) (Fin d) ℂ) (hU : AlgebraicMatrix U)
    (c : ℕ) (bits : Binary) : output U hU c bits = (matrixCodec d).put (data U hU c bits) := by
  rw [output,BinaryFixedAlgebraicMatrix.fixedMatrixOutput_formula,logTaylorOutput_on_encoded]
  rfl

theorem output_decodes (U : Matrix (Fin d) (Fin d) ℂ) (hU : AlgebraicMatrix U)
    (c : ℕ) (bits : Binary) :
    (matrixCodec d).decode (output U hU c bits) = some (data U hU c bits) := by
  rw [output_encoded]
  exact (matrixCodec d).decode_put _

theorem data_error_bound [NeZero d] (U : Matrix (Fin d) (Fin d) ℂ) (hU : AlgebraicMatrix U)
    (hleft : U.conjTranspose*U = 1) (hright : U*U.conjTranspose = 1)
    (hnear : operatorNorm (U-1) ≤ 1/2) (c : ℕ) (bits : Binary)
    (hprecision : (d:ℝ)^2*(2:ℝ)^(-((entryClock c bits).length:ℤ)) ≤ 1/2) :
    operatorNorm (matrixValue (data U hU c bits) (precisionClock c bits).length-matrixLog U) ≤
      (2:ℝ)^(-((bits.length+4:ℕ):ℤ))+((bits.length+5:ℕ):ℝ)*
        ((d:ℝ)^2*(2:ℝ)^(-((entryClock c bits).length:ℤ))+
          2*(d:ℝ)^2/(2:ℝ)^((precisionClock c bits).length)+
            2*(d:ℝ)^3/(2:ℝ)^((precisionClock c bits).length)) := by
  have hclock : (precisionClock c bits).length = (entryClock c bits).length+2 := by
    simp only [precisionClock,List.length_append,List.length_cons,List.length_nil]
  have hentries (i j : Fin d) :
      ‖(U-1) i j-matrixValue
        (BinaryFixedAlgebraicMatrix.fixedMatrixData (U-1) (algebraic_sub_one U hU)
          (entryClock c bits).length) (precisionClock c bits).length i j‖ ≤
        (2:ℝ)^(-((entryClock c bits).length:ℤ)) := by
    rw [norm_sub_rev,hclock]
    exact BinaryFixedAlgebraicMatrix.fixedMatrixData_entry_error (U-1)
      (algebraic_sub_one U hU) (entryClock c bits) i j
  have h := logTaylorData_approximates_matrixLog U
    (BinaryFixedAlgebraicMatrix.fixedMatrixData (U-1) (algebraic_sub_one U hU)
      (entryClock c bits).length) (precisionClock c bits).length (bits.length+4)
        hleft hright hnear ((2:ℝ)^(-((entryClock c bits).length:ℤ))) hentries hprecision
  simpa only [data,countClock_length,show bits.length+4+1=bits.length+5 by omega] using h

end
end AdditiveDichotomyRebuild.BinaryFixedAlgebraicMatrixLog
