import AdditiveDichotomyRebuild.NativeWordLogComputation
import AdditiveDichotomyRebuild.BinaryProductStateSizeClock

/-! Literal shared-exponent data printed by the native-word logarithm
program. Every word on the same fixed width uses the same physical
precision clock, so actual matrix operations can compose these outputs. -/
namespace AdditiveDichotomyRebuild.NativeWordLogComputation
open GateSemantics ComputationalBitModel PositiveWordSubstitution NativeLocalMatrixLog
open BinaryFixedComplexMatrix BinaryFiniteAlgebraicMatrixLog
open BinaryProductStateSize (repeatFixed bitPolyTime_repeatFixed repeatFixed_length)
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

def wordPrecisionClock (n : ℕ) (bits : Binary) : Binary :=
  repeatFixed 3 bits ++
    List.replicate (FixedMatrixLogPrecision.coefficientExponent (Fintype.card (Bits n))+12) true

theorem bitPolyTime_wordPrecisionClock (n : ℕ) : BitPolyTime (wordPrecisionClock n) :=
  (bitPolyTime_repeatFixed 3).append (BinaryNaturalDivision.bitPolyTime_const _)

@[simp] theorem wordPrecisionClock_length (n : ℕ) (bits : Binary) :
    (wordPrecisionClock n bits).length =
      3*bits.length+FixedMatrixLogPrecision.coefficientExponent (Fintype.card (Bits n))+12 := by
  simp only [wordPrecisionClock,List.length_append,repeatFixed_length,List.length_replicate]
  omega

def wordLogData {G : GateLibrary} {n : ℕ} (w : SignedWord G n) (bits : Binary) :
    Data (Fintype.card (Bits n)) := rawMatrix _ (wordLogAlgorithm w bits)

theorem wordLogData_correct {G : GateLibrary} {n : ℕ} (w : SignedWord G n)
    (hnear : operatorNorm (evaluateSigned w-1) ≤ 1/2) (bits : Binary) :
    wordLogAlgorithm w bits = (matrixCodec (Fintype.card (Bits n))).put (wordLogData w bits) ∧
      operatorNorm (unindexedValue (Bits n) (wordLogData w bits) (wordPrecisionClock n bits).length-
        matrixLog (evaluateSigned w)) ≤ (2:ℝ)^(-(bits.length:ℤ)) := by
  obtain ⟨A,hA,herror⟩ := wordLogAlgorithm_correct w hnear bits
  have hd : wordLogData w bits = A := by rw [wordLogData,hA,rawMatrix_put]
  rw [hd]
  exact ⟨hA,by simpa only [wordPrecisionClock_length] using herror⟩

def indexedWordLog {G : GateLibrary} {n : ℕ} (w : SignedWord G n) :
    Matrix (Fin (Fintype.card (Bits n))) (Fin (Fintype.card (Bits n))) ℂ :=
  indexedMatrix (matrixLog (evaluateSigned w))

theorem wordLogData_indexed_error {G : GateLibrary} {n : ℕ} (w : SignedWord G n)
    (hnear : operatorNorm (evaluateSigned w-1) ≤ 1/2) (bits : Binary) :
    operatorNorm (matrixValue (wordLogData w bits) (wordPrecisionClock n bits).length-indexedWordLog w) ≤
      (2:ℝ)^(-(bits.length:ℤ)) := by
  have h := (wordLogData_correct w hnear bits).2
  have he : indexEquiv (Bits n)
      (unindexedValue (Bits n) (wordLogData w bits) (wordPrecisionClock n bits).length-
        matrixLog (evaluateSigned w)) =
      matrixValue (wordLogData w bits) (wordPrecisionClock n bits).length-indexedWordLog w := by
    rw [map_sub,indexEquiv_unindexedValue]
    rfl
  change ‖matrixValue (wordLogData w bits) (wordPrecisionClock n bits).length-indexedWordLog w‖ ≤ _
  rw [← he,StarAlgEquiv.norm_map (indexEquiv (Bits n))]
  exact h

theorem indexedWordLog_norm_le {G : GateLibrary} {n : ℕ} (w : SignedWord G n)
    (hnear : operatorNorm (evaluateSigned w-1) ≤ 1/2) :
    ‖indexedWordLog w‖ ≤ 3/4 := by
  have hu := evaluateSigned_isUnitary w
  have hb := (matrix_local_log_chart (evaluateSigned w) hu.1 hu.2 hnear).2.2.1
  have hn : ‖indexedWordLog w‖ = operatorNorm (matrixLog (evaluateSigned w)) :=
    StarAlgEquiv.norm_map (indexEquiv (Bits n)) _
  rw [hn]
  linarith

end
end AdditiveDichotomyRebuild.NativeWordLogComputation
