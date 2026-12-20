import AdditiveDichotomyRebuild.NativeWordLogNumerators
import AdditiveDichotomyRebuild.NativeWordBracketCoordinatesBasis
import AdditiveDichotomyRebuild.NativeWordBracketComputationError

/-! Actual numerical brackets of the principal logarithms of two original
fixed signed words. Three physical guard bits select sufficient precision;
the two log programs share an actual precision clock before composition
with the rounded matrix commutator. -/
namespace AdditiveDichotomyRebuild.NativeWordBracketComputation
open GateSemantics ComputationalBitModel PositiveWordSubstitution NativeLocalMatrixLog
open BinaryFixedComplexMatrix BinaryFiniteAlgebraicMatrixLog NativeWordLogComputation
open NativeWordBracketCoordinates FixedMatrixLogPrecision
open BinaryNaturalPower (pack)
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

def boostedInput (bits : Binary) : Binary := bits++[true,true,true]

theorem bitPolyTime_boostedInput : BitPolyTime boostedInput :=
  BinarySuffixMachine.bitPolyTime_append_fixed _

@[simp] theorem boostedInput_length (bits : Binary) : (boostedInput bits).length=bits.length+3 := by
  simp [boostedInput]

def bracketPrecisionClock (n : ℕ) (bits : Binary) : Binary := wordPrecisionClock n (boostedInput bits)

theorem bitPolyTime_bracketPrecisionClock (n : ℕ) : BitPolyTime (bracketPrecisionClock n) :=
  (bitPolyTime_wordPrecisionClock n).comp bitPolyTime_boostedInput

@[simp] theorem bracketPrecisionClock_length (n : ℕ) (bits : Binary) :
    (bracketPrecisionClock n bits).length =
      3*(bits.length+3)+coefficientExponent (Fintype.card (Bits n))+12 := by
  simp only [bracketPrecisionClock,wordPrecisionClock_length,boostedInput_length]

def wordBracketData {G : GateLibrary} {n : ℕ} (u v : SignedWord G n) (bits : Binary) :
    Data (Fintype.card (Bits n)) :=
  commutatorData (wordLogData u (boostedInput bits)) (wordLogData v (boostedInput bits))
    (bracketPrecisionClock n bits).length

def wordBracketAlgorithm {G : GateLibrary} {n : ℕ} (u v : SignedWord G n) (bits : Binary) : Binary :=
  commutatorOutput (Fintype.card (Bits n)) (request (bracketPrecisionClock n bits)
    (wordLogAlgorithm u (boostedInput bits)) (wordLogAlgorithm v (boostedInput bits)))

theorem bitPolyTime_wordBracketAlgorithm {G : GateLibrary} {n : ℕ} (u v : SignedWord G n) :
    BitPolyTime (wordBracketAlgorithm u v) := by
  have hu := (bitPolyTime_wordLogAlgorithm u).comp bitPolyTime_boostedInput
  have hv := (bitPolyTime_wordLogAlgorithm v).comp bitPolyTime_boostedInput
  have hi : BitPolyTime (fun bits => request (bracketPrecisionClock n bits)
      (wordLogAlgorithm u (boostedInput bits)) (wordLogAlgorithm v (boostedInput bits))) := by
    simpa only [request,pack,binaryCodec,Function.comp_def] using
      (bitPolyTime_bracketPrecisionClock n).pair (hu.pair hv)
  exact (bitPolyTime_commutatorOutput _).comp hi

theorem wordBracketAlgorithm_encoded {G : GateLibrary} {n : ℕ} (u v : SignedWord G n)
    (hu : operatorNorm (evaluateSigned u-1) ≤ 1/2)
    (hv : operatorNorm (evaluateSigned v-1) ≤ 1/2) (bits : Binary) :
    wordBracketAlgorithm u v bits = (matrixCodec (Fintype.card (Bits n))).put (wordBracketData u v bits) := by
  rw [wordBracketAlgorithm,(wordLogData_correct u hu (boostedInput bits)).1,
    (wordLogData_correct v hv (boostedInput bits)).1,commutatorOutput_on_encoded]
  rfl

theorem indexed_wordLogBracket {G : GateLibrary} {n : ℕ} (u v : SignedWord G n) :
    indexedMatrix (wordLogBracket u v) =
      indexedWordLog u*indexedWordLog v-indexedWordLog v*indexedWordLog u := by
  simp only [wordLogBracket,indexedWordLog,indexedMatrix,map_sub,map_mul]

theorem wordBracketData_indexed_error {G : GateLibrary} {n : ℕ} (u v : SignedWord G n)
    (hu : operatorNorm (evaluateSigned u-1) ≤ 1/2)
    (hv : operatorNorm (evaluateSigned v-1) ≤ 1/2) (bits : Binary) :
    operatorNorm (matrixValue (wordBracketData u v bits) (bracketPrecisionClock n bits).length-
      indexedMatrix (wordLogBracket u v)) ≤ (2:ℝ)^(-(bits.length:ℤ)) := by
  let A := wordLogData u (boostedInput bits)
  let B := wordLogData v (boostedInput bits)
  let m := (bracketPrecisionClock n bits).length
  have hAe : ‖matrixValue A m-indexedWordLog u‖ ≤ δ (bits.length+3) := by
    have h := wordLogData_indexed_error u hu (boostedInput bits)
    rw [← δ_eq_zpow,boostedInput_length] at h
    exact h
  have hBe : ‖matrixValue B m-indexedWordLog v‖ ≤ δ (bits.length+3) := by
    have h := wordLogData_indexed_error v hv (boostedInput bits)
    rw [← δ_eq_zpow,boostedInput_length] at h
    exact h
  have hX := indexedWordLog_norm_le u hu
  have hY := indexedWordLog_norm_le v hv
  have hsmall := boosted_error_small bits.length
  have hA : ‖matrixValue A m‖ ≤ 1 := by
    have h := norm_add_le (matrixValue A m-indexedWordLog u) (indexedWordLog u)
    rw [sub_add_cancel] at h
    linarith
  have hB : ‖matrixValue B m‖ ≤ 1 := by
    have h := norm_add_le (matrixValue B m-indexedWordLog v) (indexedWordLog v)
    rw [sub_add_cancel] at h
    linarith
  have hp := commutator_perturbation (matrixValue A m) (matrixValue B m)
    (indexedWordLog u) (indexedWordLog v) (δ (bits.length+3)) hA hB
    (hX.trans (by norm_num)) (hY.trans (by norm_num)) hAe hBe
  have hr := commutatorData_operator_error A B m
  change ‖matrixValue (commutatorData A B m) m-
    (matrixValue A m*matrixValue B m-matrixValue B m*matrixValue A m)‖ ≤ _ at hr
  have ht : ‖matrixValue (commutatorData A B m) m-indexedMatrix (wordLogBracket u v)‖ ≤
      4*δ (bits.length+3)+4*(Fintype.card (Bits n):ℝ)^3/(2:ℝ)^m := by
    rw [indexed_wordLogBracket]
    apply (norm_sub_le_norm_sub_add_norm_sub _
      (matrixValue A m*matrixValue B m-matrixValue B m*matrixValue A m) _).trans
    have hh := add_le_add hr hp
    convert hh using 1
    ring
  rw [← δ_eq_zpow]
  change ‖matrixValue (commutatorData A B m) m-indexedMatrix (wordLogBracket u v)‖ ≤ δ bits.length
  apply ht.trans
  simpa only [m,bracketPrecisionClock_length] using
    bracket_precision_error (Fintype.card (Bits n)) bits.length

/-- The actual returned integer data approximate the original bracket used
by the native-word basis, with no change of source matrix or logarithm. -/
theorem wordBracketAlgorithm_correct {G : GateLibrary} {n : ℕ} (u v : SignedWord G n)
    (hu : operatorNorm (evaluateSigned u-1) ≤ 1/2)
    (hv : operatorNorm (evaluateSigned v-1) ≤ 1/2) (bits : Binary) :
    wordBracketAlgorithm u v bits = (matrixCodec (Fintype.card (Bits n))).put (wordBracketData u v bits) ∧
      operatorNorm (unindexedValue (Bits n) (wordBracketData u v bits) (bracketPrecisionClock n bits).length-
        wordLogBracket u v) ≤ (2:ℝ)^(-(bits.length:ℤ)) := by
  refine ⟨wordBracketAlgorithm_encoded u v hu hv bits,?_⟩
  have h := wordBracketData_indexed_error u v hu hv bits
  have he : indexEquiv (Bits n)
      (unindexedValue (Bits n) (wordBracketData u v bits) (bracketPrecisionClock n bits).length-
        wordLogBracket u v) =
      matrixValue (wordBracketData u v bits) (bracketPrecisionClock n bits).length-
        indexedMatrix (wordLogBracket u v) := by
    rw [map_sub,indexEquiv_unindexedValue]
    rfl
  have hn := StarAlgEquiv.norm_map (indexEquiv (Bits n))
    (unindexedValue (Bits n) (wordBracketData u v bits) (bracketPrecisionClock n bits).length-wordLogBracket u v)
  rw [he] at hn
  change ‖unindexedValue (Bits n) (wordBracketData u v bits) (bracketPrecisionClock n bits).length-
    wordLogBracket u v‖ ≤ _
  rw [← hn]
  exact h

end
end AdditiveDichotomyRebuild.NativeWordBracketComputation
