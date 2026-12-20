import AdditiveDichotomyRebuild.BinaryNativeWordFlow
import AdditiveDichotomyRebuild.NativePerfectCorrectionTimes

/-! Actual finite precision correction factors for an original native-word
bracket basis. The robustness statements compare with the exact coefficient
of a tangent matrix even when its numerical input represents only an
approximation to that matrix. -/
namespace AdditiveDichotomyRebuild.NativePerfectCorrectionFactors
open GateSemantics ComputationalBitModel PositiveWordSubstitution NativeLocalMatrixLog
open NativeEffectiveWordBracketPreprocessing NativeWordCoordinateComputation
open NativePerfectCorrectionTimes BinaryNativeWordFlow
open NativeWordBracketCoordinates
open BinaryFixedComplexMatrix BinaryFiniteAlgebraicMatrixLog
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)
open BinaryNaturalDivision (bitPolyTime_const)
open BinaryDyadicFixedPrecision (fixedValue)
open FixedMatrixLogPrecision (δ)
open PerfectCommutatorCorrection (signedRoot abs_signedRoot)
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {G : GateLibrary} {n : ℕ} {H : Submonoid (QubitMatrix n)}
  {hclosed : IsClosed (H : Set (QubitMatrix n))}

def factorClock (n : ℕ) (bits : Binary) : Binary :=
  flowClock n (accuracyClock bits)

theorem bitPolyTime_factorClock (n : ℕ) : BitPolyTime (factorClock n) :=
  (bitPolyTime_flowClock n).comp bitPolyTime_accuracyClock

/-- The exponent of the matrix output depends only on accuracy. -/
theorem factorClock_length (n : ℕ) (bits : Binary) :
    (factorClock n bits).length =
      12*(accuracyClock bits).length+3*flowGuard (dimension n)+
        FixedMatrixLogPrecision.coefficientExponent (dimension n)+60 := by
  simp only [factorClock,flowClock,NativeWordLogComputation.wordPrecisionClock_length,
    guardClock_length,dimension]
  omega

def coefficientClock (n : ℕ) (bits : Binary) : Binary :=
  guardClock (dimension n) (accuracyClock bits)

theorem bitPolyTime_coefficientClock (n : ℕ) : BitPolyTime (coefficientClock n) :=
  (bitPolyTime_guardClock (dimension n)).comp bitPolyTime_accuracyClock

def timeInput (n : ℕ) (bits : Binary) : Binary :=
  NativeWordCoordinateComputation.request
    (coefficientClock n bits ++ [true,true]) (inputClock bits) (inputWord bits)

theorem bitPolyTime_timeInput (n : ℕ) : BitPolyTime (timeInput n) := by
  unfold timeInput
  simpa only [NativeWordCoordinateComputation.request,pack,binaryCodec] using
    ((bitPolyTime_coefficientClock n).append (bitPolyTime_const _)).pair
      (bitPolyTime_inputClock.pair bitPolyTime_inputWord)

theorem timeInput_length (n : ℕ) (bits : Binary) :
    (accuracyClock (timeInput n bits)).length = (coefficientClock n bits).length+2 := by
  simp only [timeInput,NativeWordCoordinateComputation.request,accuracyClock,firstPayload_pack,
    List.length_append,List.length_cons,List.length_nil]

theorem coefficientSource_timeInput (p : Preprocessing G n H hclosed)
    (i : Fin p.size) (bits : Binary) :
    coefficientSource p i (timeInput n bits) = coefficientSource p i bits := by
  simp only [coefficientSource,originalX,timeInput,NativeWordCoordinateComputation.request,
    inputClock,inputWord,firstPayload_pack,secondPayload_pack]

theorem coefficientSource_error_bound (p : Preprocessing G n H hclosed)
    (i : Fin p.size) (bits : Binary) (X : QubitMatrix n) :
    let E := fun k => wordLogBracket (p.left k) (p.right k)
    |coefficientSource p i bits-gramCoordinate E X i| ≤ gramCoordinateBound E *
      operatorNorm (originalX (n := n) bits-X) := by
  let E := fun k => wordLogBracket (p.left k) (p.right k)
  change |gramCoordinate E (originalX (n := n) bits) i-gramCoordinate E X i| ≤ _
  have h := gramCoordinate_bound E (originalX (n := n) bits-X) i
  rw [← gramCoordinateLinear_apply, map_sub, gramCoordinateLinear_apply,
    gramCoordinateLinear_apply] at h
  exact h

def factorRequest (n : ℕ) (timeExponent numerator : Binary → Binary)
    (bits : Binary) : Binary :=
  flowRequest (accuracyClock bits) (timeExponent (timeInput n bits)) (numerator (timeInput n bits))

theorem bitPolyTime_factorRequest (n : ℕ) {timeExponent numerator : Binary → Binary}
    (he : BitPolyTime timeExponent) (hm : BitPolyTime numerator) :
    BitPolyTime (factorRequest n timeExponent numerator) := by
  unfold factorRequest flowRequest
  simpa only [pack,binaryCodec,Function.comp_def] using bitPolyTime_accuracyClock.pair
    ((he.comp (bitPolyTime_timeInput n)).pair (hm.comp (bitPolyTime_timeInput n)))

def leftFactorProgram (p : Preprocessing G n H hclosed) (i : Fin p.size) : Binary → Binary :=
  flowOutput (p.left i) ∘ factorRequest n (timeExponentClock p) (positiveNumeratorProgram p i)

def rightFactorProgram (p : Preprocessing G n H hclosed) (i : Fin p.size) : Binary → Binary :=
  flowOutput (p.right i) ∘ factorRequest n (timeExponentClock p) (signedNumeratorProgram p i)

theorem bitPolyTime_leftFactorProgram (p : Preprocessing G n H hclosed) (i : Fin p.size) :
    BitPolyTime (leftFactorProgram p i) :=
  (bitPolyTime_flowOutput (p.left i)).comp (bitPolyTime_factorRequest n
    (bitPolyTime_timeExponentClock p) (bitPolyTime_positiveNumeratorProgram p i))

theorem bitPolyTime_rightFactorProgram (p : Preprocessing G n H hclosed) (i : Fin p.size) :
    BitPolyTime (rightFactorProgram p i) :=
  (bitPolyTime_flowOutput (p.right i)).comp (bitPolyTime_factorRequest n
    (bitPolyTime_timeExponentClock p) (bitPolyTime_signedNumeratorProgram p i))

theorem leftFactorProgram_correct_of_coefficient_error (p : Preprocessing G n H hclosed)
    (i : Fin p.size) (bits : Binary) (c : ℝ) (hc : |c| ≤ 1)
    (hinput : |coefficientSource p i bits-c| ≤ δ (2*(coefficientClock n bits).length+4)) :
    ∃ A : Data (dimension n),
      leftFactorProgram p i bits = (matrixCodec (dimension n)).put A ∧
      operatorNorm (unindexedValue (Bits n) A (factorClock n bits).length -
        NormedSpace.exp (Real.sqrt |c| • matrixLog (evaluateSigned (p.left i)))) ≤
        δ (accuracyClock bits).length := by
  let input := timeInput n bits
  let z := dyadicNumerator (positiveTime p i input)
  let b := (coefficientClock n bits).length
  have hq := positiveNumerator_error p i input
  rw [timeInput_length,coefficientSource_timeInput] at hq
  have hs := factor_times_source_error _ _ _ _ _ hinput hq
  have htime : abs (fixedValue z (timeExponentClock p input).length-Real.sqrt (abs c)) ≤ δ b := by
    apply hs.trans
    have hsqrt : 0 ≤ Real.sqrt (δ (2*b+4)) := Real.sqrt_nonneg _
    have hb := time_error_budget b
    linarith
  have htimeAbs : abs (Real.sqrt (abs c)) ≤ 1 := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_one.mpr hc
  simpa only [leftFactorProgram,Function.comp_apply,factorRequest,positiveNumeratorProgram_formula,
    factorClock,input,z] using flowOutput_correct (p.left i) (p.left_near i)
      (accuracyClock bits) (timeExponentClock p input) z (Real.sqrt |c|) htimeAbs htime

theorem rightFactorProgram_correct_of_coefficient_error (p : Preprocessing G n H hclosed)
    (i : Fin p.size) (bits : Binary) (c : ℝ) (hc : |c| ≤ 1)
    (hinput : |coefficientSource p i bits-c| ≤ δ (2*(coefficientClock n bits).length+4)) :
    ∃ A : Data (dimension n),
      rightFactorProgram p i bits = (matrixCodec (dimension n)).put A ∧
      operatorNorm (unindexedValue (Bits n) A (factorClock n bits).length -
        NormedSpace.exp (signedRoot c • matrixLog (evaluateSigned (p.right i)))) ≤
        δ (accuracyClock bits).length := by
  let input := timeInput n bits
  let z := dyadicNumerator (signedTime p i input)
  let b := (coefficientClock n bits).length
  have hq := signedNumerator_error p i input
  rw [timeInput_length,coefficientSource_timeInput] at hq
  have hs := signed_factor_time_source_error _ _ _ _ _ hinput hq
  have htime : |fixedValue z (timeExponentClock p input).length-signedRoot c| ≤ δ b :=
    hs.trans (time_error_budget b)
  have htimeAbs : |signedRoot c| ≤ 1 := by
    rw [abs_signedRoot]
    exact Real.sqrt_le_one.mpr hc
  simpa only [rightFactorProgram,Function.comp_apply,factorRequest,signedNumeratorProgram_formula,
    factorClock,input,z] using flowOutput_correct (p.right i) (p.right_near i)
      (accuracyClock bits) (timeExponentClock p input) z (signedRoot c) htimeAbs htime

end
end AdditiveDichotomyRebuild.NativePerfectCorrectionFactors
