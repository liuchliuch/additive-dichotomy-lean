import AdditiveDichotomyRebuild.NativeEffectiveCoordinateComputation
import AdditiveDichotomyRebuild.NativePerfectCorrectionTimeError
import AdditiveDichotomyRebuild.BinaryFixedPrecisionSignedRoot

/-! Actual finite-precision correction times for the original signed-word
bracket basis. Accuracy is doubled internally before taking square roots.
The dyadic exponent is also printed as a physical unary clock, directly
usable by the native-word flow evaluator. -/
namespace AdditiveDichotomyRebuild.NativePerfectCorrectionTimes
open GateSemantics ComputationalBitModel PositiveWordSubstitution NativeLocalMatrixLog
open NativeEffectiveWordBracketPreprocessing NativeEffectiveCoordinateComputation
open NativeWordCoordinateComputation NativeWordBracketCoordinates BinaryFixedComplexMatrix
open BinaryIntegerArithmetic BinaryBlockDecoderMachine BinarySecondBlockDecoder
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)
open BinaryNaturalDivision (bitPolyTime_const)
open BinaryProductStateSize (repeatFixed bitPolyTime_repeatFixed repeatFixed_length)
open BinaryDyadicFixedPrecision (fixedValue)
open FixedMatrixLogPrecision (δ coefficientExponent δ_eq_zpow)
noncomputable section
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
variable {G : GateLibrary} {n : ℕ} {H : Submonoid (QubitMatrix n)}
  {hclosed : IsClosed (H : Set (QubitMatrix n))}

def coordinateInput (bits : Binary) : Binary :=
  NativeWordCoordinateComputation.request
    (repeatFixed 2 (accuracyClock bits)++List.replicate 4 true) (inputClock bits) (inputWord bits)

def rootClock (bits : Binary) : Binary := accuracyClock bits++List.replicate 2 true

theorem bitPolyTime_coordinateInput : BitPolyTime coordinateInput := by
  unfold coordinateInput
  have ha := ((bitPolyTime_repeatFixed 2).comp bitPolyTime_accuracyClock).append (bitPolyTime_const (List.replicate 4 true))
  simpa only [NativeWordCoordinateComputation.request,pack,binaryCodec,Function.comp_def] using
    ha.pair (bitPolyTime_inputClock.pair bitPolyTime_inputWord)

theorem bitPolyTime_rootClock : BitPolyTime rootClock :=
  bitPolyTime_accuracyClock.append (bitPolyTime_const _)

@[simp] theorem coordinateInput_accuracy_length (bits : Binary) :
    (accuracyClock (coordinateInput bits)).length=2*(accuracyClock bits).length+4 := by
  simp only [coordinateInput,NativeWordCoordinateComputation.request,accuracyClock,firstPayload_pack,
    List.length_append,repeatFixed_length,List.length_replicate]

@[simp] theorem rootClock_length (bits : Binary) : (rootClock bits).length=(accuracyClock bits).length+2 := by
  simp only [rootClock,List.length_append,List.length_replicate]

theorem originalX_coordinateInput (bits : Binary) :
    originalX (n := n) (coordinateInput bits)=originalX (n := n) bits := by
  simp only [originalX,coordinateInput,NativeWordCoordinateComputation.request,inputClock,inputWord,
    firstPayload_pack,secondPayload_pack]

def coefficientNumerator (p : Preprocessing G n H hclosed) (i : Fin p.size) (bits : Binary) : ℤ :=
  (coordinateData p (coordinateInput bits) i ⟨0,Nat.zero_lt_of_lt i.isLt⟩).1

def coefficientNumeratorProgram (p : Preprocessing G n H hclosed) (i : Fin p.size) (bits : Binary) : Binary :=
  RationalToDyadic.normalizedNumerator
    (entryOutput p.size i ⟨0,Nat.zero_lt_of_lt i.isLt⟩ (coordinateProgram p (coordinateInput bits)))

theorem bitPolyTime_coefficientNumeratorProgram (p : Preprocessing G n H hclosed) (i : Fin p.size) :
    BitPolyTime (coefficientNumeratorProgram p i) :=
  RationalToDyadic.bitPolyTime_normalizedNumerator.comp
    ((bitPolyTime_entryOutput _ _ _).comp ((bitPolyTime_coordinateProgram p).comp bitPolyTime_coordinateInput))

theorem normalizedNumerator_pair (a : BinaryComplexFixedPrecision.Numerator) :
    RationalToDyadic.normalizedNumerator (BinaryComplexFixedPrecision.pairCodec.put a)=integerCodec.put a.1 := by
  rw [RationalToDyadic.normalizedNumerator_formula]
  exact congrArg integerCodec.put (congrArg Prod.fst (BinaryComplexFixedPrecisionIteration.rawNumerator_put a))

theorem coefficientNumeratorProgram_formula (p : Preprocessing G n H hclosed) (i : Fin p.size) (bits : Binary) :
    coefficientNumeratorProgram p i bits=integerCodec.put (coefficientNumerator p i bits) := by
  simp only [coefficientNumeratorProgram,entryOutput_formula,coordinateProgram_encoded,rawMatrix_put,
    normalizedNumerator_pair,coefficientNumerator]

def coefficientSource (p : Preprocessing G n H hclosed) (i : Fin p.size) (bits : Binary) : ℝ :=
  gramCoordinate (fun k => wordLogBracket (p.left k) (p.right k)) (originalX (n := n) bits) i

theorem coefficientNumerator_error (p : Preprocessing G n H hclosed) (i : Fin p.size) (bits : Binary) :
    abs (fixedValue (coefficientNumerator p i bits) (commonClock p (coordinateInput bits)).length-
      coefficientSource p i bits) ≤ δ (2*(accuracyClock bits).length+4) := by
  have h := approximateCoefficient_error p (coordinateInput bits) i
  rw [← δ_eq_zpow,coordinateInput_accuracy_length,originalX_coordinateInput] at h
  simpa only [approximateCoefficient,matrixValue,BinaryComplexFixedPrecision.value_re,
    coefficientNumerator,coefficientSource] using h

def rootInput (p : Preprocessing G n H hclosed) (i : Fin p.size) (bits : Binary) : Binary :=
  BinaryFixedPrecisionSignedRoot.request (rootClock bits) (commonClock p (coordinateInput bits))
    (coefficientNumeratorProgram p i bits)

def timeProgram (p : Preprocessing G n H hclosed) (i : Fin p.size) : Binary → Binary :=
  BinaryFixedPrecisionSignedRoot.output ∘ rootInput p i

theorem bitPolyTime_rootInput (p : Preprocessing G n H hclosed) (i : Fin p.size) : BitPolyTime (rootInput p i) := by
  unfold rootInput
  simpa only [BinaryFixedPrecisionSignedRoot.request,pack,binaryCodec,Function.comp_def] using
    bitPolyTime_rootClock.pair (((bitPolyTime_commonClock p).comp bitPolyTime_coordinateInput).pair
      (bitPolyTime_coefficientNumeratorProgram p i))

theorem bitPolyTime_timeProgram (p : Preprocessing G n H hclosed) (i : Fin p.size) : BitPolyTime (timeProgram p i) :=
  BinaryFixedPrecisionSignedRoot.bitPolyTime_output.comp (bitPolyTime_rootInput p i)

def positiveTime (p : Preprocessing G n H hclosed) (i : Fin p.size) (bits : Binary) : ComputationalBitModel.Dyadic :=
  BinaryFixedPrecisionSignedRoot.positiveData (coefficientNumerator p i bits)
    (commonClock p (coordinateInput bits)).length (rootClock bits).length

def signedTime (p : Preprocessing G n H hclosed) (i : Fin p.size) (bits : Binary) : ComputationalBitModel.Dyadic :=
  BinaryFixedPrecisionSignedRoot.signedData (coefficientNumerator p i bits)
    (commonClock p (coordinateInput bits)).length (rootClock bits).length

theorem timeProgram_encoded (p : Preprocessing G n H hclosed) (i : Fin p.size) (bits : Binary) :
    timeProgram p i bits=pack (dyadicCodec.put (positiveTime p i bits)) (dyadicCodec.put (signedTime p i bits)) := by
  simp only [timeProgram,Function.comp_apply,rootInput,coefficientNumeratorProgram_formula,
    BinaryFixedPrecisionSignedRoot.output_on_encoded,positiveTime,signedTime]

theorem positiveTime_error (p : Preprocessing G n H hclosed) (i : Fin p.size) (bits : Binary) :
    abs ((positiveTime p i bits).value-Real.sqrt (abs (coefficientSource p i bits))) ≤ δ (accuracyClock bits).length := by
  have hq := BinaryFixedPrecisionSignedRoot.positiveData_error (coefficientNumerator p i bits)
    (commonClock p (coordinateInput bits)).length (rootClock bits).length
  rw [← δ_eq_zpow,rootClock_length] at hq
  have he := factor_times_source_error _ _ _ _ _ (coefficientNumerator_error p i bits) hq
  unfold positiveTime
  rw [rootClock_length]
  apply he.trans
  have hs := Real.sqrt_nonneg (δ (2*(accuracyClock bits).length+4))
  exact (by linarith : δ ((accuracyClock bits).length+2)+Real.sqrt (δ (2*(accuracyClock bits).length+4)) ≤
    δ ((accuracyClock bits).length+2)+2*Real.sqrt (δ (2*(accuracyClock bits).length+4))).trans
      (time_error_budget (accuracyClock bits).length)

theorem signedTime_error (p : Preprocessing G n H hclosed) (i : Fin p.size) (bits : Binary) :
    abs ((signedTime p i bits).value-PerfectCommutatorCorrection.signedRoot (coefficientSource p i bits)) ≤
      δ (accuracyClock bits).length := by
  have hq := BinaryFixedPrecisionSignedRoot.signedData_error (coefficientNumerator p i bits)
    (commonClock p (coordinateInput bits)).length (rootClock bits).length
  rw [← δ_eq_zpow,rootClock_length] at hq
  simpa only [signedTime,rootClock_length] using
    (signed_factor_time_source_error _ _ _ _ _ (coefficientNumerator_error p i bits) hq).trans
      (time_error_budget (accuracyClock bits).length)

def exponentGuard (p : Preprocessing G n H hclosed) : ℕ :=
  (3*coefficientExponent p.size+3*guardBits p+coefficientExponent (Fintype.card (Bits n))+22)/2

/-- The square-root exponent is materialized directly from the proved
linear precision formula, so no binary exponent controls a runtime loop. -/
def timeExponentClock (p : Preprocessing G n H hclosed) (bits : Binary) : Binary :=
  repeatFixed 6 (coordinateInput bits)++List.replicate (exponentGuard p) true++rootClock bits

theorem bitPolyTime_timeExponentClock (p : Preprocessing G n H hclosed) : BitPolyTime (timeExponentClock p) :=
  (((bitPolyTime_repeatFixed 6).comp bitPolyTime_coordinateInput).append (bitPolyTime_const _)).append bitPolyTime_rootClock

theorem timeExponentClock_length (p : Preprocessing G n H hclosed) (bits : Binary) :
    (timeExponentClock p bits).length = (rootClock bits).length+
      (commonClock p (coordinateInput bits)).length/2+(commonClock p (coordinateInput bits)).length%2 := by
  simp only [timeExponentClock,List.length_append,repeatFixed_length,List.length_replicate,
    commonClock_length,exponentGuard]
  omega

theorem positiveTime_exponent (p : Preprocessing G n H hclosed) (i : Fin p.size) (bits : Binary) :
    (positiveTime p i bits).2.2=(timeExponentClock p bits).length := by
  rw [timeExponentClock_length]
  rfl

theorem signedTime_exponent (p : Preprocessing G n H hclosed) (i : Fin p.size) (bits : Binary) :
    (signedTime p i bits).2.2=(timeExponentClock p bits).length := positiveTime_exponent p i bits

def dyadicNumerator (q : ComputationalBitModel.Dyadic) : ℤ := signedValue q.1 q.2.1

theorem dyadicNumerator_value (q : ComputationalBitModel.Dyadic) : fixedValue (dyadicNumerator q) q.2.2=q.value := by
  simp only [dyadicNumerator,fixedValue,BinaryDyadicFixedPrecision.signedValue_real,ComputationalBitModel.Dyadic.value]

def positiveNumeratorProgram (p : Preprocessing G n H hclosed) (i : Fin p.size) : Binary → Binary :=
  RationalToDyadic.normalizedNumerator ∘ firstPayload ∘ timeProgram p i

def signedNumeratorProgram (p : Preprocessing G n H hclosed) (i : Fin p.size) : Binary → Binary :=
  RationalToDyadic.normalizedNumerator ∘ secondPayload ∘ timeProgram p i

theorem bitPolyTime_positiveNumeratorProgram (p : Preprocessing G n H hclosed) (i : Fin p.size) :
    BitPolyTime (positiveNumeratorProgram p i) := RationalToDyadic.bitPolyTime_normalizedNumerator.comp
      (bitPolyTime_firstPayload.comp (bitPolyTime_timeProgram p i))

theorem bitPolyTime_signedNumeratorProgram (p : Preprocessing G n H hclosed) (i : Fin p.size) :
    BitPolyTime (signedNumeratorProgram p i) := RationalToDyadic.bitPolyTime_normalizedNumerator.comp
      (bitPolyTime_secondPayload.comp (bitPolyTime_timeProgram p i))

theorem positiveNumeratorProgram_formula (p : Preprocessing G n H hclosed) (i : Fin p.size) (bits : Binary) :
    positiveNumeratorProgram p i bits=integerCodec.put (dyadicNumerator (positiveTime p i bits)) := by
  simp only [positiveNumeratorProgram,Function.comp_apply,timeProgram_encoded,firstPayload_pack,
    RationalToDyadic.normalizedNumerator_formula,BinaryDyadicFixedPrecision.partsValue_dyadicCodec_put,dyadicNumerator]

theorem signedNumeratorProgram_formula (p : Preprocessing G n H hclosed) (i : Fin p.size) (bits : Binary) :
    signedNumeratorProgram p i bits=integerCodec.put (dyadicNumerator (signedTime p i bits)) := by
  simp only [signedNumeratorProgram,Function.comp_apply,timeProgram_encoded,secondPayload_pack,
    RationalToDyadic.normalizedNumerator_formula,BinaryDyadicFixedPrecision.partsValue_dyadicCodec_put,dyadicNumerator]

theorem positiveNumerator_error (p : Preprocessing G n H hclosed) (i : Fin p.size) (bits : Binary) :
    abs (fixedValue (dyadicNumerator (positiveTime p i bits)) (timeExponentClock p bits).length-
      Real.sqrt (abs (coefficientSource p i bits))) ≤ δ (accuracyClock bits).length := by
  rw [← positiveTime_exponent p i bits,dyadicNumerator_value]
  exact positiveTime_error p i bits

theorem signedNumerator_error (p : Preprocessing G n H hclosed) (i : Fin p.size) (bits : Binary) :
    abs (fixedValue (dyadicNumerator (signedTime p i bits)) (timeExponentClock p bits).length-
      PerfectCommutatorCorrection.signedRoot (coefficientSource p i bits)) ≤ δ (accuracyClock bits).length := by
  rw [← signedTime_exponent p i bits,dyadicNumerator_value]
  exact signedTime_error p i bits

def nativeTimeProgram (G : GateLibrary) (n : ℕ) (i : Fin (nativePreprocessing G n).size) : Binary → Binary :=
  timeProgram (nativePreprocessing G n) i

theorem bitPolyTime_nativeTimeProgram (G : GateLibrary) (n : ℕ) (i : Fin (nativePreprocessing G n).size) :
    BitPolyTime (nativeTimeProgram G n i) := bitPolyTime_timeProgram _ _

end
end AdditiveDichotomyRebuild.NativePerfectCorrectionTimes
