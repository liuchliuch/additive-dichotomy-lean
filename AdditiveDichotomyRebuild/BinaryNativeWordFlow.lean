import AdditiveDichotomyRebuild.BinaryNativeWordFlowMachine
import AdditiveDichotomyRebuild.BinaryNativeWordFlowError
import AdditiveDichotomyRebuild.BinaryNativeWordFlowPrecision
import AdditiveDichotomyRebuild.BinaryFixedComplexMatrixScalar

/-! An actual program for exponentiating a fixed original word logarithm
at a varying, encoded dyadic time.  The approximation theorem also covers
dyadic inputs that approximate a real target time. -/
namespace AdditiveDichotomyRebuild.BinaryNativeWordFlow
open ComputationalBitModel GateSemantics PositiveWordSubstitution NativeWordLogComputation
open BinaryFixedComplexMatrix BinaryFiniteAlgebraicMatrixLog NativeLocalMatrixLog
open BinaryIntegerArithmetic BinaryBlockDecoderMachine BinarySecondBlockDecoder
open BinaryIntegerPolynomial (partsValue_integerCodec_put)
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)
open BinaryNaturalDivision (bitPolyTime_const)
open BinaryProductStateSize (repeatFixed bitPolyTime_repeatFixed repeatFixed_length)
open BinaryDyadicFixedPrecision (fixedValue)
open FixedMatrixLogPrecision (δ δ_eq_zpow)
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

abbrev dimension (n : ℕ) : ℕ := Fintype.card (Bits n)

def guardClock (d : ℕ) (accuracy : Binary) : Binary :=
  repeatFixed 4 accuracy ++ List.replicate (flowGuard d + 16) true

theorem bitPolyTime_guardClock (d : ℕ) : BitPolyTime (guardClock d) :=
  (bitPolyTime_repeatFixed 4).append (bitPolyTime_const _)

@[simp] theorem guardClock_length (d : ℕ) (accuracy : Binary) :
    (guardClock d accuracy).length = 4*accuracy.length+flowGuard d+16 := by
  simp only [guardClock,List.length_append,repeatFixed_length,List.length_replicate]
  omega

def flowClock (n : ℕ) (accuracy : Binary) : Binary :=
  wordPrecisionClock n (guardClock (dimension n) accuracy)

theorem bitPolyTime_flowClock (n : ℕ) : BitPolyTime (flowClock n) :=
  (bitPolyTime_wordPrecisionClock n).comp (bitPolyTime_guardClock (dimension n))

theorem guard_length_le_flow_length (n : ℕ) (accuracy : Binary) :
    (guardClock (dimension n) accuracy).length ≤ (flowClock n accuracy).length := by
  simp only [flowClock,wordPrecisionClock_length]
  omega

/-- Accuracy and time exponents are physical words. The numerator is a
canonical signed integer on valid input. -/
def flowRequest (accuracy timeClock timeNumerator : Binary) : Binary :=
  pack accuracy (pack timeClock timeNumerator)

def inputScalar (bits : Binary) : ℝ :=
  fixedValue (partsValue (rightField bits)) (leftField bits).length

def scaledLogOutput {G : GateLibrary} {n : ℕ} (w : SignedWord G n) (bits : Binary) : Binary :=
  let accuracy := clockField bits
  let clock := flowClock n accuracy
  let logarithm := wordLogAlgorithm w (guardClock (dimension n) accuracy)
  let product := scalarOutput (dimension n) (pack (rightField bits) logarithm)
  rescaleOutput (dimension n) (request clock (leftField bits ++ clock) product)

theorem bitPolyTime_scaledLogOutput {G : GateLibrary} {n : ℕ} (w : SignedWord G n) :
    BitPolyTime (scaledLogOutput w) := by
  have hclock := (bitPolyTime_flowClock n).comp bitPolyTime_clockField
  have hlog := (bitPolyTime_wordLogAlgorithm w).comp
    ((bitPolyTime_guardClock (dimension n)).comp bitPolyTime_clockField)
  have hproduct := (bitPolyTime_scalarOutput (dimension n)).comp
    (bitPolyTime_rightField.pair hlog)
  unfold scaledLogOutput request
  simpa only [pack,binaryCodec,Function.comp_def] using
    (bitPolyTime_rescaleOutput (dimension n)).comp
      (hclock.pair ((bitPolyTime_leftField.append hclock).pair hproduct))

def scaledLogData {G : GateLibrary} {n : ℕ} (w : SignedWord G n) (bits : Binary) :
    Data (dimension n) :=
  let accuracy := clockField bits
  let m := (flowClock n accuracy).length
  rescaleData (scalarData (partsValue (rightField bits))
    (wordLogData w (guardClock (dimension n) accuracy))) ((leftField bits).length+m) m

theorem scaledLogOutput_encoded {G : GateLibrary} {n : ℕ} (w : SignedWord G n) (bits : Binary) :
    scaledLogOutput w bits = (matrixCodec (dimension n)).put (scaledLogData w bits) := by
  simp only [scaledLogOutput,scaledLogData,scalarOutput_formula,firstPayload_pack,secondPayload_pack,
    rescaleOutput_on_encoded,List.length_append,wordLogData]

def flowOutput {G : GateLibrary} {n : ℕ} (w : SignedWord G n) (bits : Binary) : Binary :=
  expOutput (dimension n) (request (flowClock n (clockField bits))
    (clockField bits ++ List.replicate 4 true) (scaledLogOutput w bits))

theorem bitPolyTime_flowOutput {G : GateLibrary} {n : ℕ} (w : SignedWord G n) :
    BitPolyTime (flowOutput w) := by
  unfold flowOutput request
  simpa only [pack,binaryCodec,Function.comp_def] using
    (bitPolyTime_expOutput (dimension n)).comp
      (((bitPolyTime_flowClock n).comp bitPolyTime_clockField).pair
        ((bitPolyTime_clockField.append (bitPolyTime_const _)).pair
          (bitPolyTime_scaledLogOutput w)))

theorem flowOutput_encoded {G : GateLibrary} {n : ℕ} (w : SignedWord G n) (bits : Binary) :
    flowOutput w bits = (matrixCodec (dimension n)).put
      (taylorData (scaledLogData w bits) (flowClock n (clockField bits)).length
        ((clockField bits).length+5)) := by
  simp only [flowOutput,scaledLogOutput_encoded,expOutput_on_encoded,List.length_append,List.length_replicate]

theorem reindex_exp_real_smul {n : ℕ} (t : ℝ) (X : QubitMatrix n) :
    indexEquiv (Bits n) (NormedSpace.exp (t • X)) =
      NormedSpace.exp (t • indexEquiv (Bits n) X) := by
  let I := indexEquiv (Bits n)
  let : NormedAlgebra ℚ (QubitMatrix n) := .restrictScalars ℚ ℂ _
  let : NormedAlgebra ℚ (Matrix (Fin (dimension n)) (Fin (dimension n)) ℂ) :=
    .restrictScalars ℚ ℂ _
  rw [NormedSpace.map_exp I (StarAlgEquiv.isometry I).continuous]
  congr 1

private theorem exponent_reciprocal_le {b m : ℕ} (h : b ≤ m) :
    δ m ≤ δ b := by
  unfold δ
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) h)

private theorem scaledLogData_error {G : GateLibrary} {n : ℕ} (w : SignedWord G n)
    (hnear : operatorNorm (evaluateSigned w-1) ≤ 1/2) (bits : Binary)
    (t : ℝ) (ht : |t| ≤ 1) (htime :
      |inputScalar bits-t| ≤ δ (guardClock (dimension n) (clockField bits)).length) :
    ‖matrixValue (scaledLogData w bits) (flowClock n (clockField bits)).length -
      t • indexedWordLog w‖ ≤ (2+2*(dimension n:ℝ)^2) *
        δ (guardClock (dimension n) (clockField bits)).length := by
  let g := guardClock (dimension n) (clockField bits)
  let m := (flowClock n (clockField bits)).length
  let M := matrixValue (wordLogData w g) m
  let X := indexedWordLog w
  let s := inputScalar bits
  have he : ‖M-X‖ ≤ δ g.length := by
    simpa only [M,m,g,X,flowClock,operatorNorm_eq,δ_eq_zpow] using
      wordLogData_indexed_error w hnear g
  have hx : ‖X‖ ≤ 3/4 := indexedWordLog_norm_le w hnear
  have hδ : δ g.length ≤ 1/4 := by
    have h := guardedError_small (clockField bits).length (flowGuard (dimension n))
    rw [show 4*(clockField bits).length+flowGuard (dimension n)+16 = g.length by
      simp only [g,guardClock_length]] at h
    exact (div_le_div_of_nonneg_right (one_le_pow₀ (by norm_num)) (by positivity)).trans h
  have hs : |s| ≤ 5/4 := by
    calc
      |s| ≤ |s-t|+|t| := by simpa only [sub_add_cancel] using abs_add_le (s-t) t
      _ ≤ δ g.length+1 := add_le_add htime ht
      _ ≤ 5/4 := by linarith
  have hscaled : ‖s • M-t • X‖ ≤ 2 * δ g.length := by
    have hid : s • M-t • X = s • (M-X)+(s-t) • X := by
      rw [smul_sub,sub_smul]
      abel
    rw [hid]
    apply (norm_add_le _ _).trans
    simp only [norm_smul,Real.norm_eq_abs]
    have h := add_le_add
      (mul_le_mul hs he (norm_nonneg _) (by norm_num))
      (mul_le_mul htime hx (norm_nonneg _) ((abs_nonneg _).trans htime))
    linarith
  have hround := rescaleData_operator_error
    (scalarData (partsValue (rightField bits)) (wordLogData w g)) ((leftField bits).length+m) m
  rw [matrixValue_scalarData] at hround
  change ‖matrixValue (scaledLogData w bits) m-s • M‖ ≤ 2*(dimension n:ℝ)^2/(2:ℝ)^m at hround
  have hrecip := exponent_reciprocal_le (guard_length_le_flow_length n (clockField bits))
  have hround' : 2*(dimension n:ℝ)^2/(2:ℝ)^m ≤ 2*(dimension n:ℝ)^2*δ g.length := by
    rw [← mul_one_div]
    exact mul_le_mul_of_nonneg_left hrecip (by positivity)
  apply (norm_sub_le_norm_sub_add_norm_sub _ (s • M) _).trans
  exact (add_le_add (hround.trans hround') hscaled).trans_eq (by ring)

theorem flowOutput_correct {G : GateLibrary} {n : ℕ} (w : SignedWord G n)
    (hnear : operatorNorm (evaluateSigned w-1) ≤ 1/2)
    (accuracy timeClock : Binary) (z : ℤ) (t : ℝ) (ht : |t| ≤ 1)
    (htime : |fixedValue z timeClock.length-t| ≤ δ (guardClock (dimension n) accuracy).length) :
    ∃ A : Data (dimension n),
      flowOutput w (flowRequest accuracy timeClock (integerCodec.put z)) =
        (matrixCodec (dimension n)).put A ∧
      operatorNorm (unindexedValue (Bits n) A (flowClock n accuracy).length -
        NormedSpace.exp (t • matrixLog (evaluateSigned w))) ≤ δ accuracy.length := by
  let d := dimension n
  let g := guardClock d accuracy
  let m := (flowClock n accuracy).length
  let bits := flowRequest accuracy timeClock (integerCodec.put z)
  let B := scaledLogData w bits
  let X := t • indexedWordLog w
  let e := (2+2*(d:ℝ)^2)*δ g.length
  let C := (2:ℝ)^flowGuard d / (2:ℝ)^g.length
  let : NeZero d := ⟨Fintype.card_ne_zero⟩
  have hclock : clockField bits = accuracy := firstPayload_pack _ _
  have hscalar : inputScalar bits = fixedValue z timeClock.length := by
    simp only [bits,flowRequest,inputScalar,leftField,rightField,firstPayload_pack,
      secondPayload_pack,partsValue_integerCodec_put]
  have he : ‖matrixValue B m-X‖ ≤ e := by
    have htime' : |inputScalar bits-t| ≤ δ (guardClock d (clockField bits)).length := by
      rw [hscalar,hclock]
      exact htime
    have h := scaledLogData_error w hnear bits t ht htime'
    rw [hclock] at h
    exact h
  have hx : ‖X‖ ≤ 3/4 := by
    dsimp only [X]
    rw [norm_smul,Real.norm_eq_abs]
    nlinarith [mul_le_mul ht (indexedWordLog_norm_le w hnear) (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1)]
  have hbound : e+roundError d m ≤ C := by
    have hp := exponent_reciprocal_le (guard_length_le_flow_length n accuracy)
    have hround : roundError d m ≤ (2*(d:ℝ)^3+2*(d:ℝ)^2)*δ g.length := by
      unfold roundError
      rw [← add_div,← mul_one_div]
      exact mul_le_mul_of_nonneg_left hp (by positivity)
    have hd : 1 ≤ (d:ℝ) := by exact_mod_cast NeZero.pos d
    have hd3 : 1 ≤ (d:ℝ)^3 := one_le_pow₀ hd
    have hcoef : (2+2*(d:ℝ)^2)+(2*(d:ℝ)^3+2*(d:ℝ)^2) ≤ flowCoefficient d := by
      unfold flowCoefficient
      linarith
    calc
      e+roundError d m ≤ e+(2*(d:ℝ)^3+2*(d:ℝ)^2)*δ g.length := add_le_add (le_refl _) hround
      _ = ((2+2*(d:ℝ)^2)+(2*(d:ℝ)^3+2*(d:ℝ)^2))*δ g.length := by dsimp only [e]; ring
      _ ≤ (2:ℝ)^flowGuard d*δ g.length :=
        mul_le_mul_of_nonneg_right (hcoef.trans (flowCoefficient_le d)) (by unfold δ; positivity)
      _ = C := by dsimp only [C,δ]; rw [mul_one_div]
  have hC : C ≤ 1/4 := by
    simpa only [C,g,guardClock_length] using
      (guardedError_small accuracy.length (flowGuard d))
  have hb : ‖matrixValue B m‖ ≤ 1 := by
    have htri : ‖matrixValue B m‖ ≤ ‖matrixValue B m-X‖+‖X‖ := by
      simpa only [sub_add_cancel] using norm_add_le (matrixValue B m-X) X
    have hround : 0 ≤ roundError d m := by unfold roundError; positivity
    linarith
  let A := taylorData B m (accuracy.length+5)
  refine ⟨A, ?_, ?_⟩
  · simpa only [hclock,A,B,m] using flowOutput_encoded w bits
  have he' := taylorData_exp_error B m (accuracy.length+4) X (hx.trans (by norm_num)) hb e he
  have herr : operatorNorm (matrixValue A m-NormedSpace.exp X) ≤ δ accuracy.length := by
    refine he'.trans ((add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hbound (by positivity))).trans ?_)
    simpa only [C,g,guardClock_length,δ_eq_zpow] using
      guardedError_final accuracy.length (flowGuard d)
  have hindex : indexEquiv (Bits n) (unindexedValue (Bits n) A m -
      NormedSpace.exp (t • matrixLog (evaluateSigned w))) =
      matrixValue A m-NormedSpace.exp X := by
    rw [map_sub,indexEquiv_unindexedValue,reindex_exp_real_smul]
    rfl
  change ‖unindexedValue (Bits n) A m - NormedSpace.exp (t • matrixLog (evaluateSigned w))‖ ≤ _
  rw [← StarAlgEquiv.norm_map (indexEquiv (Bits n)),hindex]
  exact herr

end
end AdditiveDichotomyRebuild.BinaryNativeWordFlow
