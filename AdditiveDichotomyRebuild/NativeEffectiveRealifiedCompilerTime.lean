import AdditiveDichotomyRebuild.NativeEffectiveRealifiedCompilerPi
import AdditiveDichotomyRebuild.NativeEffectiveCleanControlTime
import AdditiveDichotomyRebuild.RealifiedGateRotations
import AdditiveDichotomyRebuild.NativeCompilerClocks

/-! Fixed rational multiples of pi as actual dyadic time requests. -/
namespace AdditiveDichotomyRebuild.NativeEffectiveRealifiedCompiler

open GateSemantics ComputationalBitModel WeakCompressionBounds
open NativeEffectiveCleanControl NativeFreshAncillaComposition NativeEncodedCleanComposition
open NativeCompilerClocks RealifiedGateRotations BinaryIntegerArithmetic
open BinaryDyadicFixedPrecision (fixedValue)
open BinaryNaturalDivision (bitPolyTime_const)
open BinaryBranchingRecursion (bitPolyTime_pack)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

def accuracyPad (count : ℕ) (bits : Binary) : Binary :=
  List.flatten (List.replicate count (incrementClock bits))

theorem bitPolyTime_accuracyPad (count : ℕ) : BitPolyTime (accuracyPad count) := by
  induction count with
  | zero => exact bitPolyTime_const []
  | succ count ih =>
    change BitPolyTime (fun bits => incrementClock bits ++ accuracyPad count bits)
    exact bitPolyTime_incrementClock.append ih

@[simp] theorem accuracyPad_length (count : ℕ) (bits : Binary) :
    (accuracyPad count bits).length = count*(bits.length+1) := by
  induction count with
  | zero => simp [accuracyPad]
  | succ count ih =>
    simp only [accuracyPad, List.replicate_succ, List.flatten_cons, List.length_append,
      incrementClock, List.length_singleton] at *
    rw [ih, Nat.succ_mul, Nat.add_comm]

theorem tolerance_accuracyPad_le (count : ℕ) (hc : 0 < count) (bits : Binary) :
    tolerance (accuracyPad count bits) ≤ tolerance bits / (count : ℝ) := by
  have hpos : (0:ℝ) < count := by exact_mod_cast hc
  simp only [tolerance, accuracyPad_length, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  rw [div_div, mul_comm (bits.length + 1 : ℝ)]
  gcongr
  linarith

def SupportedAngle (s : RationalPlaneStep) : Prop :=
  s.angle = 1 ∨ s.angle = -1/2 ∨ s.angle = -1/4

def angleSign (s : RationalPlaneStep) : ℤ := if s.angle = 1 then 1 else -1

def angleExponent (s : RationalPlaneStep) : ℕ :=
  if s.angle = 1 then 0 else if s.angle = -1/2 then 1 else 2

theorem fixedValue_angleSign (s : RationalPlaneStep) (h : SupportedAngle s) :
    fixedValue (angleSign s) (angleExponent s) = (s.angle : ℝ) := by
  rcases h with h | h | h <;> simp [angleSign, angleExponent, fixedValue, h] <;> norm_num

theorem abs_angle_le_one (s : RationalPlaneStep) (h : SupportedAngle s) :
    |(s.angle : ℝ)| ≤ 1 := by
  rcases h with h | h | h <;> rw [h] <;> norm_num

def angleTime (s : RationalPlaneStep) : ℝ := (s.angle : ℝ)*Real.pi

def angleClock (s : RationalPlaneStep) (count : ℕ) (bits : Binary) : Binary :=
  piPrecisionClock (accuracyPad count bits) ++ List.replicate (angleExponent s) true

def angleNumerator (s : RationalPlaneStep) (count : ℕ) (bits : Binary) : ℤ :=
  piNumerator ((accuracyPad count bits).length+1)
    (piPrecisionClock (accuracyPad count bits)).length * angleSign s

def approxAngle (s : RationalPlaneStep) (count : ℕ) (bits : Binary) : ℝ :=
  fixedValue (angleNumerator s count bits) (angleClock s count bits).length

theorem approxAngle_formula (s : RationalPlaneStep) (hs : SupportedAngle s)
    (count : ℕ) (bits : Binary) :
    approxAngle s count bits =
      piValue ((accuracyPad count bits).length+1) (piPrecisionClock (accuracyPad count bits)).length *
        (s.angle : ℝ) := by
  rw [approxAngle,angleNumerator,angleClock,List.length_append,List.length_replicate,
    fixedValue_mul_exponent,fixedValue_angleSign s hs]
  rfl

theorem approxAngle_abs_le_four (s : RationalPlaneStep) (hs : SupportedAngle s)
    (count : ℕ) (bits : Binary) : |approxAngle s count bits| ≤ 4 := by
  rw [approxAngle_formula s hs,abs_mul,abs_of_nonneg (piValue_nonneg _ _)]
  calc
    _ ≤ Real.pi * 1 := mul_le_mul (piValue_le_pi _ _) (abs_angle_le_one s hs)
      (abs_nonneg _) Real.pi_pos.le
    _ ≤ _ := by simpa using Real.pi_lt_four.le

theorem approxAngle_error (s : RationalPlaneStep) (hs : SupportedAngle s)
    (count : ℕ) (bits : Binary) :
    |approxAngle s count bits-angleTime s| ≤ 2*tolerance (accuracyPad count bits) := by
  rw [approxAngle_formula s hs,angleTime,mul_comm (s.angle : ℝ),← sub_mul,abs_mul]
  calc
    _ ≤ (2/((accuracyPad count bits).length+1:ℝ))*1 :=
      mul_le_mul (piValue_clock_error _) (abs_angle_le_one s hs) (abs_nonneg _) (by positivity)
    _ = _ := by unfold tolerance; ring

private def piAngleRequest (count : ℕ) : Binary → Binary :=
  fun bits => BinaryNaturalPower.pack (accuracyPad 2 bits)
    (BinaryNaturalPower.pack ((piPrecisionClock ∘ accuracyPad count) bits)
      ((piNumeratorOutput ∘ accuracyPad count) bits))

private theorem bitPolyTime_piAngleRequest (count : ℕ) :
    BitPolyTime (piAngleRequest count) := by
  unfold piAngleRequest
  apply bitPolyTime_pack (bitPolyTime_accuracyPad 2)
  apply bitPolyTime_pack
  · exact bitPolyTime_piPrecisionClock.comp (bitPolyTime_accuracyPad count)
  · exact bitPolyTime_piNumeratorOutput.comp (bitPolyTime_accuracyPad count)

def angleRequest (s : RationalPlaneStep) (count : ℕ) : Binary → Binary :=
  scaleRequest (angleSign s) (angleExponent s) ∘ piAngleRequest count

theorem bitPolyTime_angleRequest (s : RationalPlaneStep) (count : ℕ) :
    BitPolyTime (angleRequest s count) := by
  unfold angleRequest
  exact (bitPolyTime_scaleRequest (angleSign s) (angleExponent s)).comp
    (bitPolyTime_piAngleRequest count)

theorem angleRequest_encoded (s : RationalPlaneStep) (count : ℕ) (bits : Binary) :
    angleRequest s count bits =
      request (accuracyPad 2 bits) (angleClock s count bits)
        (integerCodec.put (angleNumerator s count bits)) := by
  have h := scaleRequest_encoded (angleSign s) (angleExponent s) (accuracyPad 2 bits)
    (piPrecisionClock (accuracyPad count bits))
    (piNumerator ((accuracyPad count bits).length+1)
      (piPrecisionClock (accuracyPad count bits)).length)
  simpa only [angleRequest, Function.comp_apply, piAngleRequest, piNumeratorOutput_formula,
    angleClock, angleNumerator, BinaryNativeWordFlow.flowRequest] using h

structure FixedCompiler (G : GateLibrary) {n : ℕ} (U : Operator (Bits n)) where
  output : Binary → Binary
  bitPolyTime : BitPolyTime output
  correct : ∀ accuracy : Binary, ∃ u : NativeBlock G n,
    output accuracy = encodeBlock u ∧ u.Approximates U (tolerance accuracy)

def timeGuard {n : ℕ} (A : Operator (Bits n)) : ℕ := ⌈8*‖A‖⌉₊+1

private theorem approxAngle_local {n : ℕ} (A : Operator (Bits n))
    (s : RationalPlaneStep) (hs : SupportedAngle s) (bits : Binary) :
    |approxAngle s (timeGuard A) bits-angleTime s| * ‖A‖ ≤ tolerance bits/4 := by
  have hguard : 0 < timeGuard A := by simp [timeGuard]
  have hguardR : (0:ℝ) < timeGuard A := by exact_mod_cast hguard
  have hnorm : 8*‖A‖ ≤ (timeGuard A:ℝ) :=
    (Nat.le_ceil _).trans (by simp [timeGuard])
  have htol : 0 ≤ tolerance bits := by unfold tolerance; positivity
  calc
    _ ≤ 2*tolerance (accuracyPad (timeGuard A) bits)*‖A‖ :=
      mul_le_mul_of_nonneg_right (approxAngle_error s hs _ bits) (norm_nonneg A)
    _ ≤ 2*(tolerance bits/(timeGuard A:ℝ))*‖A‖ := by
      gcongr
      exact tolerance_accuracyPad_le _ hguard bits
    _ = (2*tolerance bits*‖A‖)/(timeGuard A:ℝ) := by ring
    _ ≤ _ := by
      apply (div_le_iff₀ hguardR).mpr
      calc
        _ = (tolerance bits/4)*(8*‖A‖) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hnorm (by positivity)

def fixedRotationCompiler {G : GateLibrary} {n : ℕ} (A : Operator (Bits n))
    (hA : A ∈ skewAdjoint (Operator (Bits n))) (f : Family G A 4)
    (s : RationalPlaneStep) (hs : SupportedAngle s) :
    FixedCompiler G (NormedSpace.exp (angleTime s • A)) where
  output := f.output ∘ angleRequest s (timeGuard A)
  bitPolyTime := f.bitPolyTime.comp (bitPolyTime_angleRequest s (timeGuard A))
  correct := by
    intro bits
    obtain ⟨u,hu,he⟩ := f.correct (accuracyPad 2 bits)
      (angleClock s (timeGuard A) bits) (angleNumerator s (timeGuard A) bits)
      (approxAngle_abs_le_four s hs _ bits)
    have hlocal := approxAngle_local A s hs bits
    have ht : tolerance bits ≤ 1 := by
      unfold tolerance
      apply (div_le_iff₀ (by positivity)).mpr
      simp
    have he' := approximates_of_time_error A hA u (approxAngle s (timeGuard A) bits)
      (angleTime s) _ he (hlocal.trans (by linarith))
    obtain ⟨ζ,hζ,hε⟩ := he'
    refine ⟨u,?_ ,ζ,hζ,hε.trans ?_⟩
    · simpa only [Function.comp_apply,angleRequest_encoded] using hu
    · have hp := tolerance_accuracyPad_le 2 (by decide) bits
      norm_num at hp
      linarith

end
end AdditiveDichotomyRebuild.NativeEffectiveRealifiedCompiler
