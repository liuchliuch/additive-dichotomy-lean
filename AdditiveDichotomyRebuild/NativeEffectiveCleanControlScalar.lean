import AdditiveDichotomyRebuild.NativeEffectiveCleanControlTime
import AdditiveDichotomyRebuild.NativeEffectiveCleanControlClocks
import AdditiveDichotomyRebuild.BinaryAlgebraicComplexApproximation
import AdditiveDichotomyRebuild.NativePerfectCorrectionTimes

/-! Scaling uses a verified dyadic approximator for a fixed real scalar.
Every real algebraic scalar has such a program from the existing bisection
machine. The approximation precision is chosen inside the control program. -/
namespace AdditiveDichotomyRebuild.NativeEffectiveCleanControl

open GateSemantics ComputationalBitModel WeakCompressionBounds NativeFreshAncillaComposition
open NativePolynomialCleanControl NativeCompilerClocks NativeCircuitCompiler
open NativeEncodedCleanComposition
open BinaryFixedComplexMatrix BinaryIntegerArithmetic BinaryUnaryPolynomialClock
open BinaryIntegerPolynomial (multiplyFunctions bitPolyTime_multiplyFunctions
  multiplyFunctions_formula partsValue_integerCodec_put)
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)
open BinaryNaturalDivision (bitPolyTime_const)
open BinaryBranchingRecursion (bitPolyTime_pack)
open BinaryDyadicFixedPrecision (fixedValue)
open FixedMatrixLogPrecision (δ δ_eq_zpow)
open NativePerfectCorrectionTimes (dyadicNumerator dyadicNumerator_value)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {G : GateLibrary} {n : ℕ}

structure ScalarProgram (s : ℝ) where
  guard : ℕ
  output : Binary → Binary
  bitPolyTime : BitPolyTime output
  correct : ∀ clock, ∃ z : ℤ, output clock = integerCodec.put z ∧
    |fixedValue z (clock.length+guard)-s| ≤ δ clock.length

/-- The printed exponent in the existing algebraic approximator is one
larger than its requested accuracy. Expose that guard as a fixed constant. -/
def algebraicScalar (s : ℝ) (hs : IsAlgebraic ℚ s) : ScalarProgram s where
  guard := 1
  output := RationalToDyadic.normalizedNumerator ∘ BinaryAlgebraicApproximation.algebraicOutput s hs
  bitPolyTime := RationalToDyadic.bitPolyTime_normalizedNumerator.comp
    (BinaryAlgebraicApproximation.bitPolyTime_algebraicOutput s hs)
  correct := by
    intro clock
    let d := BinaryAlgebraicApproximation.codeApproximation (AlgebraicFixedRootCode.fixedRealCode s hs)
      clock.length
    have he : d.2.2 = clock.length+1 := rfl
    have hprint : BinaryAlgebraicApproximation.algebraicOutput s hs clock = dyadicCodec.put d :=
      BinaryAlgebraicApproximation.codeOutput_formula _ _
    obtain ⟨e,heq,herr⟩ := BinaryAlgebraicComplexApproximation.realOutput_correct_exact s hs clock
    have hj : d = e := (dyadicCodec.put_injective) (hprint.symm.trans heq)
    refine ⟨dyadicNumerator d, ?_, ?_⟩
    · simp only [Function.comp_apply,hprint,RationalToDyadic.normalizedNumerator_formula,
        BinaryDyadicFixedPrecision.partsValue_dyadicCodec_put,dyadicNumerator]
    · rw [← he,dyadicNumerator_value,hj,δ_eq_zpow]
      exact herr

def scalarMultiplier (L : ℝ) : ℕ := 4*(⌈L⌉₊+1)

def scalarPrecision (L : ℝ) (bits : Binary) : Binary :=
  polynomialClock (scalarMultiplier L) 1 (incrementClock (clockField bits))

theorem bitPolyTime_scalarPrecision (L : ℝ) : BitPolyTime (scalarPrecision L) := by
  unfold scalarPrecision
  simpa only [Function.comp_def] using
    (bitPolyTime_polynomialClock (scalarMultiplier L) 1).comp (bitPolyTime_incrementClock.comp bitPolyTime_clockField)

theorem scalarPrecision_length (L : ℝ) (accuracy timeClock : Binary) (z : ℤ) :
    (scalarPrecision L (request accuracy timeClock (integerCodec.put z))).length =
      scalarMultiplier L*(accuracy.length+1) := by
  simp only [scalarPrecision,request_clockField,polynomialClock_length,incrementClock_length,pow_one]

private theorem scalar_budget (L : ℝ) (hL : 0 ≤ L) (k : ℕ) (hk : 0 < k) :
    δ (scalarMultiplier L*k)*L ≤ 1/(4*(k:ℝ)) := by
  let C := ⌈L⌉₊+1
  let p := 4*C*k
  have hC : 0 < C := Nat.succ_pos _
  have hp : 0 < p := by dsimp only [p]; positivity
  have hpR : (0:ℝ) < p := by exact_mod_cast hp
  have hc : L ≤ (C:ℝ) := by
    have h := Nat.le_ceil L
    simp only [C,Nat.cast_add,Nat.cast_one]
    linarith
  have hpow : (p:ℝ) ≤ (2:ℝ)^p := by exact_mod_cast (Nat.lt_two_pow_self (n := p)).le
  have hq : δ p ≤ 1/(p:ℝ) := one_div_le_one_div_of_le hpR hpow
  change δ p * L ≤ _
  calc
    _ ≤ (1/(p:ℝ))*(C:ℝ) := mul_le_mul hq hc hL (by positivity)
    _ = _ := by
      have hc' : (C:ℝ) ≠ 0 := by exact_mod_cast hC.ne'
      have hk' : (k:ℝ) ≠ 0 := by exact_mod_cast hk.ne'
      simp only [p,Nat.cast_mul,Nat.cast_ofNat]
      field_simp

def approxScaleRequest {s : ℝ} (program : ScalarProgram s) (L : ℝ) (bits : Binary) : Binary :=
  request (doubledAccuracy (clockField bits))
    (leftField bits ++ (scalarPrecision L bits ++ List.replicate program.guard true))
    (multiplyFunctions rightField (program.output ∘ scalarPrecision L) bits)

theorem bitPolyTime_approxScaleRequest {s : ℝ} (program : ScalarProgram s) (L : ℝ) :
    BitPolyTime (approxScaleRequest program L) := by
  let hp := bitPolyTime_scalarPrecision L
  exact bitPolyTime_pack (bitPolyTime_doubledAccuracy.comp bitPolyTime_clockField)
    (bitPolyTime_pack (bitPolyTime_leftField.append (hp.append (bitPolyTime_const _)))
      (bitPolyTime_multiplyFunctions bitPolyTime_rightField (program.bitPolyTime.comp hp)))

theorem approxScaleRequest_encoded {s : ℝ} (program : ScalarProgram s) (L : ℝ)
    (accuracy timeClock : Binary) (z m : ℤ)
    (hm : program.output (scalarPrecision L (request accuracy timeClock (integerCodec.put z))) = integerCodec.put m) :
    let p := scalarPrecision L (request accuracy timeClock (integerCodec.put z))
    approxScaleRequest program L (request accuracy timeClock (integerCodec.put z)) =
      request (doubledAccuracy accuracy) (timeClock ++ (p ++ List.replicate program.guard true))
        (integerCodec.put (z*m)) := by
  unfold approxScaleRequest
  simp only [request_clockField,multiplyFunctions_formula,Function.comp_apply,hm,partsValue_integerCodec_put]
  have hleft : leftField (request accuracy timeClock (integerCodec.put z)) = timeClock := by
    simp only [BinaryNativeWordFlow.flowRequest,leftField,firstPayload_pack,secondPayload_pack]
  have hright : rightField (request accuracy timeClock (integerCodec.put z)) = integerCodec.put z := by
    simp only [BinaryNativeWordFlow.flowRequest,rightField,secondPayload_pack]
  rw [hleft,hright,partsValue_integerCodec_put]

private theorem doubled_tolerance (accuracy : Binary) :
    tolerance (doubledAccuracy accuracy) = (tolerance accuracy)/2 := by
  unfold tolerance
  simp only [doubledAccuracy_length,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  have h : 0 < (accuracy.length:ℝ)+1 := by positivity
  field_simp
  ring

theorem approxScale_correct {A : Operator (Bits n)} {s T : ℝ}
    (f : Family G A ((|s| + 1)*T)) (program : ScalarProgram s)
    (hA : A ∈ skewAdjoint (Operator (Bits n))) (hT : 0 ≤ T)
    (accuracy timeClock : Binary) (z : ℤ) (ht : |fixedValue z timeClock.length| ≤ T) :
    ∃ u : NativeBlock G n,
      (f.output ∘ approxScaleRequest program (T*‖A‖)) (request accuracy timeClock (integerCodec.put z)) =
        encodeBlock u ∧
      u.Approximates (NormedSpace.exp (fixedValue z timeClock.length • (s • A))) (tolerance accuracy) := by
  let p := scalarPrecision (T*‖A‖) (request accuracy timeClock (integerCodec.put z))
  obtain ⟨m,hm,hmErr⟩ := program.correct p
  let c := timeClock ++ (p ++ List.replicate program.guard true)
  let a := doubledAccuracy accuracy
  let t := fixedValue z timeClock.length
  let q := fixedValue m (p.length+program.guard)
  let uTime := fixedValue (z*m) c.length
  have hv : uTime = t*q := by
    simpa only [uTime,c,List.length_append,List.length_replicate,q,t] using
      fixedValue_mul_exponent z m timeClock.length (p.length+program.guard)
  have hq : |q| ≤ |s| + 1 := by
    have hs : |q| ≤ |q-s| + |s| := by simpa only [sub_zero] using abs_sub_le q s 0
    have hd : δ p.length ≤ 1 := NativeWordCoordinateComputation.delta_le_one _
    have h := add_le_add (hmErr.trans hd) (le_refl |s|)
    exact hs.trans (h.trans_eq (add_comm _ _))
  have hbound : |uTime| ≤ (|s| + 1)*T := by
    rw [hv,abs_mul]
    calc
      _ ≤ T*(|s| + 1) := mul_le_mul ht hq (abs_nonneg _) hT
      _ = _ := mul_comm _ _
  have hprod : |uTime-t*s| ≤ T*δ p.length := by
    rw [hv,← mul_sub,abs_mul]
    exact mul_le_mul ht hmErr (abs_nonneg _) hT
  have hs : |uTime-t*s| * ‖A‖ ≤ (tolerance accuracy)/4 := by
    let k := accuracy.length+1
    have h1 := mul_le_mul_of_nonneg_right hprod (norm_nonneg A)
    have hb := scalar_budget (T*‖A‖) (by positivity) k (Nat.succ_pos _)
    have hp : p.length = scalarMultiplier (T*‖A‖)*k := scalarPrecision_length _ _ _ _
    rw [← hp] at hb
    refine h1.trans (?_ : T*δ p.length*‖A‖ ≤ _)
    calc
      _ = δ p.length*(T*‖A‖) := by ring
      _ ≤ 1/(4*(k:ℝ)) := hb
      _ = _ := by
        simp only [tolerance,k,Nat.cast_add,Nat.cast_one]
        have hkR : 0 < (accuracy.length:ℝ)+1 := by positivity
        field_simp [ne_of_gt hkR]
  have hlocal : |uTime-t*s| * ‖A‖ ≤ 1 := by
    have htol : tolerance accuracy ≤ 1 := by
      unfold tolerance
      have h : 0 ≤ (accuracy.length:ℝ) := Nat.cast_nonneg _
      exact (div_le_one (by positivity)).2 (by linarith)
    linarith
  obtain ⟨u,hu,he⟩ := f.correct a c (z*m) hbound
  refine ⟨u, ?_, ?_⟩
  · rw [Function.comp_apply,approxScaleRequest_encoded program (T*‖A‖) accuracy timeClock z m hm]
    exact hu
  · have he' := approximates_of_time_error A hA u uTime (t*s) _ he hlocal
    have hsE : (t*s) • A = t • (s • A) := (smul_smul t s A).symm
    rw [hsE] at he'
    apply approximates_mono he'
    have ha : tolerance a = (tolerance accuracy)/2 := doubled_tolerance accuracy
    linarith

def Family.scaleApprox {A : Operator (Bits n)} {s T : ℝ}
    (program : ScalarProgram s) (hA : A ∈ skewAdjoint (Operator (Bits n))) (hT : 0 ≤ T)
    (f : Family G A ((|s| + 1)*T)) : Family G (s • A) T where
  output := f.output ∘ approxScaleRequest program (T*‖A‖)
  bitPolyTime := f.bitPolyTime.comp (bitPolyTime_approxScaleRequest program _)
  correct := approxScale_correct f program hA hT

theorem Generator.scaleApprox {A : Operator (Bits n)} {s : ℝ}
    (h : Generator G A) (program : ScalarProgram s) : Generator G (s • A) := by
  refine ⟨real_smul_skewAdjoint A h.1 s,?_⟩
  intro T hT
  obtain ⟨f⟩ := h.2 ((|s| + 1)*T) (by positivity)
  exact ⟨Family.scaleApprox program h.1 hT f⟩

theorem Generator.algebraicScale {A : Operator (Bits n)} (h : Generator G A)
    (s : ℝ) (hs : IsAlgebraic ℚ s) : Generator G (s • A) :=
  h.scaleApprox (algebraicScalar s hs)

end
end AdditiveDichotomyRebuild.NativeEffectiveCleanControl
