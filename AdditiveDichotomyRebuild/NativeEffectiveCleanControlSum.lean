import AdditiveDichotomyRebuild.NativeEffectiveCleanControl
import AdditiveDichotomyRebuild.NativeEffectiveCleanControlClocks
import AdditiveDichotomyRebuild.NativeEncodedCleanCompositionRepeat

/-! Bounded real time along a word log, and effective Lie product
approximations, using actual positive gates and fresh registers. -/
namespace AdditiveDichotomyRebuild.NativeEffectiveCleanControl

open GateSemantics ComputationalBitModel WeakCompressionBounds LieProductFormulaBounds
open NativeFreshAncillaComposition NativeEncodedCleanComposition
open NativePolynomialCleanControl AdmissibleLieClosureBudgets
open NativeLocalMatrixLog PositiveWordSubstitution
open ClosedMatrixFlowLie ClosedMatrixCommutatorClosure ClosedMatrixIdentityComponent
open BinaryBlockDecoderMachine BinarySecondBlockDecoder BinaryFixedComplexMatrix
open BinaryIntegerArithmetic BinaryDyadicFixedPrecision
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)
open BinaryNaturalDivision (bitPolyTime_const)
open BinaryBranchingRecursion (bitPolyTime_pack)
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000
attribute [local instance] LieRing.ofAssociativeRing

variable {G : GateLibrary} {n : ℕ}

def splitRequest (multiplier : ℕ) (repetitions exponent : Binary → Binary)
    (bits : Binary) : Binary :=
  request (callClock multiplier (repetitions (clockField bits)) (clockField bits))
    (leftField bits ++ exponent (clockField bits)) (rightField bits)

theorem bitPolyTime_splitRequest (multiplier : ℕ) {repetitions exponent : Binary → Binary}
    (hr : BitPolyTime repetitions) (he : BitPolyTime exponent) :
    BitPolyTime (splitRequest multiplier repetitions exponent) :=
  bitPolyTime_pack (bitPolyTime_callClock _ (hr.comp bitPolyTime_clockField) bitPolyTime_clockField)
    (bitPolyTime_pack (bitPolyTime_leftField.append (he.comp bitPolyTime_clockField))
      bitPolyTime_rightField)

theorem splitRequest_encoded (multiplier : ℕ) (repetitions exponent : Binary → Binary)
    (accuracy timeClock : Binary) (z : ℤ) :
    splitRequest multiplier repetitions exponent (request accuracy timeClock (integerCodec.put z)) =
      request (callClock multiplier (repetitions accuracy) accuracy)
        (timeClock ++ exponent accuracy) (integerCodec.put z) := by
  simp only [splitRequest,BinaryNativeWordFlow.flowRequest,clockField,leftField,rightField,
    firstPayload_pack,secondPayload_pack]

theorem tolerance_callClock_le (multiplier : ℕ) (repetitions accuracy : Binary)
    (hm : 0 < multiplier) (hr : 0 < repetitions.length) :
    tolerance (callClock multiplier repetitions accuracy) ≤
      1 / ((multiplier*repetitions.length*(accuracy.length+1) : ℕ) : ℝ) := by
  have h : 0 < multiplier*repetitions.length*(accuracy.length+1) := by positivity
  unfold tolerance
  rw [callClock_length]
  exact one_div_le_one_div_of_le (by exact_mod_cast h) (by linarith)

private def constantRepeat (e : ℕ) (_ : Binary) : Binary := List.replicate (2^e) true
private def constantExponent (e : ℕ) (_ : Binary) : Binary := List.replicate e true

def boundedOutput {A : Operator (Bits n)} (f : Family G A 1) (e : ℕ) (bits : Binary) : Binary :=
  repeatFreshOutput G n
    (pack (constantRepeat e (clockField bits))
      (f.output (splitRequest 1 (constantRepeat e) (constantExponent e) bits)))

theorem bitPolyTime_boundedOutput {A : Operator (Bits n)} (f : Family G A 1) (e : ℕ) :
    BitPolyTime (boundedOutput f e) := by
  have hr : BitPolyTime (constantRepeat e) := bitPolyTime_const (List.replicate (2^e) true)
  have hc : BitPolyTime (constantExponent e) := bitPolyTime_const (List.replicate e true)
  have h := f.bitPolyTime.comp (bitPolyTime_splitRequest 1 hr hc)
  unfold boundedOutput
  simpa only [Function.comp_def] using (bitPolyTime_repeatFreshOutput G n).comp
    (bitPolyTime_pack (hr.comp bitPolyTime_clockField) h)

/-- A bounded interval follows from the unit interval by exact division of
the dyadic time and fresh repetition, with no time approximation. -/
def Family.extend {A : Operator (Bits n)} (f : Family G A 1)
    (hA : A ∈ skewAdjoint (Operator (Bits n))) (e : ℕ) :
    Family G A ((2:ℝ)^e) where
  output := boundedOutput f e
  bitPolyTime := bitPolyTime_boundedOutput f e
  correct := by
    intro accuracy timeClock z ht
    let t := fixedValue z timeClock.length
    let rClock := constantRepeat e accuracy
    let r := rClock.length
    let a := callClock 1 rClock accuracy
    let c := timeClock ++ constantExponent e accuracy
    have hrPow : (r:ℝ) = (2:ℝ)^e := by
      simp only [r,rClock,constantRepeat,List.length_replicate,Nat.cast_pow,Nat.cast_ofNat]
    have hr : 0 < r := by simp only [r,rClock,constantRepeat,List.length_replicate]; positivity
    have hrR : (0:ℝ) < r := by exact_mod_cast hr
    have htime : fixedValue z c.length = t / r := by
      simpa only [c,constantExponent,List.length_replicate,← hrPow,t] using
        fixedValue_div_pow z timeClock (constantExponent e accuracy)
    have htimeBound : |fixedValue z c.length| ≤ 1 := by
      rw [htime,abs_div,abs_of_pos hrR,div_le_one hrR,hrPow]
      exact ht
    obtain ⟨u,hu,he⟩ := f.correct a c z htimeBound
    refine ⟨u.repeatFresh r,?_,?_⟩
    · have hu' : f.output (request
          (callClock 1 (constantRepeat e accuracy) accuracy)
          (timeClock ++ constantExponent e accuracy) (integerCodec.put z)) = encodeBlock u := hu
      simp only [boundedOutput,request_clockField,splitRequest_encoded,hu',repeatFreshOutput_encoded,
        r,rClock]
    · rw [htime] at he
      have hep := he.repeatFresh (skew_exp_norm_le_one _ (real_smul_skewAdjoint A hA (t/(r:ℝ)))) r
      rw [flow_div_pow A t r hr] at hep
      apply approximates_mono hep
      have ha := tolerance_callClock_le 1 rClock accuracy (by decide) hr
      have hb := mul_le_mul_of_nonneg_left ha hrR.le
      apply hb.trans_eq
      rw [one_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
      change (r:ℝ) * (1 / ((r:ℝ)*(accuracy.length+1))) = tolerance accuracy
      unfold tolerance
      field_simp [ne_of_gt hrR]

theorem generator_of_unit_family {A : Operator (Bits n)} (f : Family G A 1)
    (hA : A ∈ skewAdjoint (Operator (Bits n))) : Generator G A := by
  refine ⟨hA,?_⟩
  intro T hT
  let e := Nat.clog 2 ⌈T⌉₊
  have hBound : T ≤ (2:ℝ)^e := (Nat.le_ceil T).trans
    (by exact_mod_cast Nat.le_pow_clog (by decide : 1 < (2:ℕ)) ⌈T⌉₊)
  exact ⟨(f.extend hA e).restrict hBound⟩

/-- The exact word-log source for the infinite branch gives an effective
family on every fixed bounded time interval. -/
theorem wordGenerator (w : SignedWord G n)
    (hnear : operatorNorm (evaluateSigned w-1) ≤ 1/2)
    (hmem : matrixLog (evaluateSigned w) ∈
      matrixFlowLieSubalgebra (commutatorClosure (nativeMatrixMonoid G n))
        (commutatorClosure_closed (nativeMatrixMonoid G n))) :
    Generator G (matrixOperator (matrixLog (evaluateSigned w))) := by
  apply generator_of_unit_family (wordFamily w hnear hmem)
  apply skewAdjoint.mem_iff.mpr
  rw [← matrixOperator_star]
  rw [((mem_matrixFlowLieSubalgebra _ _ _).mp hmem).1]
  exact map_neg (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Bits n)) _

def sumOffset (A B : Operator (Bits n)) (T : ℝ) : ℕ :=
  Nat.clog 2 (sumCoefficient (‖A‖ + ‖B‖) T)

def sumOutput {A B : Operator (Bits n)} {T : ℝ}
    (fA : Family G A (max T 1)) (fB : Family G B (max T 1)) (bits : Binary) : Binary :=
  let repetitions := repetitionClock (sumOffset A B T) 1
  let subRequest := splitRequest 4 repetitions (exponentClock (sumOffset A B T) 1) bits
  let product := thenFreshOutput n (pack (fB.output subRequest) (fA.output subRequest))
  repeatFreshOutput G n (pack (repetitions (clockField bits)) product)

theorem bitPolyTime_sumOutput {A B : Operator (Bits n)} {T : ℝ}
    (fA : Family G A (max T 1)) (fB : Family G B (max T 1)) :
    BitPolyTime (sumOutput fA fB) := by
  let e := sumOffset A B T
  have hr := bitPolyTime_repetitionClock e 1
  have hs := bitPolyTime_splitRequest 4 hr (bitPolyTime_exponentClock e 1)
  have hp := (bitPolyTime_thenFreshOutput n).comp
    (bitPolyTime_pack (fB.bitPolyTime.comp hs) (fA.bitPolyTime.comp hs))
  unfold sumOutput
  simpa only [Function.comp_def,e] using (bitPolyTime_repeatFreshOutput G n).comp
    (bitPolyTime_pack (hr.comp bitPolyTime_clockField) hp)

/-- The two programs are invoked at the exact divided time. The final word
is the original phase-aware fresh Lie-product construction. -/
theorem sumOutput_correct {A B : Operator (Bits n)} {T : ℝ} (hT : 0 ≤ T)
    (hA : A ∈ skewAdjoint (Operator (Bits n))) (hB : B ∈ skewAdjoint (Operator (Bits n)))
    (fA : Family G A (max T 1)) (fB : Family G B (max T 1)) :
    ∀ (accuracy timeClock : Binary) (z : ℤ), |fixedValue z timeClock.length| ≤ T →
      ∃ u : NativeBlock G n,
        sumOutput fA fB (request accuracy timeClock (integerCodec.put z)) = encodeBlock u ∧
        u.Approximates (NormedSpace.exp (fixedValue z timeClock.length • (A+B))) (tolerance accuracy) := by
    intro accuracy timeClock z ht
    let t := fixedValue z timeClock.length
    let k := accuracy.length+1
    let e := sumOffset A B T
    let rClock := repetitionClock e 1 accuracy
    let r := rClock.length
    let a := callClock 4 rClock accuracy
    let c := timeClock ++ exponentClock e 1 accuracy
    have hk : 0 < k := Nat.succ_pos _
    obtain ⟨hr₀,hsmall₀,hlarge₀⟩ :=
      sum_schedule_conditions (‖A‖+‖B‖) T t (by positivity) hT ht k hk
    have hrGe : sumCoefficient (‖A‖+‖B‖) T * k ≤ r := by
      simpa only [r,rClock,e,sumOffset,k,pow_one] using
        sufficient_repetitions (sumCoefficient (‖A‖+‖B‖) T) 1 accuracy
    have hr := hr₀.trans_le hrGe
    have hrGeR : ((sumCoefficient (‖A‖+‖B‖) T * k : ℕ):ℝ) ≤ r := by exact_mod_cast hrGe
    have hrPow : (r:ℝ) = (2:ℝ)^(exponentClock e 1 accuracy).length := by
      simp only [r,rClock,repetitionClock_length,Nat.cast_pow,Nat.cast_ofNat]
    have htime : fixedValue z c.length = t / r := by
      simpa only [c,← hrPow,t] using fixedValue_div_pow z timeClock (exponentClock e 1 accuracy)
    have hbound : |fixedValue z c.length| ≤ max T 1 := by
      rw [htime]
      exact divided_time_bound T t hT ht r hr
    obtain ⟨u,hu,heU⟩ := fA.correct a c z hbound
    obtain ⟨v,hv,heV⟩ := fB.correct a c z hbound
    refine ⟨NativeBlock.sumWord u v r, ?_, ?_⟩
    · have hf (f : Binary → Binary) : f (splitRequest 4 (repetitionClock e 1)
          (exponentClock e 1) (request accuracy timeClock (integerCodec.put z))) =
          f (request a c (integerCodec.put z)) := by
        simp only [splitRequest_encoded,a,c,rClock]
      unfold sumOutput
      rw [show sumOffset A B T = e from rfl]
      dsimp only
      rw [hf fA.output,hf fB.output,hu,hv,thenFreshOutput_encoded,request_clockField,
        repeatFreshOutput_encoded]
      rfl
    · rw [htime] at heU heV
      have hacc : tolerance a ≤ 1/((4*r*k:ℕ):ℝ) :=
        tolerance_callClock_le 4 rClock accuracy (by decide) hr
      have he := NativeBlock.sumWord_error A B hA hB t r hr (hsmall₀.trans hrGeR) u v _ _
        (approximates_mono heU hacc) (approximates_mono heV hacc)
      rw [sum_implementation_budget r k hr hk] at he
      apply approximates_mono he
      have hl : 2*(k:ℝ)*(3*t^2*(‖A‖+‖B‖)^2) ≤ (r:ℝ) := by
        calc
          _ = 6*(k:ℝ)*t^2*(‖A‖+‖B‖)^2 := by ring
          _ ≤ (r:ℝ) := hlarge₀.trans hrGeR
      have ha := sum_analytic_budget (3*t^2*(‖A‖+‖B‖)^2) (by positivity) r k hr hk hl
      change (1/(k:ℝ))/2+3*t^2*(‖A‖+‖B‖)^2/(r:ℝ) ≤ tolerance accuracy
      have htolerance : tolerance accuracy = 1/(k:ℝ) := by simp only [tolerance,k,Nat.cast_add,Nat.cast_one]
      rw [htolerance]
      linarith

def Family.add {A B : Operator (Bits n)} {T : ℝ} (hT : 0 ≤ T)
    (hA : A ∈ skewAdjoint (Operator (Bits n))) (hB : B ∈ skewAdjoint (Operator (Bits n)))
    (fA : Family G A (max T 1)) (fB : Family G B (max T 1)) : Family G (A+B) T where
  output := sumOutput fA fB
  bitPolyTime := bitPolyTime_sumOutput fA fB
  correct := sumOutput_correct hT hA hB fA fB

theorem Generator.add {A B : Operator (Bits n)} (hA : Generator G A) (hB : Generator G B) :
    Generator G (A+B) := by
  refine ⟨add_skewAdjoint A B hA.1 hB.1,?_⟩
  intro T hT
  obtain ⟨fA⟩ := hA.2 (max T 1) (by positivity)
  obtain ⟨fB⟩ := hB.2 (max T 1) (by positivity)
  exact ⟨Family.add hT hA.1 hB.1 fA fB⟩

end
end AdditiveDichotomyRebuild.NativeEffectiveCleanControl
