import AdditiveDichotomyRebuild.NativeEffectiveCleanControlSum
import AdditiveDichotomyRebuild.NativeEffectiveCleanControlTime
import AdditiveDichotomyRebuild.NativeEffectiveCleanControlSqrt

/-! The signed Lie bracket program computes the two square-root times,
invokes the positive native programs at both signs independently, and
retains their physical circuit descriptions in the correct order. -/
namespace AdditiveDichotomyRebuild.NativeEffectiveCleanControl

open GateSemantics ComputationalBitModel WeakCompressionBounds GroupCommutatorBounds
open NativeFreshAncillaComposition NativeEncodedCleanComposition
open NativePolynomialCleanControl AdmissibleLieClosureBudgets
open BinaryBlockDecoderMachine BinarySecondBlockDecoder BinaryFixedComplexMatrix
open BinaryIntegerArithmetic BinaryDyadicFixedPrecision BinaryConditionalMachine
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)
open BinaryBranchingRecursion (bitPolyTime_pack)
open BinaryComplexRationalArithmetic (negateFunction bitPolyTime_negateFunction negateFunction_formula)
open BinaryIntegerPolynomial (partsValue_integerCodec_put)
open NativePerfectCorrectionTimes (dyadicNumerator)
open FixedMatrixLogPrecision (δ)
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000

variable {G : GateLibrary} {n : ℕ}

def bracketOffset (A B : Operator (Bits n)) (T : ℝ) : ℕ :=
  Nat.clog 2 (bracketCoefficient (‖A‖+‖B‖) T)

def bracketTimeMultiplier (A B : Operator (Bits n)) : ℕ := 32*(⌈‖A‖+‖B‖⌉₊+1)

def bracketRootRequest (A B : Operator (Bits n)) (T : ℝ) : Binary → Binary :=
  splitRequest (bracketTimeMultiplier A B) (repetitionClock (bracketOffset A B T) 2)
    (exponentClock (bracketOffset A B T) 2)

theorem bitPolyTime_bracketRootRequest (A B : Operator (Bits n)) (T : ℝ) :
    BitPolyTime (bracketRootRequest A B T) :=
  bitPolyTime_splitRequest _ (bitPolyTime_repetitionClock _ _) (bitPolyTime_exponentClock _ _)

def signedNumerator (negative : Bool) : Binary → Binary :=
  if negative then negateFunction id else id

theorem bitPolyTime_signedNumerator (negative : Bool) : BitPolyTime (signedNumerator negative) := by
  cases negative
  · exact bitPolyTime_id
  · exact bitPolyTime_negateFunction bitPolyTime_id

theorem signedNumerator_encoded (negative : Bool) (z : ℤ) :
    signedNumerator negative (integerCodec.put z) = integerCodec.put (if negative then -z else z) := by
  cases negative
  · rfl
  · change negateFunction id (integerCodec.put z) = integerCodec.put (-z)
    rw [negateFunction_formula,id_eq,partsValue_integerCodec_put]

def bracketRequest (A B : Operator (Bits n)) (T : ℝ) (negative : Bool) (bits : Binary) : Binary :=
  let root := rootOutput (bracketRootRequest A B T bits)
  request (callClock 16 (repetitionClock (bracketOffset A B T) 2 (clockField bits)) (clockField bits))
    (firstPayload root) (signedNumerator negative (secondPayload root))

theorem bitPolyTime_bracketRequest (A B : Operator (Bits n)) (T : ℝ) (negative : Bool) :
    BitPolyTime (bracketRequest A B T negative) := by
  have hr := bitPolyTime_rootOutput.comp (bitPolyTime_bracketRootRequest A B T)
  have hc := bitPolyTime_callClock 16
    ((bitPolyTime_repetitionClock (bracketOffset A B T) 2).comp bitPolyTime_clockField) bitPolyTime_clockField
  unfold bracketRequest request BinaryNativeWordFlow.flowRequest
  simpa only [Function.comp_def] using bitPolyTime_pack hc
    (bitPolyTime_pack (bitPolyTime_firstPayload.comp hr)
      ((bitPolyTime_signedNumerator negative).comp (bitPolyTime_secondPayload.comp hr)))

theorem bracketRequest_encoded (A B : Operator (Bits n)) (T : ℝ) (negative : Bool)
    (accuracy timeClock : Binary) (z : ℤ) :
    let e := bracketOffset A B T
    let reps := repetitionClock e 2 accuracy
    let source := timeClock ++ exponentClock e 2 accuracy
    let p := callClock (bracketTimeMultiplier A B) reps accuracy
    let q := dyadicNumerator (BinaryFixedPrecisionSignedRoot.positiveData z source.length p.length)
    bracketRequest A B T negative (request accuracy timeClock (integerCodec.put z)) =
      request (callClock 16 reps accuracy) (List.replicate (rootExponent p source) true)
        (integerCodec.put (if negative then -q else q)) := by
  simp only [bracketRequest,bracketRootRequest,splitRequest_encoded,request_clockField]
  have hr := rootOutput_encoded (callClock (bracketTimeMultiplier A B)
      (repetitionClock (bracketOffset A B T) 2 accuracy) accuracy)
    (timeClock ++ exponentClock (bracketOffset A B T) 2 accuracy) z
  change rootOutput (request _ _ _) = _ at hr
  rw [hr,firstPayload_pack,secondPayload_pack,signedNumerator_encoded]

def commutatorOutput (n : ℕ) (u v um vm : Binary) : Binary :=
  thenFreshOutput n (pack vm (thenFreshOutput n (pack um (thenFreshOutput n (pack v u)))))

theorem bitPolyTime_commutatorOutput (n : ℕ) {u v um vm : Binary → Binary}
    (hu : BitPolyTime u) (hv : BitPolyTime v) (hum : BitPolyTime um) (hvm : BitPolyTime vm) :
    BitPolyTime (fun bits => commutatorOutput n (u bits) (v bits) (um bits) (vm bits)) := by
  let hf := bitPolyTime_thenFreshOutput n
  unfold commutatorOutput
  simpa only [Function.comp_def] using hf.comp
    (bitPolyTime_pack hvm (hf.comp (bitPolyTime_pack hum (hf.comp (bitPolyTime_pack hv hu)))))

theorem commutatorOutput_encoded (u v um vm : NativeBlock G n) :
    commutatorOutput n (encodeBlock u) (encodeBlock v) (encodeBlock um) (encodeBlock vm) =
      encodeBlock (NativeBlock.commutatorWord u v um vm) := by
  simp only [commutatorOutput,thenFreshOutput_encoded,NativeBlock.commutatorWord,NativeBlock.mul]

def negativeBit (bits : Binary) : Bool := decide (partsValue (rightField bits) < 0)

theorem bitPolyTime_negativeBit : BitPolyTime (fun bits => [negativeBit bits]) := by
  simpa only [Function.comp_def,negativeBit,RationalToDyadic.signPayload_formula] using
    RationalToDyadic.bitPolyTime_signPayload.comp bitPolyTime_rightField

def orientedBracket (n : ℕ) (u v um vm : Binary → Binary) (bits : Binary) : Binary :=
  if negativeBit bits then commutatorOutput n (v bits) (u bits) (vm bits) (um bits)
  else commutatorOutput n (u bits) (v bits) (um bits) (vm bits)

theorem bitPolyTime_orientedBracket (n : ℕ) {u v um vm : Binary → Binary}
    (hu : BitPolyTime u) (hv : BitPolyTime v) (hum : BitPolyTime um) (hvm : BitPolyTime vm) :
    BitPolyTime (orientedBracket n u v um vm) :=
  bitPolyTime_negativeBit.cond (bitPolyTime_commutatorOutput n hv hu hvm hum)
    (bitPolyTime_commutatorOutput n hu hv hum hvm)

def bracketOutput {A B : Operator (Bits n)} {T : ℝ}
    (fA : Family G A (max T 1)) (fB : Family G B (max T 1)) (bits : Binary) : Binary :=
  let positive := bracketRequest A B T false
  let negative := bracketRequest A B T true
  let word := orientedBracket n (fA.output ∘ positive) (fB.output ∘ positive)
    (fA.output ∘ negative) (fB.output ∘ negative) bits
  repeatFreshOutput G n (pack (repetitionClock (bracketOffset A B T) 2 (clockField bits)) word)

theorem bitPolyTime_bracketOutput {A B : Operator (Bits n)} {T : ℝ}
    (fA : Family G A (max T 1)) (fB : Family G B (max T 1)) :
    BitPolyTime (bracketOutput fA fB) := by
  let hp := bitPolyTime_bracketRequest A B T false
  let hm := bitPolyTime_bracketRequest A B T true
  have hw := bitPolyTime_orientedBracket n (fA.bitPolyTime.comp hp) (fB.bitPolyTime.comp hp)
    (fA.bitPolyTime.comp hm) (fB.bitPolyTime.comp hm)
  have hc := (bitPolyTime_repetitionClock (bracketOffset A B T) 2).comp bitPolyTime_clockField
  unfold bracketOutput
  simpa only [Function.comp_def] using (bitPolyTime_repeatFreshOutput G n).comp (bitPolyTime_pack hc hw)

private theorem root_precision_budget (C r k : ℕ) (hC : 0 < C) (hr : 0 < r) (hk : 0 < k)
    (L : ℝ) (hL : 0 ≤ L) (hLC : L ≤ C) :
    δ (32*C*r*k)*L ≤ 1/(32*(r:ℝ)*k) := by
  let p := 32*C*r*k
  have hp : 0 < p := by dsimp only [p]; positivity
  have hpR : (0:ℝ)<p := by exact_mod_cast hp
  have hpow : (p:ℝ) ≤ (2:ℝ)^p := by exact_mod_cast (Nat.lt_two_pow_self (n := p)).le
  have hd : δ p ≤ 1/(p:ℝ) := one_div_le_one_div_of_le hpR hpow
  calc
    δ p * L ≤ (1/(p:ℝ))*(C:ℝ) := mul_le_mul hd hLC hL (by positivity)
    _ = _ := by
      have hc : (C:ℝ) ≠ 0 := by exact_mod_cast hC.ne'
      have hr' : (r:ℝ) ≠ 0 := by exact_mod_cast hr.ne'
      have hk' : (k:ℝ) ≠ 0 := by exact_mod_cast hk.ne'
      simp only [p,Nat.cast_mul,Nat.cast_ofNat]
      field_simp

private theorem one_call_budget (r k : ℕ) (hr : 0 < r) (hk : 0 < k) :
    1/((16*r*k:ℕ):ℝ)+2*(1/(32*(r:ℝ)*k)) = 1/((8*r*k:ℕ):ℝ) ∧
      1/(32*(r:ℝ)*k) ≤ 1 := by
  have hr' : (r:ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  have hk' : (k:ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  refine ⟨?_,?_⟩
  · push_cast
    field_simp
    norm_num
  · have hrR : (1:ℝ) ≤ r := by exact_mod_cast hr
    have hkR : (1:ℝ) ≤ k := by exact_mod_cast hk
    apply (div_le_one (by positivity)).2
    nlinarith [mul_nonneg (sub_nonneg.mpr hrR) (sub_nonneg.mpr hkR)]

private theorem accurate_bracket_call {Y : Operator (Bits n)} (hY : Y ∈ skewAdjoint (Operator (Bits n)))
    (u : NativeBlock G n) (a : Binary) (s t : ℝ) (rClock accuracy : Binary)
    (hr : 0 < rClock.length) (ha : a = callClock 16 rClock accuracy)
    (hclose : |s-t| * ‖Y‖ ≤ 1/(32*(rClock.length:ℝ)*(accuracy.length+1)))
    (hu : u.Approximates (NormedSpace.exp (s • Y)) (tolerance a)) :
    u.Approximates (NormedSpace.exp (t • Y)) (1/((8*rClock.length*(accuracy.length+1):ℕ):ℝ)) := by
  obtain ⟨hbudget,hsmall⟩ := one_call_budget rClock.length (accuracy.length+1) hr (by omega)
  have hsmall' : 1/(32*(rClock.length:ℝ)*(accuracy.length+1)) ≤ 1 := by
    simpa only [Nat.cast_add,Nat.cast_one] using hsmall
  apply approximates_mono (approximates_of_time_error Y hY u s t _ hu (hclose.trans hsmall'))
  have htol := tolerance_callClock_le 16 rClock accuracy (by decide) hr
  rw [ha]
  apply (add_le_add htol (mul_le_mul_of_nonneg_left hclose (by norm_num : (0:ℝ)≤2))).trans_eq
  simpa only [Nat.cast_add,Nat.cast_one] using hbudget

theorem bracketOutput_correct {A B : Operator (Bits n)} {T : ℝ} (hT : 0 ≤ T)
    (hA : A ∈ skewAdjoint (Operator (Bits n))) (hB : B ∈ skewAdjoint (Operator (Bits n)))
    (fA : Family G A (max T 1)) (fB : Family G B (max T 1))
    (accuracy timeClock : Binary) (z : ℤ) (ht : |fixedValue z timeClock.length| ≤ T) :
    ∃ u : NativeBlock G n,
      bracketOutput fA fB (request accuracy timeClock (integerCodec.put z)) = encodeBlock u ∧
      u.Approximates (NormedSpace.exp (fixedValue z timeClock.length • bracket A B)) (tolerance accuracy) := by
  let t := fixedValue z timeClock.length
  let k := accuracy.length+1
  let e := bracketOffset A B T
  let rClock := repetitionClock e 2 accuracy
  let r := rClock.length
  let a := callClock 16 rClock accuracy
  let c := timeClock ++ exponentClock e 2 accuracy
  let p := callClock (bracketTimeMultiplier A B) rClock accuracy
  let sourceClock := List.replicate (rootExponent p c) true
  let q := dyadicNumerator (BinaryFixedPrecisionSignedRoot.positiveData z c.length p.length)
  let s := fixedValue q sourceClock.length
  let S := Real.sqrt (|t| / r)
  have hk : 0 < k := Nat.succ_pos _
  obtain ⟨hr₀,hsmall₀,hlarge₀⟩ :=
    bracket_schedule_conditions (‖A‖+‖B‖) T t (by positivity) hT ht k hk
  have hrGe : bracketCoefficient (‖A‖+‖B‖) T * k^2 ≤ r := by
    simpa only [r,rClock,e,bracketOffset,k] using
      sufficient_repetitions (bracketCoefficient (‖A‖+‖B‖) T) 2 accuracy
  have hr := hr₀.trans_le hrGe
  have hrGeR : ((bracketCoefficient (‖A‖+‖B‖) T*k^2:ℕ):ℝ) ≤ r := by exact_mod_cast hrGe
  have hrPow : (r:ℝ) = (2:ℝ)^(exponentClock e 2 accuracy).length := by
    simp only [r,rClock,repetitionClock_length,Nat.cast_pow,Nat.cast_ofNat]
  have htime : fixedValue z c.length = t / r := by
    simpa only [c,← hrPow,t] using fixedValue_div_pow z timeClock (exponentClock e 2 accuracy)
  have hrR : (0:ℝ) < r := by exact_mod_cast hr
  have hroot : 0 ≤ s ∧ s ≤ S ∧ |s-S| ≤ δ p.length := by
    have he := rootOutput_time_error p c z
    simpa only [s,q,sourceClock,List.length_replicate,S,htime,abs_div,abs_of_pos hrR] using he
  have hs : |fixedValue q sourceClock.length| ≤ max T 1 := by
    change |s| ≤ _
    rw [abs_of_nonneg hroot.1]
    exact hroot.2.1.trans ((le_abs_self S).trans (sqrt_time_bound T t hT ht r hr))
  have hneg : fixedValue (-q) sourceClock.length = -s := by
    simp only [fixedValue,Int.cast_neg,neg_div,s]
  have hsm : |fixedValue (-q) sourceClock.length| ≤ max T 1 := by rw [hneg,abs_neg]; exact hs
  obtain ⟨u,hu,hU⟩ := fA.correct a sourceClock q hs
  obtain ⟨v,hv,hV⟩ := fB.correct a sourceClock q hs
  obtain ⟨um,hum,hUm⟩ := fA.correct a sourceClock (-q) hsm
  obtain ⟨vm,hvm,hVm⟩ := fB.correct a sourceClock (-q) hsm
  refine ⟨NativeBlock.signedBracketWord u v um vm t r,?_,?_⟩
  · have hp := bracketRequest_encoded A B T false accuracy timeClock z
    have hm := bracketRequest_encoded A B T true accuracy timeClock z
    change bracketRequest A B T false (request accuracy timeClock (integerCodec.put z)) =
      request a sourceClock (integerCodec.put q) at hp
    change bracketRequest A B T true (request accuracy timeClock (integerCodec.put z)) =
      request a sourceClock (integerCodec.put (-q)) at hm
    unfold bracketOutput orientedBracket
    simp only [Function.comp_apply,hp,hm,hu,hv,hum,hvm,commutatorOutput_encoded,
      request_clockField]
    have hbit : negativeBit (request accuracy timeClock (integerCodec.put z)) = decide (t<0) := by
      have he : t < 0 ↔ z < 0 := by
        change (z:ℝ)/(2:ℝ)^timeClock.length < 0 ↔ z < 0
        rw [div_lt_iff₀ (by positivity),zero_mul]
        exact_mod_cast Iff.rfl
      simp only [negativeBit,request,BinaryNativeWordFlow.flowRequest,rightField,
        secondPayload_pack,partsValue_integerCodec_put,he]
    rw [hbit]
    by_cases ht' : t < 0
    · simp only [ht',decide_true,ite_true,NativeBlock.signedBracketWord,ite_eq_right (not_le_of_gt ht'),
        repeatFreshOutput_encoded,r,rClock,e]
    · simp only [ht',decide_false,Bool.false_eq_true,ite_false,NativeBlock.signedBracketWord,
        ite_eq_left (le_of_not_gt ht'),repeatFreshOutput_encoded,r,rClock,e]
  · let C := ⌈‖A‖+‖B‖⌉₊+1
    have hC : 0 < C := Nat.succ_pos _
    have hCA : ‖A‖ ≤ (C:ℝ) := by
      have h := Nat.le_ceil (‖A‖+‖B‖)
      simp only [C,Nat.cast_add,Nat.cast_one]
      linarith [norm_nonneg B]
    have hCB : ‖B‖ ≤ (C:ℝ) := by
      have h := Nat.le_ceil (‖A‖+‖B‖)
      simp only [C,Nat.cast_add,Nat.cast_one]
      linarith [norm_nonneg A]
    have hpEq : p.length = 32*C*r*k := by
      simp only [p,callClock_length,bracketTimeMultiplier,C,r,k]
    have hclose (Y : Operator (Bits n)) (hY : ‖Y‖ ≤ (C:ℝ)) :
        |s-S| * ‖Y‖ ≤ 1/(32*(r:ℝ)*(accuracy.length+1)) := by
      have hd := root_precision_budget C r k hC hr hk ‖Y‖ (norm_nonneg _) hY
      rw [← hpEq] at hd
      apply (mul_le_mul_of_nonneg_right hroot.2.2 (norm_nonneg _)).trans
      simpa only [k,Nat.cast_add,Nat.cast_one] using hd
    have hAerr := accurate_bracket_call hA u a s S rClock accuracy hr rfl (hclose A hCA) hU
    have hBerr := accurate_bracket_call hB v a s S rClock accuracy hr rfl (hclose B hCB) hV
    have hminus : -s - -S = -(s-S) := by ring
    rw [hneg] at hUm hVm
    have hAmerr := accurate_bracket_call hA um a (-s) (-S) rClock accuracy hr rfl
      (by rw [hminus,abs_neg]; exact hclose A hCA) hUm
    have hBmerr := accurate_bracket_call hB vm a (-s) (-S) rClock accuracy hr rfl
      (by rw [hminus,abs_neg]; exact hclose B hCB) hVm
    have he := NativeBlock.signedBracketWord_error A B hA hB t r hr (hsmall₀.trans hrGeR)
      u v um vm (1/((8*r*k:ℕ):ℝ)) hAerr hBerr hAmerr hBmerr
    rw [bracket_implementation_budget r k hr hk] at he
    apply approximates_mono he
    have hlarge : (2*(k:ℝ)*(14 * |t| * Real.sqrt |t| * (‖A‖+‖B‖)^3))^2 ≤ (r:ℝ) := by
      convert hlarge₀.trans hrGeR using 1 <;> ring
    have hbudget := bracket_analytic_budget (14 * |t| * Real.sqrt |t| * (‖A‖+‖B‖)^3)
      (by positivity) r k hr hk hlarge
    have htolerance : tolerance accuracy = 1/(k:ℝ) := by simp only [tolerance,k,Nat.cast_add,Nat.cast_one]
    rw [htolerance]
    linarith

def Family.bracket {A B : Operator (Bits n)} {T : ℝ} (hT : 0 ≤ T)
    (hA : A ∈ skewAdjoint (Operator (Bits n))) (hB : B ∈ skewAdjoint (Operator (Bits n)))
    (fA : Family G A (max T 1)) (fB : Family G B (max T 1)) :
    Family G (GroupCommutatorBounds.bracket A B) T where
  output := bracketOutput fA fB
  bitPolyTime := bitPolyTime_bracketOutput fA fB
  correct := bracketOutput_correct hT hA hB fA fB

theorem Generator.bracket {A B : Operator (Bits n)} (hA : Generator G A) (hB : Generator G B) :
    Generator G (GroupCommutatorBounds.bracket A B) := by
  refine ⟨bracket_skewAdjoint A B hA.1 hB.1,?_⟩
  intro T hT
  obtain ⟨fA⟩ := hA.2 (max T 1) (by positivity)
  obtain ⟨fB⟩ := hB.2 (max T 1) (by positivity)
  exact ⟨Family.bracket hT hA.1 hB.1 fA fB⟩

end
end AdditiveDichotomyRebuild.NativeEffectiveCleanControl
