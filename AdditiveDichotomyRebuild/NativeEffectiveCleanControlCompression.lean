import AdditiveDichotomyRebuild.NativeEffectiveCleanControlSum
import AdditiveDichotomyRebuild.NativePolynomialCleanCompression

/-! Effective computational compression uses the same actual repetition
clock as the sum program. Every repeated block carries the full native
auxiliary input and output labels. -/
namespace AdditiveDichotomyRebuild.NativeEffectiveCleanControl

open GateSemantics ComputationalBitModel WeakCompressionBounds
open NativeFreshAncillaComposition NativeEncodedCleanComposition
open NativePolynomialCleanControl NativePolynomialCleanCompression AdmissibleLieClosureBudgets
open BinaryFixedComplexMatrix BinaryIntegerArithmetic BinaryDyadicFixedPrecision
open BinaryNaturalPower (pack)
open BinaryNaturalDivision (bitPolyTime_const)
open BinaryBranchingRecursion (bitPolyTime_pack)
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

variable {G : GateLibrary} {n q : ℕ}

def compressionOffset (A : Operator (Bits (n+q))) (T : ℝ) : ℕ :=
  Nat.clog 2 (sumCoefficient ‖A‖ T)

def compressionOutput {A : Operator (Bits (n+q))} {T : ℝ}
    (a : Bits q) (f : Family G A (max T 1)) (bits : Binary) : Binary :=
  let e := compressionOffset A T
  let r := repetitionClock e 1
  let input := splitRequest 4 r (exponentClock e 1) bits
  repeatFreshOutput G n (pack (r (clockField bits)) (compressOutput (pack (encodeBits a) (f.output input))))

theorem bitPolyTime_compressionOutput {A : Operator (Bits (n+q))} {T : ℝ}
    (a : Bits q) (f : Family G A (max T 1)) :
    BitPolyTime (compressionOutput (n := n) a f) := by
  let e := compressionOffset A T
  have hr := bitPolyTime_repetitionClock e 1
  have hi := bitPolyTime_splitRequest 4 hr (bitPolyTime_exponentClock e 1)
  have hc := bitPolyTime_compressOutput.comp
    (bitPolyTime_pack (bitPolyTime_const (encodeBits a)) (f.bitPolyTime.comp hi))
  unfold compressionOutput
  simpa only [Function.comp_def,e] using (bitPolyTime_repeatFreshOutput G n).comp
    (bitPolyTime_pack (hr.comp bitPolyTime_clockField) hc)

def Family.compress {A : Operator (Bits (n+q))} {T : ℝ}
    (a : Bits q) (hT : 0 ≤ T) (hA : A ∈ skewAdjoint (Operator (Bits (n+q))))
    (f : Family G A (max T 1)) :
    Family G (compression (computationalEmbedding a) (operatorSplitEquiv n q A)) T where
  output := compressionOutput a f
  bitPolyTime := bitPolyTime_compressionOutput a f
  correct := by
    intro accuracy timeClock z ht
    let t := fixedValue z timeClock.length
    let k := accuracy.length+1
    let e := compressionOffset A T
    let rClock := repetitionClock e 1 accuracy
    let r := rClock.length
    let acc := callClock 4 rClock accuracy
    let clock := timeClock ++ exponentClock e 1 accuracy
    have hk : 0 < k := Nat.succ_pos _
    obtain ⟨hr₀,hs₀,hl₀⟩ := sum_schedule_conditions ‖A‖ T t (norm_nonneg _) hT ht k hk
    have hrGe : sumCoefficient ‖A‖ T * k ≤ r := by
      simpa only [r,rClock,e,compressionOffset,k,pow_one] using
        sufficient_repetitions (sumCoefficient ‖A‖ T) 1 accuracy
    have hr := hr₀.trans_le hrGe
    have hrGeR : ((sumCoefficient ‖A‖ T * k : ℕ):ℝ) ≤ r := by exact_mod_cast hrGe
    have hrPow : (r:ℝ) = (2:ℝ)^(exponentClock e 1 accuracy).length := by
      simp only [r,rClock,repetitionClock_length,Nat.cast_pow,Nat.cast_ofNat]
    have htime : fixedValue z clock.length = t / r := by
      simpa only [clock,← hrPow,t] using fixedValue_div_pow z timeClock (exponentClock e 1 accuracy)
    have hbound : |fixedValue z clock.length| ≤ max T 1 := by
      rw [htime]
      exact divided_time_bound T t hT ht r hr
    obtain ⟨u,hu,he⟩ := f.correct acc clock z hbound
    refine ⟨(NativeBlock.compress a u).repeatFresh r,?_,?_⟩
    · have hs : splitRequest 4 (repetitionClock e 1) (exponentClock e 1)
          (request accuracy timeClock (integerCodec.put z)) =
            request acc clock (integerCodec.put z) := by
        simp only [splitRequest_encoded,acc,clock,rClock]
      unfold compressionOutput
      rw [show compressionOffset A T = e from rfl]
      dsimp only
      rw [hs,hu,compressOutput_encoded,request_clockField,repeatFreshOutput_encoded]
    · rw [htime] at he
      have hs : |t| * ‖operatorSplitEquiv n q A‖ ≤ (r:ℝ) := by
        simpa only [operatorSplitEquiv_norm] using hs₀.trans hrGeR
      have hacc : tolerance acc ≤ 1/((4*r*k:ℕ):ℝ) :=
        tolerance_callClock_le 4 rClock accuracy (by decide) hr
      have he' := NativeBlock.repeated_compress_approx a u (operatorSplitEquiv n q A)
        (operatorSplitEquiv_skewAdjoint n q A hA) t r hr hs (1/((4*r*k:ℕ):ℝ))
        (split_approximates u A (t / r) _ (approximates_mono he hacc))
      apply approximates_mono he'
      simp only [operatorSplitEquiv_norm]
      simpa only [tolerance,k,Nat.cast_add,Nat.cast_one] using
        compression_accuracy_budget ‖A‖ t r k hr hk (hl₀.trans hrGeR)

theorem Generator.compress {A : Operator (Bits (n+q))}
    (a : Bits q) (h : Generator G A) :
    Generator G (compression (computationalEmbedding a) (operatorSplitEquiv n q A)) := by
  refine ⟨compression_skewAdjoint _ _ (operatorSplitEquiv_skewAdjoint n q A h.1),?_⟩
  intro T hT
  obtain ⟨f⟩ := h.2 (max T 1) (by positivity)
  exact ⟨Family.compress a hT h.1 f⟩

end
end AdditiveDichotomyRebuild.NativeEffectiveCleanControl
