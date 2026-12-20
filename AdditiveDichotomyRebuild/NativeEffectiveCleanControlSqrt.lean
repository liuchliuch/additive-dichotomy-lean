import AdditiveDichotomyRebuild.NativeEffectiveCleanControlClocks
import AdditiveDichotomyRebuild.BinaryFixedPrecisionSignedRoot
import AdditiveDichotomyRebuild.NativePerfectCorrectionTimes

/-! Square-root times for the bracket formula. Decode the output exponent
against a physical cap derived from the original source and work clocks. -/
namespace AdditiveDichotomyRebuild.NativeEffectiveCleanControl

open ComputationalBitModel Computability BinaryIntegerArithmetic
open BinaryBlockDecoderMachine BinarySecondBlockDecoder
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)
open BinaryBranchingRecursion (bitPolyTime_pack)
open BinaryDyadicFixedPrecision (fixedValue)
open FixedMatrixLogPrecision (δ δ_eq_zpow)
open BinaryFixedPrecisionSignedRoot
open NativePerfectCorrectionTimes (dyadicNumerator dyadicNumerator_value)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

def rootOutput (bits : Binary) : Binary :=
  let q := positiveOutput bits
  let e := materializeCount
    (pack (BinaryDyadicArithmetic.exponentPayload q) (outputClock bits ++ sourceClock bits))
  pack e (RationalToDyadic.normalizedNumerator q)

theorem bitPolyTime_rootOutput : BitPolyTime rootOutput := by
  have hcap := bitPolyTime_outputClock.append bitPolyTime_sourceClock
  have hexp := BinaryDyadicArithmetic.bitPolyTime_exponentPayload.comp bitPolyTime_positiveOutput
  have hclock := bitPolyTime_materializeCount.comp (bitPolyTime_pack hexp hcap)
  have hnum := RationalToDyadic.bitPolyTime_normalizedNumerator.comp bitPolyTime_positiveOutput
  unfold rootOutput
  simpa only [Function.comp_def] using bitPolyTime_pack hclock hnum

def rootExponent (precision source : Binary) : ℕ :=
  BinaryDyadicSquareRoot.resultExponent (absoluteData 0 source.length) precision.length

theorem rootExponent_bound (precision source : Binary) :
    rootExponent precision source ≤ (precision ++ source).length := by
  simp only [rootExponent,BinaryDyadicSquareRoot.resultExponent,absoluteData,List.length_append]
  omega

private theorem dyadicExponent_encoded (d : ComputationalBitModel.Dyadic) :
    BinaryDyadicArithmetic.exponentPayload (dyadicCodec.put d) = encodeNat d.2.2 := by
  change secondPayload (afterFirstBlock (block [d.1] ++ pack (encodeNat d.2.1) (encodeNat d.2.2))) = _
  rw [afterFirstBlock_block_append,secondPayload_pack]

theorem rootOutput_encoded (precision source : Binary) (z : ℤ) :
    rootOutput (BinaryFixedPrecisionSignedRoot.request precision source (integerCodec.put z)) =
      pack (List.replicate (rootExponent precision source) true)
        (integerCodec.put (dyadicNumerator (positiveData z source.length precision.length))) := by
  have he : (positiveData z source.length precision.length).2.2 = rootExponent precision source := rfl
  have hq : positiveOutput (BinaryFixedPrecisionSignedRoot.request precision source (integerCodec.put z)) =
      dyadicCodec.put (positiveData z source.length precision.length) := by
    simpa only [BinaryFixedPrecisionSignedRoot.request,integerWord,outputClock,sourceClock,
      firstPayload_pack,secondPayload_pack,BinaryIntegerPolynomial.partsValue_integerCodec_put] using
      BinaryFixedPrecisionSignedRoot.positiveOutput_formula
        (BinaryFixedPrecisionSignedRoot.request precision source (integerCodec.put z))
  unfold rootOutput
  dsimp only
  rw [hq,dyadicExponent_encoded,
    RationalToDyadic.normalizedNumerator_formula]
  simp only [BinaryFixedPrecisionSignedRoot.request,outputClock,sourceClock,firstPayload_pack,
    secondPayload_pack,materializeCount_encoded,decode_encodeNat,he,
    min_eq_right (rootExponent_bound precision source),
    BinaryDyadicFixedPrecision.partsValue_dyadicCodec_put,dyadicNumerator]

private theorem approximation_le_target (d : ComputationalBitModel.Dyadic) (m : ℕ) :
    (BinaryDyadicSquareRoot.approximation d m).value ≤ BinaryDyadicSquareRoot.target d := by
  let N := BinaryDyadicSquareRoot.scaledRadicand d m
  let q : ℝ := 2^BinaryDyadicSquareRoot.resultExponent d m
  have hq : 0 < q := by dsimp [q]; positivity
  have hlo : (Nat.sqrt N : ℝ)^2 ≤ N := by exact_mod_cast Nat.sqrt_le' N
  have hs := BinaryDyadicSquareRoot.scaled_target_sq d m
  have hnonneg : 0 ≤ BinaryDyadicSquareRoot.target d * q :=
    mul_nonneg (Real.sqrt_nonneg _) hq.le
  have hv : (BinaryDyadicSquareRoot.approximation d m).value = (Nat.sqrt N : ℝ) / q := by
    simp only [BinaryDyadicSquareRoot.approximation,Dyadic.value,Bool.false_eq_true,ite_false,
      one_mul,N,q]
  rw [hv]
  apply (div_le_iff₀ hq).2
  change (BinaryDyadicSquareRoot.target d * q)^2 = (N:ℝ) at hs
  nlinarith [show (0:ℝ) ≤ Nat.sqrt N by positivity]

theorem rootOutput_time_error (precision source : Binary) (z : ℤ) :
    let t := fixedValue (dyadicNumerator (positiveData z source.length precision.length))
      (rootExponent precision source)
    let S := Real.sqrt (abs (fixedValue z source.length))
    0 ≤ t ∧ t ≤ S ∧ |t-S| ≤ δ precision.length := by
  let d := positiveData z source.length precision.length
  have he : d.2.2 = rootExponent precision source := rfl
  have hval := dyadicNumerator_value d
  rw [he] at hval
  dsimp only
  rw [show fixedValue (dyadicNumerator d) (rootExponent precision source) = d.value from hval]
  refine ⟨positiveData_nonnegative _ _ _,?_,?_⟩
  · have hh := approximation_le_target (absoluteData z source.length) precision.length
    simpa only [d,positiveData,BinaryDyadicSquareRoot.target,absoluteData_value,
      max_eq_right (abs_nonneg (fixedValue z source.length))] using hh
  · simpa only [δ_eq_zpow] using positiveData_error z source.length precision.length

end
end AdditiveDichotomyRebuild.NativeEffectiveCleanControl
