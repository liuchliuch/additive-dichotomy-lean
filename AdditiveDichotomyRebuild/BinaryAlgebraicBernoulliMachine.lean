import AdditiveDichotomyRebuild.BinaryAlgebraicApproximation
import AdditiveDichotomyRebuild.BinaryFiniteCoinSamplingMachine
import AdditiveDichotomyRebuild.BinaryIntegerArithmeticParts

/-! An actual algebraic Bernoulli threshold program. The fixed algebraic
probability supplies its own proved approximation machine. The seed is
interpreted as an ordinary positional integer, never by the noncanonical
natural decoder. Comparison includes the zero threshold correctly.
Fixed probabilities zero and one are handled exactly by preprocessing. -/
namespace AdditiveDichotomyRebuild.BinaryAlgebraicBernoulli

open ComputationalBitModel Computability BinaryBlockDecoderMachine BinarySecondBlockDecoder
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)
open BinaryNaturalDivision (bitPolyTime_const sumPayload_pack compareBlocks_pack)
open BinaryAlgebraicApproximation
open BinaryFiniteCoinSampling (positionalPayload bitPolyTime_positionalPayload positionalPayload_formula
  highBitValue bitPolyTime_highBitValue highBitValue_formula)
noncomputable section
set_option backward.isDefEq.respectTransparency false

def approximation (p : ℝ) (hp : IsAlgebraic ℚ p) (precision : ℕ) : ComputationalBitModel.Dyadic :=
  codeApproximation (AlgebraicFixedRootCode.fixedRealCode p hp) precision

@[simp] theorem approximation_exponent (p : ℝ) (hp : IsAlgebraic ℚ p) (m : ℕ) :
    (approximation p hp m).2.2 = m+1 := rfl

theorem algebraicOutput_formula (p : ℝ) (hp : IsAlgebraic ℚ p) (clock : Binary) :
    algebraicOutput p hp clock = dyadicCodec.put (approximation p hp clock.length) :=
  codeOutput_formula _ clock

theorem approximation_error (p : ℝ) (hp : IsAlgebraic ℚ p) (m : ℕ) :
    |(approximation p hp m).value-p| ≤ (2:ℝ)^(-(m:ℤ)) :=
  dyadic_approximation_error_widthOffset _ p (AlgebraicFixedRootCode.fixedRealCode_valid p hp) m _
    (codeApproximation_midpoint_error _ m)

def threshold (p : ℝ) (hp : IsAlgebraic ℚ p) (m : ℕ) : ℕ :=
  if p = 0 then 0 else if p = 1 then 2^(m+1) else
    if (approximation p hp m).1 then 0 else (approximation p hp m).2.1

def thresholdPayload (p : ℝ) (hp : IsAlgebraic ℚ p) (clock : Binary) : Binary :=
  if p = 0 then encodeNat 0 else if p = 1 then highBitValue (clock ++ [true]) else
    BinaryIntegerArithmetic.positivePayload (algebraicOutput p hp clock)

theorem bitPolyTime_thresholdPayload (p : ℝ) (hp : IsAlgebraic ℚ p) :
    BitPolyTime (thresholdPayload p hp) := by
  classical
  by_cases h0 : p = 0
  · unfold thresholdPayload
    simpa only [h0,ite_true] using bitPolyTime_const (encodeNat 0)
  · by_cases h1 : p = 1
    · have h := bitPolyTime_highBitValue.comp (BinarySuffixMachine.bitPolyTime_append_fixed [true])
      unfold thresholdPayload
      simpa [h0,h1,Function.comp_def] using h
    · unfold thresholdPayload
      simpa only [h0,h1,ite_false,Function.comp_def] using
        BinaryIntegerArithmetic.bitPolyTime_positivePayload.comp (bitPolyTime_algebraicOutput p hp)

theorem positivePayload_dyadic (d : ComputationalBitModel.Dyadic) :
    BinaryIntegerArithmetic.positivePayload (dyadicCodec.put d) =
      encodeNat (if d.1 then 0 else d.2.1) := by
  have hf : firstPayload (dyadicCodec.put d) = [d.1] := by
    simp only [dyadicCodec,Codec.pair,binaryCodec,firstPayload_block_append]
  have hs : secondPayload (dyadicCodec.put d) = encodeNat d.2.1 := by
    simp only [dyadicCodec,Codec.pair,binaryCodec,natCodec,secondPayload,
      afterFirstBlock_block_append,firstPayload_block_append]
  rw [BinaryIntegerArithmetic.positivePayload_formula,hf,hs,decode_encodeNat]
  cases d.1 <;> simp [show decodeNat [false] = 2 from by decide,
    show decodeNat [true] = 1 from by decide]

theorem thresholdPayload_formula (p : ℝ) (hp : IsAlgebraic ℚ p) (clock : Binary) :
    thresholdPayload p hp clock = encodeNat (threshold p hp clock.length) := by
  classical
  unfold thresholdPayload threshold
  split_ifs <;> simp_all [highBitValue_formula,List.length_append,List.length_cons,List.length_nil,
    algebraicOutput_formula,positivePayload_dyadic]

def successorSeed (bits : Binary) : Binary :=
  BinaryNaturalAddition.sumPayload (pack (positionalPayload (secondPayload bits)) (encodeNat 1))

theorem bitPolyTime_successorSeed : BitPolyTime successorSeed := by
  unfold successorSeed
  simpa only [Function.comp_def,pack,binaryCodec] using BinaryNaturalAddition.bitPolyTime_sumPayload.comp
    ((bitPolyTime_positionalPayload.comp bitPolyTime_secondPayload).pair (bitPolyTime_const (encodeNat 1)))

def sampleOutput (p : ℝ) (hp : IsAlgebraic ℚ p) (bits : Binary) : Binary :=
  BinaryNaturalComparison.compareBlocks (pack (successorSeed bits) (thresholdPayload p hp (firstPayload bits)))

theorem bitPolyTime_sampleOutput (p : ℝ) (hp : IsAlgebraic ℚ p) : BitPolyTime (sampleOutput p hp) := by
  unfold sampleOutput
  simpa only [Function.comp_def,pack,binaryCodec] using BinaryNaturalComparison.bitPolyTime_compareBlocks.comp
    (bitPolyTime_successorSeed.pair ((bitPolyTime_thresholdPayload p hp).comp bitPolyTime_firstPayload))

def sampleBit (p : ℝ) (hp : IsAlgebraic ℚ p) (clock seed : Binary) : Bool :=
  decide (BinaryAdditionMachine.valueBits seed < threshold p hp clock.length)

/-- Exact operational meaning for every physical clock and seed word,
including mismatched lengths. -/
theorem sampleOutput_pack (p : ℝ) (hp : IsAlgebraic ℚ p) (clock seed : Binary) :
    sampleOutput p hp (pack clock seed) = [sampleBit p hp clock seed] := by
  simp only [sampleOutput,compareBlocks_pack,successorSeed,firstPayload_pack,secondPayload_pack,
    sumPayload_pack,positionalPayload_formula,thresholdPayload_formula,decode_encodeNat,sampleBit,
    Nat.add_one_le_iff]

@[simp] theorem threshold_zero (hp : IsAlgebraic ℚ (0:ℝ)) (m : ℕ) : threshold 0 hp m = 0 := by
  simp [threshold]

@[simp] theorem threshold_one (hp : IsAlgebraic ℚ (1:ℝ)) (m : ℕ) : threshold 1 hp m = 2^(m+1) := by
  simp [threshold]

theorem sampleOutput_zero (hp : IsAlgebraic ℚ (0:ℝ)) (clock seed : Binary) :
    sampleOutput 0 hp (pack clock seed) = [false] := by
  simp [sampleOutput_pack,sampleBit]

theorem sampleOutput_one (hp : IsAlgebraic ℚ (1:ℝ)) (clock seed : Binary)
    (hseed : seed.length = clock.length+1) : sampleOutput 1 hp (pack clock seed) = [true] := by
  have hv := BinaryNaturalPower.valueBits_lt_two_pow_length seed
  rw [hseed] at hv
  simp [sampleOutput_pack,sampleBit,hv]

end
end AdditiveDichotomyRebuild.BinaryAlgebraicBernoulli
