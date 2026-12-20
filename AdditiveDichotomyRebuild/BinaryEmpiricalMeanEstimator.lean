import AdditiveDichotomyRebuild.BinaryEmpiricalMeanEstimatorSum
import AdditiveDichotomyRebuild.RationalToDyadic
import AdditiveDichotomyRebuild.BinaryIntegerPolynomialSpecification

/-! Common-precision empirical means computed by actual finite bit
machines. Input is `pack precisionClock (pack sampleStream countClock)`.
Each framed sample contains an accepted integer numerator, interpreted at
the shared precision. Both clocks are physically unary. -/
namespace AdditiveDichotomyRebuild.BinaryEmpiricalMeanEstimator

open ComputationalBitModel Computability BinaryIntegerArithmetic
open BinaryBlockDecoderMachine BinarySecondBlockDecoder
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack productPayload_pack)
open BinaryNaturalDivision (bitPolyTime_const)
open BinaryIntegerPolynomial (partsValue_integerCodec_put)

set_option backward.isDefEq.respectTransparency false

def precisionClock (bits : Binary) : Binary := firstPayload bits
def sampleStream (bits : Binary) : Binary := firstPayload (secondPayload bits)
def countClock (bits : Binary) : Binary := secondPayload (secondPayload bits)

theorem bitPolyTime_precisionClock : BitPolyTime precisionClock := bitPolyTime_firstPayload
theorem bitPolyTime_sampleStream : BitPolyTime sampleStream :=
  bitPolyTime_firstPayload.comp bitPolyTime_secondPayload
theorem bitPolyTime_countClock : BitPolyTime countClock :=
  bitPolyTime_secondPayload.comp bitPolyTime_secondPayload

def denominatorPayload (bits : Binary) : Binary :=
  BinaryNaturalMultiplication.productPayload
    (pack (RationalToDyadic.lengthPayload (countClock bits))
      (BinaryNaturalPower.powerPayload (pack (encodeNat 2) (precisionClock bits))))

theorem bitPolyTime_denominatorPayload : BitPolyTime denominatorPayload := by
  have hN := RationalToDyadic.bitPolyTime_lengthPayload.comp bitPolyTime_countClock
  have hM := BinaryNaturalPower.bitPolyTime_powerPayload.comp
    ((bitPolyTime_const (encodeNat 2)).pair bitPolyTime_precisionClock)
  unfold denominatorPayload
  simpa only [Function.comp_def, pack, binaryCodec] using
    BinaryNaturalMultiplication.bitPolyTime_productPayload.comp (hN.pair hM)

theorem denominatorPayload_formula (bits : Binary) :
    denominatorPayload bits =
      encodeNat ((countClock bits).length * 2 ^ (precisionClock bits).length) := by
  simp only [denominatorPayload, productPayload_pack, RationalToDyadic.lengthPayload_formula,
    BinaryNaturalPower.powerPayload_formula, firstPayload_pack, secondPayload_pack,
    decode_encodeNat]

def fractionInput (bits : Binary) : Binary :=
  sumStream (sampleStream bits) ++
    (block (denominatorPayload bits) ++ block (precisionClock bits))

theorem bitPolyTime_fractionInput : BitPolyTime fractionInput := by
  have hs : BitPolyTime (fun bits => sumStream (sampleStream bits)) := by
    simpa only [Function.comp_def] using bitPolyTime_sumStream.comp bitPolyTime_sampleStream
  have hd : BitPolyTime (fun bits => block (denominatorPayload bits)) := by
    simpa only [Function.comp_def] using
      BinaryCodecMachine.bitPolyTime_block.comp bitPolyTime_denominatorPayload
  have hm : BitPolyTime (fun bits => block (precisionClock bits)) := by
    simpa only [Function.comp_def] using
      BinaryCodecMachine.bitPolyTime_block.comp bitPolyTime_precisionClock
  unfold fractionInput
  exact hs.append (hd.append hm)

def output (bits : Binary) : Binary :=
  if countClock bits = [] then dyadicCodec.put (false, 0, 0)
  else RationalToDyadic.output (fractionInput bits)

/-- An actual polynomial-time algorithm on every raw bitstring. Neither
the sample count nor the precision is treated as an uncharged binary loop. -/
theorem bitPolyTime_output : BitPolyTime output := by
  unfold output
  have hp := BinaryConditionalMachine.bitPolyTime_eq_nil.comp bitPolyTime_countClock
  simpa only [Function.comp_def] using hp.ite
    (bitPolyTime_const (dyadicCodec.put (false, 0, 0)))
    (RationalToDyadic.bitPolyTime_output.comp bitPolyTime_fractionInput)

def meanApproximation (zs : List ℤ) (M N : ℕ) : ComputationalBitModel.Dyadic :=
  if N = 0 then (false, 0, 0)
  else RationalToDyadic.approximation zs.sum (N * 2 ^ M) M

theorem fractionInput_correct (bits : Binary) (items : List Binary) (zs : List ℤ)
    (hs : sampleStream bits = BinaryFramedListFold.stream items)
    (hz : List.Forall₂ (fun item z => ∃ tail, integerCodec.get item = some (z, tail)) items zs) :
    fractionInput bits = integerCodec.put zs.sum ++
      (natCodec.put ((countClock bits).length * 2 ^ (precisionClock bits).length) ++
        block (precisionClock bits)) := by
  rw [fractionInput, hs, sumStream_accepted items zs hz, denominatorPayload_formula]
  rfl

/-- Prefix acceptance permits noncanonical magnitude payloads, negative
zero, arbitrary suffixes inside samples, and arbitrary outer suffixes. -/
theorem output_correct (bits : Binary) (items : List Binary) (zs : List ℤ)
    (hs : sampleStream bits = BinaryFramedListFold.stream items)
    (hz : List.Forall₂ (fun item z => ∃ tail, integerCodec.get item = some (z, tail)) items zs) :
    output bits = dyadicCodec.put
      (meanApproximation zs (precisionClock bits).length (countClock bits).length) := by
  by_cases hN : countClock bits = []
  · simp only [output, hN, ite_true, List.length_nil, meanApproximation]
  · have hpos : 0 < (countClock bits).length * 2 ^ (precisionClock bits).length := by
      exact Nat.mul_pos (List.length_pos_iff.mpr hN) (pow_pos (by decide) _)
    have hnz : (countClock bits).length ≠ 0 := (List.length_pos_iff.mpr hN).ne'
    rw [output, ite_eq_right hN, fractionInput_correct bits items zs hs hz]
    simp only [meanApproximation, hnz, ite_false]
    exact RationalToDyadic.output_accepted_exact _ _ _ [] zs.sum _ (precisionClock bits)
      (integerCodec.get_put _ _) (natCodec.get_put _ _)
      (by simpa using readBlock_block_append (precisionClock bits) []) hpos

theorem output_on_encoded (clock count : Binary) (zs : List ℤ) :
    output (pack clock (pack (BinaryFramedListFold.stream (zs.map integerCodec.put)) count)) =
      dyadicCodec.put (meanApproximation zs clock.length count.length) := by
  have hz : List.Forall₂
      (fun item z => ∃ tail, integerCodec.get item = some (z, tail))
      (zs.map integerCodec.put) zs := by
    induction zs with
    | nil => exact .nil
    | cons z zs ih => exact .cons ⟨[], by simpa using integerCodec.get_put z []⟩ ih
  simpa only [precisionClock, sampleStream, countClock, firstPayload_pack, secondPayload_pack]
    using output_correct
      (pack clock (pack (BinaryFramedListFold.stream (zs.map integerCodec.put)) count))
      _ zs (by simp [sampleStream]) hz

theorem output_decodes (bits : Binary) (items : List Binary) (zs : List ℤ)
    (hs : sampleStream bits = BinaryFramedListFold.stream items)
    (hz : List.Forall₂ (fun item z => ∃ tail, integerCodec.get item = some (z, tail)) items zs) :
    dyadicCodec.decode (output bits) = some
      (meanApproximation zs (precisionClock bits).length (countClock bits).length) := by
  rw [output_correct bits items zs hs hz]
  exact dyadicCodec.decode_put _

/-- The decoded output approximates the exact shared-precision arithmetic
mean. An actual sample bank supplies `zs.length = countClock.length`. -/
theorem meanApproximation_error (zs : List ℤ) (M N : ℕ) (hN : 0 < N) :
    |(meanApproximation zs M N).value - (zs.sum : ℝ) / ((N : ℝ) * 2 ^ M)| ≤
      (2 : ℝ) ^ (-(M : ℤ)) := by
  rw [meanApproximation, ite_eq_right hN.ne']
  have h := RationalToDyadic.approximation_error_le zs.sum (N * 2 ^ M) M
    (Nat.mul_pos hN (pow_pos (by decide) _))
  simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using h

theorem output_error (bits : Binary) (items : List Binary) (zs : List ℤ)
    (hs : sampleStream bits = BinaryFramedListFold.stream items)
    (hz : List.Forall₂ (fun item z => ∃ tail, integerCodec.get item = some (z, tail)) items zs)
    (hN : 0 < (countClock bits).length) :
    ∃ d : ComputationalBitModel.Dyadic, dyadicCodec.decode (output bits) = some d ∧
      |d.value - (zs.sum : ℝ) /
        (((countClock bits).length : ℝ) * 2 ^ (precisionClock bits).length)| ≤
        (2 : ℝ) ^ (-((precisionClock bits).length : ℤ)) :=
  ⟨_, output_decodes bits items zs hs hz,
    meanApproximation_error zs _ _ hN⟩

@[simp] theorem meanApproximation_zero (zs : List ℤ) (M : ℕ) :
    meanApproximation zs M 0 = (false, 0, 0) := by simp [meanApproximation]

end AdditiveDichotomyRebuild.BinaryEmpiricalMeanEstimator
