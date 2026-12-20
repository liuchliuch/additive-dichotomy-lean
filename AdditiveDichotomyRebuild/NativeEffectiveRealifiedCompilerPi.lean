import AdditiveDichotomyRebuild.BinaryEmpiricalMeanEstimatorSum
import AdditiveDichotomyRebuild.BinaryProductEndpointContextMap
import AdditiveDichotomyRebuild.NativeEncodedCleanCompositionRange
import AdditiveDichotomyRebuild.BinaryDyadicFixedPrecisionCore
import AdditiveDichotomyRebuild.RationalToDyadic
import Mathlib.Analysis.Real.Pi.Leibniz

/-! Actual integer arithmetic for a dyadic approximation to pi. Pairing
successive Leibniz terms leaves positive rational summands. Every term is
truncated by the existing certified finite division machine, and the
number of terms is the physical inverse-accuracy request plus one. -/
namespace AdditiveDichotomyRebuild.NativeEffectiveRealifiedCompiler

open ComputationalBitModel Computability BinaryIntegerArithmetic BinaryIntegerPolynomial
open BinaryBlockDecoderMachine BinarySecondBlockDecoder
open BinaryDyadicFixedPrecision (fixedValue)
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack productPayload_pack)
open BinaryNaturalDivision (bitPolyTime_const sumPayload_pack)
open BinaryNaturalAddition BinaryNaturalMultiplication BinaryBranchingRecursion
open NativeEncodedCleanComposition (wireRangeOutput bitPolyTime_wireRangeOutput wireRangeOutput_pack wireLabels)
open BinaryEmpiricalMeanEstimator (sumStream bitPolyTime_sumStream sumStream_stream)
open scoped BigOperators Topology

noncomputable section
set_option backward.isDefEq.respectTransparency false

def piPrecisionClock (bits : Binary) : Binary := bits ++ (bits ++ [true,true,true,true])

theorem bitPolyTime_piPrecisionClock : BitPolyTime piPrecisionClock := by
  unfold piPrecisionClock
  exact bitPolyTime_id.append (bitPolyTime_id.append (bitPolyTime_const _))

@[simp] theorem piPrecisionClock_length (bits : Binary) :
    (piPrecisionClock bits).length = 2*bits.length+4 := by
  simp [piPrecisionClock]
  omega

def piDenominator (j : ℕ) : ℕ := (4*j+1)*(4*j+3)

theorem piDenominator_pos (j : ℕ) : 0 < piDenominator j := by
  unfold piDenominator
  positivity

def piTermData (precision index : ℕ) : ℕ := 8 * 2^precision / piDenominator index

private def termLinear (c : ℕ) (bits : Binary) : Binary :=
  sumPayload (pack (productPayload (pack (encodeNat 4) (secondPayload bits))) (encodeNat c))

private theorem bitPolyTime_termLinear (c : ℕ) : BitPolyTime (termLinear c) := by
  have h := bitPolyTime_productPayload.comp
    (bitPolyTime_pack (bitPolyTime_const (encodeNat 4)) bitPolyTime_secondPayload)
  unfold termLinear
  simpa only [Function.comp_def] using bitPolyTime_sumPayload.comp
    (bitPolyTime_pack h (bitPolyTime_const _))

private def termDenominator (bits : Binary) : Binary :=
  productPayload (pack (termLinear 1 bits) (termLinear 3 bits))

private theorem bitPolyTime_termDenominator : BitPolyTime termDenominator := by
  unfold termDenominator
  simpa only [Function.comp_def] using bitPolyTime_productPayload.comp
    (bitPolyTime_pack (bitPolyTime_termLinear 1) (bitPolyTime_termLinear 3))

private theorem termDenominator_formula (bits : Binary) :
    termDenominator bits = encodeNat (piDenominator (decodeNat (secondPayload bits))) := by
  simp only [termDenominator, termLinear, productPayload_pack, sumPayload_pack,
    decode_encodeNat, piDenominator]

private def termInput (bits : Binary) : Binary :=
  integerCodec.put 8 ++ pack (termDenominator bits) (firstPayload bits)

private theorem bitPolyTime_termInput : BitPolyTime termInput :=
  (bitPolyTime_const _).append (bitPolyTime_pack bitPolyTime_termDenominator bitPolyTime_firstPayload)

private def termOutput (bits : Binary) : Binary :=
  pack [false] (RationalToDyadic.quotientPayload (termInput bits))

private theorem bitPolyTime_termOutput : BitPolyTime termOutput := by
  unfold termOutput
  simpa only [Function.comp_def] using bitPolyTime_pack (bitPolyTime_const _)
    (RationalToDyadic.bitPolyTime_quotientPayload.comp bitPolyTime_termInput)

private theorem termOutput_formula (clock : Binary) (j : ℕ) :
    termOutput (pack clock (encodeNat j)) = integerCodec.put (piTermData clock.length j : ℤ) := by
  let bits := termInput (pack clock (encodeNat j))
  have hnum := integerCodec_get_parts bits
    (pack (termDenominator (pack clock (encodeNat j))) clock) 8 (by
      simp only [bits, termInput, firstPayload_pack, Codec.get_put])
  have hden : decodeNat (RationalToDyadic.denominatorPayload bits) = piDenominator j := by
    simp only [RationalToDyadic.denominatorPayload, hnum.2, firstPayload_pack,
      termDenominator_formula, secondPayload_pack, decode_encodeNat]
  have hc : RationalToDyadic.precisionClock bits = clock := by
    simp only [RationalToDyadic.precisionClock, hnum.2, secondPayload_pack]
  change pack [false] (RationalToDyadic.quotientPayload bits) = _
  rw [RationalToDyadic.quotientPayload_formula bits (by rw [hden]; exact piDenominator_pos _),
    hnum.1, hden, hc, integerCodec_put]
  simp only [Int.natCast_nonneg, not_lt_of_ge, decide_false,
    Int.natAbs_natCast, piTermData]
  rfl

private def termIndices (bits : Binary) : Binary := wireRangeOutput (pack [] (bits ++ [true]))

private theorem bitPolyTime_termIndices : BitPolyTime termIndices := by
  unfold termIndices
  simpa only [Function.comp_def, id_eq] using bitPolyTime_wireRangeOutput.comp
    (bitPolyTime_pack (bitPolyTime_const []) (bitPolyTime_id.append (bitPolyTime_const [true])))

def piNumeratorOutput (bits : Binary) : Binary :=
  sumStream (BinaryProductEndpoint.ContextMap.output termOutput
    (pack (piPrecisionClock bits) (termIndices bits)))

theorem bitPolyTime_piNumeratorOutput : BitPolyTime piNumeratorOutput := by
  unfold piNumeratorOutput
  simpa only [Function.comp_def] using bitPolyTime_sumStream.comp
    ((BinaryProductEndpoint.ContextMap.bitPolyTime_output bitPolyTime_termOutput).comp
      (bitPolyTime_pack bitPolyTime_piPrecisionClock bitPolyTime_termIndices))

def piNumerator (count precision : ℕ) : ℤ :=
  ∑ j ∈ Finset.range count, (piTermData precision j : ℤ)

theorem piNumeratorOutput_formula (bits : Binary) :
    piNumeratorOutput bits =
      integerCodec.put (piNumerator (bits.length+1) (piPrecisionClock bits).length) := by
  simp only [piNumeratorOutput, termIndices, wireRangeOutput_pack, wireLabels, List.length_append,
    List.length_singleton, List.length_nil, zero_add, BinaryProductEndpoint.ContextMap.output_pack,
    sumStream_stream, List.map_ofFn, Function.comp_def, termOutput_formula, partsValue_integerCodec_put,
    List.sum_ofFn, piNumerator]
  simp only [Fin.val_cast]
  rw [Fin.sum_univ_eq_sum_range (fun j => (piTermData (piPrecisionClock bits).length j : ℤ))]

private def piTerm (j : ℕ) : ℝ := (8 : ℝ) / piDenominator j

private def piPairSum (count : ℕ) : ℝ := ∑ j ∈ Finset.range count, piTerm j

private theorem piPairSum_alternating (n : ℕ) :
    piPairSum n = 4 * (∑ j ∈ Finset.range (2*n), (-1 : ℝ)^j / (2*j+1)) := by
  induction n with
  | zero => simp [piPairSum]
  | succ n ih =>
    rw [piPairSum, Finset.sum_range_succ, ← piPairSum, ih,
      show 2*(n+1) = 2*n+1+1 by omega,
      Finset.sum_range_succ _ (2*n+1), Finset.sum_range_succ _ (2*n)]
    have hp : (-1 : ℝ)^(2*n) = 1 := by rw [pow_mul]; norm_num
    simp only [piTerm, piDenominator, pow_succ (-1 : ℝ) (2*n), hp, Nat.cast_mul,
      Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    have h1 : (4*(n:ℝ)+1) ≠ 0 := by positivity
    have h3 : (4*(n:ℝ)+3) ≠ 0 := by positivity
    have h3' : (2*(2*(n:ℝ)+1)+1) ≠ 0 := by positivity
    have h1' : (2*(2*(n:ℝ))+1) ≠ 0 := by positivity
    field_simp [h1,h3,h3',h1']
    ring

private theorem piPairSum_bounds (n : ℕ) :
    piPairSum n ≤ Real.pi ∧ Real.pi - piPairSum n ≤ 4/(4*(n:ℝ)+1) := by
  let f (j : ℕ) : ℝ := 1 / (2*j+1)
  have hf : Antitone f := by
    intro a b hab
    dsimp [f]
    gcongr
  have ht : Filter.Tendsto (fun k => ∑ j ∈ Finset.range k, (-1 : ℝ)^j * f j)
      Filter.atTop (𝓝 (Real.pi/4)) := by
    simpa only [f, one_div, div_eq_mul_inv, one_mul] using Real.tendsto_sum_pi_div_four
  have hlow := hf.alternating_series_le_tendsto ht n
  have hupp := hf.tendsto_le_alternating_series ht n
  have hp : (-1 : ℝ)^(2*n) = 1 := by rw [pow_mul]; norm_num
  rw [Finset.sum_range_succ, hp, one_mul] at hupp
  have he : piPairSum n = 4 * (∑ j ∈ Finset.range (2*n), (-1 : ℝ)^j * f j) := by
    simp only [piPairSum_alternating, f, div_eq_mul_inv, one_mul]
  have hf' : 4 * f (2*n) = 4/(4*(n:ℝ)+1) := by
    simp only [f, Nat.cast_mul, Nat.cast_ofNat]
    ring
  constructor <;> linarith

def piValue (count precision : ℕ) : ℝ := fixedValue (piNumerator count precision) precision

private theorem piValue_sum (n m : ℕ) :
    piValue n m = ∑ j ∈ Finset.range n, (piTermData m j : ℝ) / 2^m := by
  simp only [piValue, fixedValue, piNumerator, Int.cast_sum, Int.cast_natCast, Finset.sum_div]

private theorem piTerm_floor_le (j m : ℕ) : (piTermData m j : ℝ) / 2^m ≤ piTerm j := by
  unfold piTermData piTerm
  rw [div_le_div_iff₀ (by positivity) (by exact_mod_cast piDenominator_pos j)]
  simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
    (show (((8 * 2^m / piDenominator j : ℕ) * piDenominator j : ℕ) : ℝ) ≤
      ((8 * 2^m : ℕ) : ℝ) by exact_mod_cast Nat.div_mul_le_self _ _)

theorem piValue_nonneg (n m : ℕ) : 0 ≤ piValue n m := by
  rw [piValue_sum]
  exact Finset.sum_nonneg (fun _ _ => by positivity)

theorem piValue_le_pi (n m : ℕ) : piValue n m ≤ Real.pi := by
  rw [piValue_sum]
  exact (Finset.sum_le_sum (fun j (_ : j ∈ Finset.range n) => piTerm_floor_le j m)).trans
    (piPairSum_bounds n).1

private theorem piPairSum_round_error (n m : ℕ) :
    piPairSum n - piValue n m ≤ (n:ℝ)/2^m := by
  rw [piPairSum, piValue_sum, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ _j ∈ Finset.range n, (1 : ℝ)/2^m := by
      apply Finset.sum_le_sum
      intro j _
      have h := (RationalToDyadic.natural_truncation_error 8 (piDenominator j) m
        (piDenominator_pos j)).le
      have hh := (neg_le_abs _).trans h
      simpa only [neg_sub, piTerm, piTermData, Nat.cast_ofNat] using hh
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

theorem piValue_clock_error (bits : Binary) :
    |piValue (bits.length+1) (piPrecisionClock bits).length - Real.pi| ≤
      2 / (bits.length+1:ℝ) := by
  let n := bits.length+1
  let m := (piPrecisionClock bits).length
  have hn : (0:ℝ) < n := by positivity
  have hpow : (n:ℝ) ≤ 2^bits.length := by
    exact_mod_cast (Nat.succ_le_of_lt (Nat.lt_two_pow_self : bits.length < 2^bits.length))
  have hsquare : (n:ℝ)^2 ≤ 2^m := by
    calc
      _ ≤ ((2:ℝ)^bits.length)^2 := by gcongr
      _ = (2:ℝ)^(2*bits.length) := by rw [← pow_mul, Nat.mul_comm]
      _ ≤ _ := by
        apply pow_le_pow_right₀ (by norm_num)
        simp only [m, piPrecisionClock_length]
        omega
  have hr : (n:ℝ)/2^m ≤ 1/(n:ℝ) := by
    apply (div_le_div_iff₀ (by positivity) hn).mpr
    simpa only [pow_two, one_mul] using hsquare
  have ht : 4/(4*(n:ℝ)+1) ≤ 1/(n:ℝ) := by
    apply (div_le_div_iff₀ (by positivity) hn).mpr
    nlinarith
  change |piValue n m - Real.pi| ≤ _
  rw [abs_of_nonpos (sub_nonpos.mpr (piValue_le_pi n m))]
  have h := (piPairSum_bounds n).2
  have hround := piPairSum_round_error n m
  have hfinal : -(piValue n m - Real.pi) ≤ 2/(n:ℝ) := by
    calc
      _ ≤ 1/(n:ℝ)+1/(n:ℝ) := by linarith
      _ = _ := by ring
  simpa only [n, Nat.cast_add, Nat.cast_one] using hfinal

end
end AdditiveDichotomyRebuild.NativeEffectiveRealifiedCompiler
