import AdditiveDichotomyRebuild.NativeCompilerClocks
import AdditiveDichotomyRebuild.BinaryCappedFold

/-! Actual level-dependent precision. The requested level is clipped to
the root depth before iteration. A physical polynomial cap bounds each
precision update on every raw input, and it is large enough for the
whole canonical computation. -/
namespace AdditiveDichotomyRebuild.NativeCompilerClocks

open ComputationalBitModel CommutatorRefinementSchedule
open BinaryBlockDecoderMachine BinarySecondBlockDecoder BinaryTakeByLength
open BinaryUnaryPolynomialClock
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)
open BinaryCappedFold (clip bitPolyTime_clip clip_eq)

set_option backward.isDefEq.respectTransparency false

private def precisionStep (bits : Binary) : Binary :=
  pack (firstPayload bits) (clip (polynomialClock 16 1 (secondPayload bits)) (firstPayload bits))

private theorem bitPolyTime_precisionStep : BitPolyTime precisionStep := by
  have hscale : BitPolyTime (fun bits => polynomialClock 16 1 (secondPayload bits)) := by
    simpa only [Function.comp_def] using
      (bitPolyTime_polynomialClock 16 1).comp bitPolyTime_secondPayload
  unfold precisionStep
  simpa only [pack, binaryCodec] using
    bitPolyTime_firstPayload.pair (bitPolyTime_clip hscale bitPolyTime_firstPayload)

private theorem firstPayload_precisionStep_iterate (bits : Binary) (steps : ℕ) :
    firstPayload (precisionStep^[steps] bits) = firstPayload bits := by
  induction steps with
  | zero => rfl
  | succ steps ih =>
    rw [Function.iterate_succ_apply', precisionStep, firstPayload_pack, ih]

private theorem precisionStep_intermediateSize :
    PolynomialIntermediateSize precisionStep (4 * Polynomial.X + 2) := by
  intro bits count stage hstage
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat]
  cases stage with
  | zero => simp; omega
  | succ stage =>
    rw [Function.iterate_succ_apply']
    simp only [precisionStep, pack, List.length_append, length_block]
    have hclip := takeByLength_length_le
      (pack (polynomialClock 16 1 (secondPayload (precisionStep^[stage] bits)))
        (firstPayload (precisionStep^[stage] bits)))
    rw [secondPayload_pack] at hclip
    change (clip _ _).length ≤ _ at hclip
    have hc := BinaryNaturalPower.firstPayload_length_le bits
    rw [firstPayload_precisionStep_iterate] at hclip ⊢
    omega

private theorem precisionStep_iterate_pack (cap start : Binary) (depth : ℕ)
    (hsize : start.length * 16 ^ depth ≤ cap.length) :
    (secondPayload (precisionStep^[depth] (pack cap start))).length =
      start.length * 16 ^ depth := by
  induction depth with
  | zero => simp
  | succ depth ih =>
    have hmono : start.length * 16 ^ depth ≤ start.length * 16 ^ (depth + 1) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
    have hh := ih (hmono.trans hsize)
    have hnext : (polynomialClock 16 1 (secondPayload
        (precisionStep^[depth] (pack cap start)))).length = start.length * 16 ^ (depth + 1) := by
      rw [polynomialClock_length, hh, pow_one, pow_succ]
      ring
    rw [Function.iterate_succ_apply', precisionStep, firstPayload_precisionStep_iterate,
      firstPayload_pack, secondPayload_pack, clip_eq (hnext.trans_le hsize), hnext]

def nodePrecisionCap (coefficient : ℕ) (rootAccuracy : Binary) : Binary :=
  polynomialClock (16 * coefficient) 5 (incrementClock rootAccuracy)

private theorem bitPolyTime_nodePrecisionCap (coefficient : ℕ) :
    BitPolyTime (nodePrecisionCap coefficient) := by
  unfold nodePrecisionCap
  simpa only [Function.comp_def] using
    (bitPolyTime_polynomialClock (16 * coefficient) 5).comp bitPolyTime_incrementClock

private def nodePrecisionStart (coefficient : ℕ) (rootAccuracy : Binary) : Binary :=
  polynomialClock coefficient 1 (incrementClock rootAccuracy)

private theorem bitPolyTime_nodePrecisionStart (coefficient : ℕ) :
    BitPolyTime (nodePrecisionStart coefficient) := by
  unfold nodePrecisionStart
  simpa only [Function.comp_def] using
    (bitPolyTime_polynomialClock coefficient 1).comp bitPolyTime_incrementClock

private def allowedDepth (bits : Binary) : Binary :=
  takeByLength (pack (secondPayload bits) (depthClock (firstPayload bits)))

private theorem bitPolyTime_allowedDepth : BitPolyTime allowedDepth := by
  unfold allowedDepth
  simpa only [Function.comp_def, pack, binaryCodec] using bitPolyTime_takeByLength.comp
    (bitPolyTime_secondPayload.pair (bitPolyTime_depthClock.comp bitPolyTime_firstPayload))

def nodePrecisionClock (coefficient : ℕ) (bits : Binary) : Binary :=
  secondPayload (unaryIteration precisionStep
    (pack (pack (nodePrecisionCap coefficient (firstPayload bits))
      (nodePrecisionStart coefficient (firstPayload bits))) (allowedDepth bits)))

theorem bitPolyTime_nodePrecisionClock (coefficient : ℕ) :
    BitPolyTime (nodePrecisionClock coefficient) := by
  have hi := ((bitPolyTime_nodePrecisionCap coefficient).comp bitPolyTime_firstPayload).pair
    ((bitPolyTime_nodePrecisionStart coefficient).comp bitPolyTime_firstPayload)
  have hloop := bitPolyTime_precisionStep.unaryIteration _ precisionStep_intermediateSize
  unfold nodePrecisionClock
  simpa only [Function.comp_def, pack, binaryCodec] using
    bitPolyTime_secondPayload.comp (hloop.comp (hi.pair bitPolyTime_allowedDepth))

private theorem nodePrecisionStart_mul_pow_le_cap (coefficient : ℕ) (rootAccuracy : Binary)
    (depth : ℕ) (hdepth : depth ≤ refinementDepth rootAccuracy.length) :
    (nodePrecisionStart coefficient rootAccuracy).length * 16 ^ depth ≤
      (nodePrecisionCap coefficient rootAccuracy).length := by
  simp only [nodePrecisionStart, nodePrecisionCap, polynomialClock_length,
    incrementClock_length, pow_one]
  have hp : 2 ^ depth ≤ 2 * (rootAccuracy.length + 1) :=
    (Nat.pow_le_pow_right (by decide) hdepth).trans (power_depth_le _)
  have hp16 : 16 ^ depth ≤ 16 * (rootAccuracy.length + 1) ^ 4 := by
    calc
      16 ^ depth = (2 ^ depth) ^ 4 := by
        rw [show 16 = 2 ^ 4 by decide, ← pow_mul, ← pow_mul, Nat.mul_comm]
      _ ≤ (2 * (rootAccuracy.length + 1)) ^ 4 := Nat.pow_le_pow_left hp _
      _ = _ := by ring
  exact (Nat.mul_le_mul_left _ hp16).trans (le_of_eq (by ring))

theorem nodePrecisionClock_length (coefficient : ℕ) (rootAccuracy nodeDepth : Binary) :
    (nodePrecisionClock coefficient (pack rootAccuracy nodeDepth)).length =
      coefficient * (rootAccuracy.length + 1) *
        16 ^ min nodeDepth.length (refinementDepth rootAccuracy.length) := by
  have hdepth : (allowedDepth (pack rootAccuracy nodeDepth)).length =
      min nodeDepth.length (refinementDepth rootAccuracy.length) := by
    simp only [allowedDepth, firstPayload_pack, secondPayload_pack, takeByLength_pack,
      List.length_take, depthClock_length, Nat.min_comm]
  simp only [nodePrecisionClock, unaryIteration, firstPayload_pack, secondPayload_pack, hdepth]
  rw [precisionStep_iterate_pack _ _ _
    (nodePrecisionStart_mul_pow_le_cap coefficient rootAccuracy _ (Nat.min_le_right _ _))]
  simp only [nodePrecisionStart, polynomialClock_length, incrementClock_length, pow_one]

theorem nodePrecisionClock_length_of_le (coefficient : ℕ) (rootAccuracy nodeDepth : Binary)
    (hdepth : nodeDepth.length ≤ refinementDepth rootAccuracy.length) :
    (nodePrecisionClock coefficient (pack rootAccuracy nodeDepth)).length =
      coefficient * (rootAccuracy.length + 1) * 16 ^ nodeDepth.length := by
  rw [nodePrecisionClock_length, Nat.min_eq_left hdepth]

end AdditiveDichotomyRebuild.NativeCompilerClocks
