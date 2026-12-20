import AdditiveDichotomyRebuild.NativeCompilerClocks
import AdditiveDichotomyRebuild.BinaryUnaryBoundedSearch
import AdditiveDichotomyRebuild.BinaryDyadicFixedPrecisionCore
import AdditiveDichotomyRebuild.BinaryProductStateSizeClock
import AdditiveDichotomyRebuild.BinaryBranchingRecursionMachine

/-! Use power-of-two repetition counts so division of a physical dyadic
time is exact. The entire unary count is bounded by a polynomial in the
physical accuracy request. -/
namespace AdditiveDichotomyRebuild.NativeEffectiveCleanControl

open ComputationalBitModel Computability NativeCompilerClocks CommutatorRefinementSchedule
open BinaryUnaryPolynomialClock BinaryUnaryClockMultiplication
open BinaryBlockDecoderMachine BinarySecondBlockDecoder BinaryNaturalComparison
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)
open BinaryNaturalDivision (bitPolyTime_const compareBlocks_pack)
open BinaryBranchingRecursion (bitPolyTime_pack)
open BinaryProductStateSize (repeatFixed bitPolyTime_repeatFixed repeatFixed_length)
open BinaryDyadicFixedPrecision (fixedValue)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

private def atMost (bits : Binary) : Bool :=
  compareBit (pack (RationalToDyadic.lengthPayload (secondPayload bits)) (firstPayload bits))

private theorem bitPolyTime_atMost : BitPolyTime (fun bits => [atMost bits]) := by
  simpa only [Function.comp_def,atMost,compareBlocks] using bitPolyTime_compareBlocks.comp
    (bitPolyTime_pack (RationalToDyadic.bitPolyTime_lengthPayload.comp bitPolyTime_secondPayload)
      bitPolyTime_firstPayload)

private theorem atMost_eq (wanted clock : Binary) :
    atMost (pack wanted clock) = decide (clock.length ≤ decodeNat wanted) := by
  have h := compareBlocks_pack (RationalToDyadic.lengthPayload clock) wanted
  simp only [compareBlocks,RationalToDyadic.lengthPayload_formula,decode_encodeNat,
    List.cons.injEq,and_true] at h
  simpa only [atMost,firstPayload_pack,secondPayload_pack,
      RationalToDyadic.lengthPayload_formula] using h

private theorem selected_atMost (wanted : Binary) (cap : ℕ) :
    BinaryUnaryBoundedSearch.selected atMost wanted cap =
      List.replicate (min cap (decodeNat wanted)) true := by
  induction cap with
  | zero => simp [BinaryUnaryBoundedSearch.selected]
  | succ cap ih =>
    simp only [BinaryUnaryBoundedSearch.selected,atMost_eq,List.length_replicate,decide_eq_true_eq]
    by_cases h : cap+1 ≤ decodeNat wanted
    · rw [ite_eq_left h,min_eq_left h]
    · have hc : decodeNat wanted ≤ cap := by omega
      rw [ite_eq_right h,ih,min_eq_right hc,min_eq_right (by omega)]

/-- Materialize a binary natural only up to a physical unary cap. -/
def materializeCount : Binary → Binary := BinaryUnaryBoundedSearch.output atMost

theorem bitPolyTime_materializeCount : BitPolyTime materializeCount :=
  BinaryUnaryBoundedSearch.bitPolyTime_output atMost bitPolyTime_atMost

theorem materializeCount_encoded (wanted cap : Binary) :
    materializeCount (pack wanted cap) = List.replicate (min cap.length (decodeNat wanted)) true := by
  rw [materializeCount,BinaryUnaryBoundedSearch.output_formula,selected_atMost]

def exponentClock (offset degree : ℕ) (accuracy : Binary) : Binary :=
  List.replicate offset true ++ repeatFixed degree (depthClock accuracy)

theorem bitPolyTime_exponentClock (offset degree : ℕ) :
    BitPolyTime (exponentClock offset degree) :=
  (bitPolyTime_const _).append ((bitPolyTime_repeatFixed degree).comp bitPolyTime_depthClock)

theorem exponentClock_length (offset degree : ℕ) (accuracy : Binary) :
    (exponentClock offset degree accuracy).length =
      offset+degree*refinementDepth accuracy.length := by
  simp only [exponentClock,List.length_append,List.length_replicate,
    repeatFixed_length,depthClock_length]

private def repetitionCap (offset degree : ℕ) (accuracy : Binary) : Binary :=
  polynomialClock (2^(offset+degree)) degree (incrementClock accuracy)

private theorem repetition_le_cap (offset degree : ℕ) (accuracy : Binary) :
    2^(exponentClock offset degree accuracy).length ≤
      (repetitionCap offset degree accuracy).length := by
  rw [exponentClock_length,repetitionCap,polynomialClock_length,incrementClock_length]
  calc
    2^(offset+degree*refinementDepth accuracy.length) =
        2^offset*(2^refinementDepth accuracy.length)^degree := by
      rw [pow_add,Nat.mul_comm degree,pow_mul]
    _ ≤ 2^offset*(2*(accuracy.length+1))^degree :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (power_depth_le _) _)
    _ = _ := by rw [mul_pow,pow_add]; ring

private def countPayload (offset degree : ℕ) (accuracy : Binary) : Binary :=
  BinaryNaturalPower.powerPayload (pack (encodeNat 2) (exponentClock offset degree accuracy))

def repetitionClock (offset degree : ℕ) (accuracy : Binary) : Binary :=
  BinaryUnaryBoundedSearch.output atMost
    (pack (countPayload offset degree accuracy) (repetitionCap offset degree accuracy))

theorem bitPolyTime_repetitionClock (offset degree : ℕ) :
    BitPolyTime (repetitionClock offset degree) := by
  have hnum : BitPolyTime (countPayload offset degree) := by
    unfold countPayload
    simpa only [Function.comp_def] using BinaryNaturalPower.bitPolyTime_powerPayload.comp
      (bitPolyTime_pack (bitPolyTime_const (encodeNat 2)) (bitPolyTime_exponentClock offset degree))
  have hcap : BitPolyTime (repetitionCap offset degree) := by
    unfold repetitionCap
    simpa only [Function.comp_def] using
      (bitPolyTime_polynomialClock (2^(offset+degree)) degree).comp bitPolyTime_incrementClock
  unfold repetitionClock
  simpa only [Function.comp_def] using (BinaryUnaryBoundedSearch.bitPolyTime_output atMost
    bitPolyTime_atMost).comp (bitPolyTime_pack hnum hcap)

theorem repetitionClock_length (offset degree : ℕ) (accuracy : Binary) :
    (repetitionClock offset degree accuracy).length = 2^(exponentClock offset degree accuracy).length := by
  have hCount : decodeNat (countPayload offset degree accuracy) =
      2^(exponentClock offset degree accuracy).length := by
    simp only [countPayload,BinaryNaturalPower.powerPayload_formula,firstPayload_pack,
      secondPayload_pack,decode_encodeNat]
  have hCap := repetition_le_cap offset degree accuracy
  unfold repetitionClock
  rw [BinaryUnaryBoundedSearch.output_formula,selected_atMost,List.length_replicate,
    hCount,min_eq_right hCap]

theorem sufficient_repetitions (C degree : ℕ) (accuracy : Binary) :
    C*(accuracy.length+1)^degree ≤ (repetitionClock (Nat.clog 2 C) degree accuracy).length := by
  rw [repetitionClock_length,exponentClock_length,pow_add,Nat.mul_comm degree,pow_mul]
  exact Nat.mul_le_mul (Nat.le_pow_clog (by decide) C)
    (Nat.pow_le_pow_left (inverse_accuracy_le_power accuracy.length) _)

/-- Physical per-call accuracy: one token for each requested unit of
inverse accuracy, with a fixed budget multiplier. -/
def callClock (multiplier : ℕ) (repetitions accuracy : Binary) : Binary :=
  polynomialClock multiplier 1 (multiplyClocks (pack repetitions (incrementClock accuracy)))

theorem bitPolyTime_callClock (multiplier : ℕ) {r a : Binary → Binary}
    (hr : BitPolyTime r) (ha : BitPolyTime a) :
    BitPolyTime (fun bits => callClock multiplier (r bits) (a bits)) := by
  unfold callClock
  simpa only [Function.comp_def] using (bitPolyTime_polynomialClock multiplier 1).comp
    (bitPolyTime_multiplyClocks.comp (bitPolyTime_pack hr (bitPolyTime_incrementClock.comp ha)))

@[simp] theorem callClock_length (multiplier : ℕ) (repetitions accuracy : Binary) :
    (callClock multiplier repetitions accuracy).length =
      multiplier*repetitions.length*(accuracy.length+1) := by
  simp only [callClock,polynomialClock_length,pow_one,multiplyClocks_pack,List.length_replicate,
    incrementClock_length,mul_assoc]

theorem fixedValue_div_pow (numerator : ℤ) (timeClock exponent : Binary) :
    fixedValue numerator (timeClock++exponent).length =
      fixedValue numerator timeClock.length / (2:ℝ)^exponent.length := by
  simp only [fixedValue,List.length_append,pow_add]
  ring

end
end AdditiveDichotomyRebuild.NativeEffectiveCleanControl
