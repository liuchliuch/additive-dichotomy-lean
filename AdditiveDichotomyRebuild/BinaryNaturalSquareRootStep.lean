import AdditiveDichotomyRebuild.BinaryNaturalSquareRootArithmetic

/-! One actual square-root round, compiled from finite addition,
multiplication, comparison and subtraction machines. -/
namespace AdditiveDichotomyRebuild.BinaryNaturalSquareRoot

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

open ComputationalBitModel Computability BinaryAdditionMachine
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack productPayload_pack)
open BinaryNaturalAddition BinaryNaturalMultiplication BinaryNaturalSubtraction BinaryNaturalComparison
open BinaryNaturalDivision (state encodeState divisorPayload remainderPayload quotientPayload
  bitPolyTime_const bitPolyTime_divisorPayload bitPolyTime_remainderPayload bitPolyTime_quotientPayload
  sumPayload_pack differencePayload_pack compareBlocks_pack tail_encodeNat flag)

def candidatePayload (bits : Binary) : Binary :=
  sumPayload (pack (quotientPayload bits) (remainderPayload bits))

def squarePayload (bits : Binary) : Binary :=
  productPayload (pack (candidatePayload bits) (candidatePayload bits))

def indicatorPayload (bits : Binary) : Binary :=
  differencePayload (pack (encodeNat 2)
    (compareBlocks (pack (squarePayload bits) (divisorPayload bits))))

def nextRootPayload (bits : Binary) : Binary :=
  sumPayload (pack (quotientPayload bits)
    (productPayload (pack (remainderPayload bits) (indicatorPayload bits))))

def roundStep (bits : Binary) : Binary :=
  state (divisorPayload bits) (remainderPayload bits).tail (nextRootPayload bits)

theorem bitPolyTime_candidatePayload : BitPolyTime candidatePayload :=
  bitPolyTime_sumPayload.comp (bitPolyTime_quotientPayload.pair bitPolyTime_remainderPayload)

theorem bitPolyTime_squarePayload : BitPolyTime squarePayload :=
  bitPolyTime_productPayload.comp (bitPolyTime_candidatePayload.pair bitPolyTime_candidatePayload)

theorem bitPolyTime_indicatorPayload : BitPolyTime indicatorPayload := by
  unfold indicatorPayload
  have ht := bitPolyTime_compareBlocks.comp (bitPolyTime_squarePayload.pair bitPolyTime_divisorPayload)
  have h := bitPolyTime_differencePayload.comp ((bitPolyTime_const (encodeNat 2)).pair ht)
  simpa only [Function.comp_def, pack, binaryCodec] using h

theorem bitPolyTime_nextRootPayload : BitPolyTime nextRootPayload := by
  unfold nextRootPayload
  have hp := bitPolyTime_productPayload.comp (bitPolyTime_remainderPayload.pair bitPolyTime_indicatorPayload)
  have h := bitPolyTime_sumPayload.comp (bitPolyTime_quotientPayload.pair hp)
  simpa only [Function.comp_def, pack, binaryCodec] using h

theorem bitPolyTime_roundStep : BitPolyTime roundStep :=
  bitPolyTime_divisorPayload.pair
    ((BinaryNaturalDivision.bitPolyTime_tail.comp bitPolyTime_remainderPayload).pair
      bitPolyTime_nextRootPayload)

theorem candidatePayload_formula (bits : Binary) :
    candidatePayload bits = encodeNat (decodeNat (quotientPayload bits) + decodeNat (remainderPayload bits)) :=
  sumPayload_pack _ _

theorem squarePayload_formula (bits : Binary) :
    squarePayload bits = encodeNat ((decodeNat (quotientPayload bits) + decodeNat (remainderPayload bits)) ^ 2) := by
  simp only [squarePayload, productPayload_pack, candidatePayload_formula, decode_encodeNat, pow_two]

theorem indicatorPayload_formula (bits : Binary) :
    indicatorPayload bits = encodeNat (flag
      ((decodeNat (quotientPayload bits) + decodeNat (remainderPayload bits)) ^ 2)
      (decodeNat (divisorPayload bits))) := by
  rw [indicatorPayload, compareBlocks_pack, squarePayload_formula, decode_encodeNat,
    differencePayload_pack, decode_encodeNat]
  unfold flag
  split_ifs with h <;> simp only [h, decide_true, decide_false] <;> congr 1

theorem nextRootPayload_formula (bits : Binary) :
    nextRootPayload bits = encodeNat (nextRoot (decodeNat (divisorPayload bits))
      (decodeNat (remainderPayload bits)) (decodeNat (quotientPayload bits))) := by
  rw [nextRootPayload, sumPayload_pack, productPayload_pack, indicatorPayload_formula,
    decode_encodeNat, decode_encodeNat]
  rfl

@[simp] theorem roundStep_encodeState (s : ℕ × (ℕ × ℕ)) :
    roundStep (encodeState s) = encodeState (arithmeticRound s) := by
  simp [roundStep, encodeState, nextRootPayload_formula, tail_encodeNat, arithmeticRound]

theorem iterate_encodeState (s : ℕ × (ℕ × ℕ)) (count : ℕ) :
    roundStep^[count] (encodeState s) = encodeState (arithmeticRound^[count] s) := by
  induction count with
  | zero => rfl
  | succ count ih => rw [Function.iterate_succ_apply', ih, roundStep_encodeState, Function.iterate_succ_apply']

end AdditiveDichotomyRebuild.BinaryNaturalSquareRoot
