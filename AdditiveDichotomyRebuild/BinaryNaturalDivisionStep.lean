import AdditiveDichotomyRebuild.BinaryNaturalDivisionArithmetic
import AdditiveDichotomyRebuild.BinaryNaturalDivisionPrimitives
import AdditiveDichotomyRebuild.BinaryNaturalSubtraction
import AdditiveDichotomyRebuild.BinaryNaturalComparison

/-! One long-division round compiled from actual finite arithmetic machines.
The comparison singleton is converted to a natural 0/1 by actual subtraction:
Mathlib decodes `[true]` as 1 and `[false]` as 2, so `2 - decode` is exact.
No conditional-operation closure or arithmetic oracle is assumed. -/
namespace AdditiveDichotomyRebuild.BinaryNaturalDivision

open ComputationalBitModel Computability BinaryAdditionMachine
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)
open BinaryNaturalAddition BinaryNaturalMultiplication BinaryNaturalSubtraction BinaryNaturalComparison
open BinaryBlockDecoderMachine BinarySecondBlockDecoder
set_option backward.isDefEq.respectTransparency false

theorem block_injective {a b : Binary} (h : block a = block b) : a = b := by
  have hr (x : Binary) : readBlock (block x) = some (x, []) := by
    simpa using readBlock_block_append x []
  have he := congrArg readBlock h
  simp only [hr, Option.some.injEq, Prod.mk.injEq] at he
  exact he.1

theorem sumPayload_pack (a b : Binary) :
    sumPayload (pack a b) = encodeNat (decodeNat a + decodeNat b) := by
  apply block_injective
  exact sumBlocks_accepted_exact (pack a b) a (block b) b []
    (readBlock_block_append a (block b)) (by simpa using readBlock_block_append b [])

theorem differencePayload_pack (a b : Binary) :
    differencePayload (pack a b) = encodeNat (decodeNat a - decodeNat b) :=
  differencePayload_accepted_exact (pack a b) a (block b) b []
    (readBlock_block_append a (block b)) (by simpa using readBlock_block_append b [])

theorem compareBlocks_pack (a b : Binary) :
    compareBlocks (pack a b) = [decide (decodeNat a ≤ decodeNat b)] :=
  compareBlocks_accepted_exact (pack a b) a (block b) b []
    (readBlock_block_append a (block b)) (by simpa using readBlock_block_append b [])

def state (d r q : Binary) : Binary := pack d (pack r q)
def divisorPayload (bits : Binary) : Binary := firstPayload bits
def remainderPayload (bits : Binary) : Binary := firstPayload (secondPayload bits)
def quotientPayload (bits : Binary) : Binary := secondPayload (secondPayload bits)

@[simp] theorem divisorPayload_state (d r q : Binary) : divisorPayload (state d r q) = d := by
  simp [divisorPayload, state]
@[simp] theorem remainderPayload_state (d r q : Binary) : remainderPayload (state d r q) = r := by
  simp [remainderPayload, state]
@[simp] theorem quotientPayload_state (d r q : Binary) : quotientPayload (state d r q) = q := by
  simp [quotientPayload, state]

@[simp] theorem state_length (d r q : Binary) :
    (state d r q).length = 2 * d.length + 4 * r.length + 4 * q.length + 6 := by
  simp only [state, pack, List.length_append, length_block]
  omega

def indicator (bits : Binary) : Binary :=
  differencePayload (pack (encodeNat 2)
    (compareBlocks (pack (divisorPayload bits) (remainderPayload bits))))

def nextRemainder (bits : Binary) : Binary :=
  differencePayload (pack (remainderPayload bits)
    (productPayload (pack (divisorPayload bits) (indicator bits))))

def nextQuotient (bits : Binary) : Binary :=
  sumPayload (pack (sumPayload (pack (quotientPayload bits) (quotientPayload bits))) (indicator bits))

def roundStep (bits : Binary) : Binary :=
  state (divisorPayload bits).tail (nextRemainder bits) (nextQuotient bits)

theorem bitPolyTime_divisorPayload : BitPolyTime divisorPayload := bitPolyTime_firstPayload

theorem bitPolyTime_remainderPayload : BitPolyTime remainderPayload :=
  bitPolyTime_firstPayload.comp bitPolyTime_secondPayload

theorem bitPolyTime_quotientPayload : BitPolyTime quotientPayload :=
  bitPolyTime_secondPayload.comp bitPolyTime_secondPayload

theorem bitPolyTime_indicator : BitPolyTime indicator :=
  bitPolyTime_differencePayload.comp ((bitPolyTime_const (encodeNat 2)).pair
    (bitPolyTime_compareBlocks.comp (bitPolyTime_divisorPayload.pair bitPolyTime_remainderPayload)))

theorem bitPolyTime_nextRemainder : BitPolyTime nextRemainder :=
  bitPolyTime_differencePayload.comp (bitPolyTime_remainderPayload.pair
    (bitPolyTime_productPayload.comp (bitPolyTime_divisorPayload.pair bitPolyTime_indicator)))

theorem bitPolyTime_nextQuotient : BitPolyTime nextQuotient :=
  bitPolyTime_sumPayload.comp
    ((bitPolyTime_sumPayload.comp (bitPolyTime_quotientPayload.pair bitPolyTime_quotientPayload)).pair
      bitPolyTime_indicator)

theorem bitPolyTime_roundStep : BitPolyTime roundStep :=
  (bitPolyTime_tail.comp bitPolyTime_divisorPayload).pair
    (bitPolyTime_nextRemainder.pair bitPolyTime_nextQuotient)

theorem indicator_formula (bits : Binary) :
    indicator bits = encodeNat (flag (decodeNat (divisorPayload bits)) (decodeNat (remainderPayload bits))) := by
  rw [indicator, compareBlocks_pack, differencePayload_pack, decode_encodeNat]
  unfold flag
  by_cases h : decodeNat (divisorPayload bits) ≤ decodeNat (remainderPayload bits)
  · simp only [h, decide_true, ite_true]
    congr 1
  · simp only [h, decide_false, ite_false]
    congr 1

theorem nextRemainder_formula (bits : Binary) :
    nextRemainder bits = encodeNat (decodeNat (remainderPayload bits) -
      decodeNat (divisorPayload bits) * flag (decodeNat (divisorPayload bits)) (decodeNat (remainderPayload bits))) := by
  rw [nextRemainder, differencePayload_pack, BinaryNaturalPower.productPayload_pack,
    indicator_formula, decode_encodeNat, decode_encodeNat]

theorem nextQuotient_formula (bits : Binary) :
    nextQuotient bits = encodeNat (2 * decodeNat (quotientPayload bits) +
      flag (decodeNat (divisorPayload bits)) (decodeNat (remainderPayload bits))) := by
  rw [nextQuotient, sumPayload_pack, sumPayload_pack, indicator_formula,
    decode_encodeNat, decode_encodeNat]
  congr 1
  omega

def encodeState (s : ℕ × (ℕ × ℕ)) : Binary :=
  state (encodeNat s.1) (encodeNat s.2.1) (encodeNat s.2.2)

@[simp] theorem roundStep_encodeState (s : ℕ × (ℕ × ℕ)) :
    roundStep (encodeState s) = encodeState (arithmeticRound s) := by
  simp [roundStep, encodeState, nextRemainder_formula, nextQuotient_formula,
    tail_encodeNat, arithmeticRound]

theorem iterate_encodeState (s : ℕ × (ℕ × ℕ)) (count : ℕ) :
    roundStep^[count] (encodeState s) = encodeState (arithmeticRound^[count] s) := by
  induction count with
  | zero => rfl
  | succ count ih => rw [Function.iterate_succ_apply', ih, roundStep_encodeState, Function.iterate_succ_apply']

end AdditiveDichotomyRebuild.BinaryNaturalDivision
