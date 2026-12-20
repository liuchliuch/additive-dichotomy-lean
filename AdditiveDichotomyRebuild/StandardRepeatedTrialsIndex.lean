import AdditiveDichotomyRebuild.BinaryFramedListFold
import AdditiveDichotomyRebuild.RationalToDyadicPrimitives

/-! Canonical consecutive binary indices emitted by a physical unary loop. -/
namespace AdditiveDichotomyRebuild.StandardRepeatedTrialsIndex
open ComputationalBitModel Computability BinaryBlockDecoderMachine BinarySecondBlockDecoder
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)
open BinaryNaturalDivision (bitPolyTime_const)
open BinaryFramedListFold (stream)
open RationalToDyadic (increment increment_formula increment_length bitPolyTime_increment)

noncomputable section
set_option backward.isDefEq.respectTransparency false

private def indexStep (bits : Binary) : Binary :=
  pack (increment (firstPayload bits)) (secondPayload bits ++ block (firstPayload bits))

private theorem bitPolyTime_indexStep : BitPolyTime indexStep := by
  unfold indexStep
  exact (bitPolyTime_increment.comp bitPolyTime_firstPayload).pair
    (bitPolyTime_secondPayload.append (BinaryCodecMachine.bitPolyTime_block.comp bitPolyTime_firstPayload))

private theorem indexStep_first_length (bits : Binary) (j : ℕ) :
    (firstPayload (indexStep^[j] bits)).length ≤ bits.length + 2*j := by
  induction j with
  | zero => exact BinaryNaturalPower.firstPayload_length_le bits
  | succ j ih =>
      rw [Function.iterate_succ_apply']
      simp only [indexStep, firstPayload_pack]
      have h := increment_length (firstPayload (indexStep^[j] bits))
      omega

private theorem indexStep_second_length (bits : Binary) (j : ℕ) :
    (secondPayload (indexStep^[j] bits)).length ≤ bits.length + j*(2*bits.length+4*j+1) := by
  induction j with
  | zero => simpa using BinaryNaturalPower.secondPayload_length_le bits
  | succ j ih =>
      rw [Function.iterate_succ_apply']
      simp only [indexStep, secondPayload_pack, List.length_append, length_block]
      have h := indexStep_first_length bits j
      nlinarith

private theorem indexStep_size :
    PolynomialIntermediateSize indexStep (20*(Polynomial.X+1)^2) := by
  intro bits count stage hs
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
  cases stage with
  | zero => simp; nlinarith
  | succ j =>
    rw [Function.iterate_succ_apply']
    simp only [indexStep, pack, List.length_append, length_block]
    have h := increment_length (firstPayload (indexStep^[j] bits))
    have h₁ := indexStep_first_length bits j
    have h₂ := indexStep_second_length bits j
    have hm := Nat.mul_le_mul (show j ≤ count by omega)
      (show 2*bits.length+4*j+1 ≤ 2*bits.length+4*count+1 by omega)
    nlinarith

def indexStream (clock : Binary) : Binary :=
  secondPayload (unaryIteration indexStep (pack (pack (encodeNat 0) []) clock))

theorem bitPolyTime_indexStream : BitPolyTime indexStream := by
  unfold indexStream
  simpa only [Function.comp_def, pack, binaryCodec, id_eq] using
    bitPolyTime_secondPayload.comp
      ((bitPolyTime_indexStep.unaryIteration _ indexStep_size).comp
        ((bitPolyTime_const (pack (encodeNat 0) [])).pair bitPolyTime_id))

private theorem indexStep_iterate (j : ℕ) :
    indexStep^[j] (pack (encodeNat 0) []) =
      pack (encodeNat j) (stream ((List.range j).map encodeNat)) := by
  induction j with
  | zero => rfl
  | succ j ih =>
      rw [Function.iterate_succ_apply', ih]
      simp [indexStep, increment_formula, List.range_succ, stream]

theorem indexStream_eq (clock : Binary) :
    indexStream clock = stream ((List.range clock.length).map encodeNat) := by
  simp only [indexStream, unaryIteration, firstPayload_pack, secondPayload_pack, indexStep_iterate]

end
end AdditiveDichotomyRebuild.StandardRepeatedTrialsIndex
