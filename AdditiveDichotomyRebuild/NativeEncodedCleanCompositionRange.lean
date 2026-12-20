import AdditiveDichotomyRebuild.BinaryNativeCircuitTransport
import AdditiveDichotomyRebuild.RationalToDyadicPrimitives
import AdditiveDichotomyRebuild.BinaryBranchingRecursionMachine
import Mathlib.Data.List.OfFn

/-! A consecutive run of wire labels is emitted by physical iteration.
Both its offset and its count are represented by actual input lengths. -/
namespace AdditiveDichotomyRebuild.NativeEncodedCleanComposition
open ComputationalBitModel Computability BinaryBlockDecoderMachine BinarySecondBlockDecoder
open BinaryFramedListFold (stream stream_cons stream_nil)
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)
open BinaryNaturalDivision (bitPolyTime_const)
open BinaryBranchingRecursion (bitPolyTime_pack)
noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem encodeNat_length_le (k : ℕ) : (encodeNat k).length ≤ k := by
  apply BinaryNaturalPower.canonical_length_le _ (BinaryAdditionMachine.canonical_encodeNat _)
  rw [BinaryAdditionMachine.valueBits_encodeNat]
  exact Nat.lt_two_pow_self

def wireLabels (offset count : ℕ) : Binary :=
  stream (List.ofFn fun i : Fin count => encodeNat (offset+i.val))

@[simp] theorem wireLabels_zero (offset : ℕ) : wireLabels offset 0 = [] := rfl

theorem wireLabels_succ (offset count : ℕ) :
    wireLabels offset (count+1) = wireLabels offset count ++ block (encodeNat (offset+count)) := by
  unfold wireLabels
  rw [List.ofFn_succ']
  simp only [List.concat_eq_append, stream, List.flatMap_append, Fin.val_castSucc, Fin.val_last,
    List.flatMap_cons, List.flatMap_nil, List.append_nil]

theorem wireLabels_length_le (offset count : ℕ) :
    (wireLabels offset count).length ≤ count*(2*(offset+count)+1) := by
  induction count with
  | zero => simp
  | succ k ih =>
    rw [wireLabels_succ, List.length_append, length_block]
    have hl := encodeNat_length_le (offset+k)
    have hk := Nat.mul_le_mul_left k (show 2*(offset+k)+1 ≤ 2*(offset+(k+1))+1 by omega)
    rw [Nat.add_mul, Nat.one_mul]
    omega

def wireRangeStep (bits : Binary) : Binary :=
  pack (firstPayload bits ++ [true])
    (secondPayload bits ++ block (RationalToDyadic.lengthPayload (firstPayload bits)))

theorem bitPolyTime_wireRangeStep : BitPolyTime wireRangeStep :=
  bitPolyTime_pack (bitPolyTime_firstPayload.append (bitPolyTime_const [true]))
    (bitPolyTime_secondPayload.append (BinaryCodecMachine.bitPolyTime_block.comp
      (RationalToDyadic.bitPolyTime_lengthPayload.comp bitPolyTime_firstPayload)))

theorem wireRangeStep_fields (bits : Binary) (count : ℕ) :
    (firstPayload (wireRangeStep^[count] bits)).length = (firstPayload bits).length+count ∧
    secondPayload (wireRangeStep^[count] bits) =
      secondPayload bits ++ wireLabels (firstPayload bits).length count := by
  induction count with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    simp only [wireRangeStep, firstPayload_pack, secondPayload_pack, List.length_append,
      List.length_cons, List.length_nil, ih.1, ih.2, RationalToDyadic.lengthPayload_formula]
    rw [wireLabels_succ, List.append_assoc]
    simp [Nat.add_assoc]

theorem wireRangeStep_size :
    PolynomialIntermediateSize wireRangeStep (4*Polynomial.X^2+10*Polynomial.X+6) := by
  intro bits count stage hs
  let x := bits.length+count
  have hc := BinaryNaturalPower.firstPayload_length_le bits
  have ha := BinaryNaturalPower.secondPayload_length_le bits
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat,
    Polynomial.eval_pow,Polynomial.eval_X]
  change (wireRangeStep^[stage] bits).length ≤ 4*x^2+10*x+6
  cases stage with
  | zero =>
    simp only [Function.iterate_zero_apply]
    unfold x
    nlinarith
  | succ j =>
    rw [Function.iterate_succ_apply']
    simp only [wireRangeStep, pack, List.length_append, length_block, List.length_cons, List.length_nil,
      RationalToDyadic.lengthPayload_formula, (wireRangeStep_fields bits j).1,
      (wireRangeStep_fields bits j).2]
    have hstage : j ≤ x := by unfold x; omega
    have hclock : (firstPayload bits).length+j ≤ x := by unfold x; omega
    have hwire := (wireLabels_length_le (firstPayload bits).length j).trans
      (Nat.mul_le_mul hstage (show 2*((firstPayload bits).length+j)+1 ≤ 2*x+1 by omega))
    have hnat := encodeNat_length_le ((firstPayload bits).length+j)
    have hacc : (secondPayload bits).length ≤ x := by unfold x; omega
    nlinarith

/-- Input is a pair of physical words for the offset and count. Output is
the escaped stream of all labels in the requested half-open interval. -/
def wireRangeOutput (bits : Binary) : Binary :=
  secondPayload (unaryIteration wireRangeStep
    (pack (pack (firstPayload bits) []) (secondPayload bits)))

theorem bitPolyTime_wireRangeOutput : BitPolyTime wireRangeOutput := by
  have hi := bitPolyTime_pack (bitPolyTime_pack bitPolyTime_firstPayload (bitPolyTime_const []))
    bitPolyTime_secondPayload
  unfold wireRangeOutput
  simpa only [Function.comp_def] using bitPolyTime_secondPayload.comp
    ((bitPolyTime_wireRangeStep.unaryIteration _ wireRangeStep_size).comp hi)

@[simp] theorem wireRangeOutput_pack (offset count : Binary) :
    wireRangeOutput (pack offset count) = wireLabels offset.length count.length := by
  simp only [wireRangeOutput, unaryIteration, firstPayload_pack, secondPayload_pack,
    (wireRangeStep_fields (pack offset []) count.length).2, List.nil_append]

end
end AdditiveDichotomyRebuild.NativeEncodedCleanComposition
