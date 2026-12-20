import AdditiveDichotomyRebuild.BinaryFramedArray
import AdditiveDichotomyRebuild.BinaryUnaryFixedPrecisionUpdateCore
import AdditiveDichotomyRebuild.BinaryComplexFixedPrecisionIteration

/-! An actual scan selects one complex component from each physically
framed qubit state. The output basis is consumed one bit per state; no
decoded count controls the scan. Fixed block operations preserve the
selected component exactly, and the accumulator bound covers every raw
input, including malformed framing. -/
namespace AdditiveDichotomyRebuild.BinaryProductEndpoint

open ComputationalBitModel BinaryBlockDecoderMachine BinarySecondBlockDecoder
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)
open BinaryNaturalDivision (bitPolyTime_const bitPolyTime_tail)
open BinaryNativeApplicationParser (prefixBlocks skipBlocks bitPolyTime_prefixBlocks
  bitPolyTime_skipBlocks prefix_skip_length_le skipBlocks_length_le_sub)
open BinaryFramedListFold (stream foldStream foldStream_pack LinearAccumulatorGrowth)
open BinaryComplexFixedPrecision (Numerator pairCodec)
open BinaryComplexFixedPrecisionIteration (encodeFactors)
open BinaryUnaryFixedPrecisionUpdate (VectorData vectorCodec)
open BinaryIntegerArithmetic (integerCodec integerCodec_put)
noncomputable section

def component (v : VectorData) (b : Bool) : Numerator := if b then v.2 else v.1

def chooseComponent (bits : Binary) : Binary :=
  if (firstPayload bits).head? = some true then
    prefixBlocks 4 (skipBlocks 4 (secondPayload bits))
  else prefixBlocks 4 (secondPayload bits)

theorem bitPolyTime_chooseComponent : BitPolyTime chooseComponent := by
  have hp := (BinaryConditionalMachine.bitPolyTime_headEq true).comp bitPolyTime_firstPayload
  have ht := (bitPolyTime_prefixBlocks 4).comp
    ((bitPolyTime_skipBlocks 4).comp bitPolyTime_secondPayload)
  have hf := (bitPolyTime_prefixBlocks 4).comp bitPolyTime_secondPayload
  unfold chooseComponent
  simpa only [Function.comp_def, decide_eq_true_eq] using hp.cond ht hf

theorem chooseComponent_length (ys item : Binary) :
    (chooseComponent (pack ys item)).length ≤ item.length + 4 := by
  have h₀ := prefix_skip_length_le 4 item
  have h₁ := prefix_skip_length_le 4 (skipBlocks 4 item)
  have h₂ := skipBlocks_length_le_sub 4 item
  simp only [chooseComponent, firstPayload_pack, secondPayload_pack]
  split_ifs <;> omega

theorem prefixBlocks_pair (a : Numerator) (suffix : Binary) :
    prefixBlocks 4 (pairCodec.put a ++ suffix) = pairCodec.put a := by
  simp only [pairCodec, Codec.pair, integerCodec_put, pack, List.append_assoc,
    prefixBlocks, firstPayload_block_append, afterFirstBlock_block_append, List.append_nil]

theorem skipBlocks_pair (a : Numerator) (suffix : Binary) :
    skipBlocks 4 (pairCodec.put a ++ suffix) = suffix := by
  simp only [pairCodec, Codec.pair, integerCodec_put, pack, List.append_assoc,
    skipBlocks, afterFirstBlock_block_append]

theorem chooseComponent_encoded (ys : Binary) (v : VectorData) :
    chooseComponent (pack ys (vectorCodec.put v)) =
      pairCodec.put (component v (decide (ys.head? = some true))) := by
  simp only [chooseComponent, firstPayload_pack, secondPayload_pack,
    vectorCodec, Codec.pair]
  rw [skipBlocks_pair, prefixBlocks_pair]
  have h := prefixBlocks_pair v.2 []
  simp only [List.append_nil] at h
  rw [h]
  by_cases hb : ys.head? = some true <;> simp [hb, component]

def selectionStep (bits : Binary) : Binary :=
  pack (firstPayload (firstPayload bits)).tail
    (secondPayload (firstPayload bits) ++
      block (chooseComponent (pack (firstPayload (firstPayload bits)) (secondPayload bits))))

theorem bitPolyTime_selectionStep : BitPolyTime selectionStep := by
  have hy := bitPolyTime_firstPayload.comp bitPolyTime_firstPayload
  have ha := bitPolyTime_secondPayload.comp bitPolyTime_firstPayload
  have hs := bitPolyTime_chooseComponent.comp (hy.pair bitPolyTime_secondPayload)
  unfold selectionStep
  simpa only [Function.comp_def, pack, binaryCodec] using
    (bitPolyTime_tail.comp hy).pair (ha.append (BinaryCodecMachine.bitPolyTime_block.comp hs))

theorem pack_payloads_length (bits : Binary) :
    2 * (firstPayload bits).length + 2 * (secondPayload bits).length + 2 ≤ bits.length + 2 := by
  have h := prefix_skip_length_le 2 bits
  simp only [secondPayload]
  simp only [prefixBlocks, List.length_append, length_block,
    List.length_nil, Nat.add_zero] at h
  omega

theorem selectionStep_growth : LinearAccumulatorGrowth selectionStep 22 := by
  intro acc item
  have hacc := pack_payloads_length acc
  have hs := chooseComponent_length (firstPayload acc) item
  have ht : (firstPayload acc).tail.length ≤ (firstPayload acc).length := by
    simp only [List.length_tail]; omega
  simp only [selectionStep, firstPayload_pack, secondPayload_pack]
  have hp (a b : Binary) : (pack a b).length = 2*a.length + 2*b.length + 2 := by
    simp only [pack, List.length_append, length_block]; omega
  rw [hp, List.length_append,length_block]
  omega

theorem bitPolyTime_selectionFold : BitPolyTime (foldStream selectionStep) :=
  BinaryFramedListFold.bitPolyTime_foldStream_linear bitPolyTime_selectionStep selectionStep_growth (by decide)

/-- Input consists of an escaped framed array and escaped physical output bits. -/
def selectFactors (bits : Binary) : Binary :=
  secondPayload (foldStream selectionStep (pack (pack (secondPayload bits) []) (firstPayload bits)))

theorem bitPolyTime_selectFactors : BitPolyTime selectFactors := by
  have hinput := (bitPolyTime_secondPayload.pair (bitPolyTime_const [])).pair bitPolyTime_firstPayload
  unfold selectFactors
  simpa only [Function.comp_def, pack, binaryCodec] using
    bitPolyTime_secondPayload.comp (bitPolyTime_selectionFold.comp hinput)

def selectedFactors : List VectorData → Binary → List Numerator
  | [], _ => []
  | v :: vs, ys => component v (decide (ys.head? = some true)) :: selectedFactors vs ys.tail

@[simp] theorem selectedFactors_length (states : List VectorData) (ys : Binary) :
    (selectedFactors states ys).length = states.length := by
  induction states generalizing ys with
  | nil => rfl
  | cons v vs ih => simp only [selectedFactors, List.length_cons, ih]

theorem selectionStep_encoded (ys acc : Binary) (v : VectorData) :
    selectionStep (pack (pack ys acc) (vectorCodec.put v)) =
      pack ys.tail (acc ++ block (pairCodec.put (component v (decide (ys.head? = some true))))) := by
  simp only [selectionStep, firstPayload_pack, secondPayload_pack, chooseComponent_encoded]

theorem selection_fold_encoded (states : List VectorData) (ys acc : Binary) :
    (states.map vectorCodec.put).foldl (fun a item => selectionStep (pack a item)) (pack ys acc) =
      pack (ys.drop states.length) (acc ++ stream ((selectedFactors states ys).map pairCodec.put)) := by
  induction states generalizing ys acc with
  | nil => simp [selectedFactors, stream]
  | cons v vs ih =>
    simp only [List.map_cons, List.foldl_cons, selectionStep_encoded, ih,
      selectedFactors, List.map_cons, BinaryFramedListFold.stream_cons, List.append_assoc, List.length_cons]
    congr 1
    cases ys <;> simp

theorem selectFactors_encoded (states : List VectorData) (ys : Binary) :
    selectFactors (pack (stream (states.map vectorCodec.put)) ys) =
      stream ((selectedFactors states ys).map pairCodec.put) := by
  simp only [selectFactors, firstPayload_pack, secondPayload_pack, foldStream_pack,
    selection_fold_encoded, List.nil_append]

end
end AdditiveDichotomyRebuild.BinaryProductEndpoint
