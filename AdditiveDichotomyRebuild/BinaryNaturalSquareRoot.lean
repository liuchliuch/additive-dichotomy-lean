import AdditiveDichotomyRebuild.BinaryNaturalSquareRootSize
import AdditiveDichotomyRebuild.CodecAppendSemantics

/-! Exact integer square root by an actual polynomial-time finite machine.
The raw input is a binary natural payload, including noncanonical payloads.
The high-to-low search is charged by exactly one token per input bit plus
one implicit-high-bit round. -/
namespace AdditiveDichotomyRebuild.BinaryNaturalSquareRoot

open ComputationalBitModel Computability BinaryNaturalPower
open BinaryNaturalMultiplication BinaryNaturalDivision
open BinaryBlockDecoderMachine BinarySecondBlockDecoder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

def initialNumber (bits : Binary) : Binary := productPayload (pack bits (encodeNat 1))
def initialWeight (bits : Binary) : Binary := powerPayload (pack (encodeNat 2) bits)
def initialState (bits : Binary) : Binary := state (initialNumber bits) (initialWeight bits) (encodeNat 0)
def iterationInput (bits : Binary) : Binary := pack (initialState bits) (bits ++ [true])
def finalState (bits : Binary) : Binary := unaryIteration roundStep (iterationInput bits)
def rootPayload (bits : Binary) : Binary := quotientPayload (finalState bits)
def rootBlocks (bits : Binary) : Binary := block (rootPayload (firstPayload bits))

theorem bitPolyTime_initialNumber : BitPolyTime initialNumber :=
  bitPolyTime_productPayload.comp (bitPolyTime_id.pair (bitPolyTime_const (encodeNat 1)))

theorem bitPolyTime_initialWeight : BitPolyTime initialWeight :=
  bitPolyTime_powerPayload.comp ((bitPolyTime_const (encodeNat 2)).pair bitPolyTime_id)

theorem bitPolyTime_initialState : BitPolyTime initialState := by
  unfold initialState
  simpa only [state, pack, binaryCodec] using
    bitPolyTime_initialNumber.pair (bitPolyTime_initialWeight.pair (bitPolyTime_const (encodeNat 0)))

theorem bitPolyTime_finalState : BitPolyTime finalState := by
  unfold finalState iterationInput
  simpa only [Function.comp_def, pack, binaryCodec] using bitPolyTime_iterateRound.comp
    (bitPolyTime_initialState.pair (BinarySuffixMachine.bitPolyTime_append_fixed [true]))

theorem bitPolyTime_rootPayload : BitPolyTime rootPayload := by
  unfold rootPayload
  simpa only [Function.comp_def] using bitPolyTime_quotientPayload.comp bitPolyTime_finalState

theorem bitPolyTime_rootBlocks : BitPolyTime rootBlocks := by
  unfold rootBlocks
  simpa only [Function.comp_def] using
    BinaryCodecMachine.bitPolyTime_block.comp (bitPolyTime_rootPayload.comp bitPolyTime_firstPayload)

theorem initialState_formula (bits : Binary) :
    initialState bits = encodeState (decodeNat bits, 2 ^ bits.length, 0) := by
  simp only [initialState, initialNumber, initialWeight, productPayload_pack, decode_encodeNat,
    Nat.mul_one, powerPayload_formula, firstPayload_pack, secondPayload_pack]
  rfl

theorem finalState_formula (bits : Binary) :
    finalState bits = encodeState (arithmeticRound^[bits.length + 1] (decodeNat bits, 2 ^ bits.length, 0)) := by
  simp only [finalState, unaryIteration, iterationInput, firstPayload_pack, secondPayload_pack,
    List.length_append, List.length_singleton, initialState_formula, iterate_encodeState]

/-- Exact canonical output for the decoder's value of every input payload. -/
theorem rootPayload_formula (bits : Binary) :
    rootPayload bits = encodeNat (Nat.sqrt (decodeNat bits)) := by
  rw [rootPayload, finalState_formula, encodeState, quotientPayload_state]
  rw [arithmeticRound_sqrt (decodeNat bits) bits.length (decodeNat_lt_word_bound bits)]

/-- Every accepted noncanonical natural and every trailing suffix is covered. -/
theorem rootBlocks_accepted_exact (bits tail : Binary) (n : ℕ)
    (hn : natCodec.get bits = some (n, tail)) : rootBlocks bits = natCodec.put (Nat.sqrt n) := by
  cases hp : readBlock bits with
  | none => simp [natCodec, hp] at hn
  | some pair =>
      obtain ⟨payload, rest⟩ := pair
      simp only [natCodec, hp, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hn
      obtain ⟨rfl, rfl⟩ := hn
      simp only [rootBlocks, firstPayload, hp, Option.map_some, Option.getD_some,
        rootPayload_formula, natCodec]

theorem rootBlocks_decode (bits : Binary) (n : ℕ)
    (hn : natCodec.decode bits = some n) :
    natCodec.decode (rootBlocks bits) = some (Nat.sqrt n) := by
  rw [rootBlocks_accepted_exact bits [] n (natCodec.get_eq_of_decode_eq hn)]
  exact natCodec.decode_put _

end AdditiveDichotomyRebuild.BinaryNaturalSquareRoot
