import AdditiveDichotomyRebuild.BinaryNaturalPowerSize
import AdditiveDichotomyRebuild.BinarySuffixMachine

/-!
# Actual polynomial-time natural powers with unary exponents

The algorithm stores the original decoded base payload and a canonical
accumulator initially equal to one. Each physical clock tick runs the
existing exact multiplication machine. The quadratic intermediate-size
bound is proved internally, so the final runtime theorem has no size or
arithmetic-computability hypothesis. Noncanonical accepted base payloads
retain Mathlib's actual `decodeNat` meaning.
-/
namespace AdditiveDichotomyRebuild.BinaryNaturalPower

open ComputationalBitModel Computability
open BinaryBlockDecoderMachine BinarySecondBlockDecoder

/-- A constant one is produced by real composition: encode and skip the
entire input block, then append the fixed canonical one payload. -/
theorem bitPolyTime_onePayload : BitPolyTime (fun _ : Binary => encodeNat 1) := by
  have hzero := bitPolyTime_afterFirstBlock.comp BinaryCodecMachine.bitPolyTime_block
  have hone := (BinarySuffixMachine.bitPolyTime_append_fixed [true]).comp hzero
  have hz (bits : Binary) : afterFirstBlock (block bits) = [] := by
    simpa using afterFirstBlock_block_append bits []
  have he : encodeNat 1 = [true] := by decide
  simpa only [Function.comp_def, hz, List.nil_append, he] using hone

def initialState (bits : Binary) : Binary := pack (firstPayload bits) (encodeNat 1)

def powerInput (bits : Binary) : Binary := pack (initialState bits) (secondPayload bits)

def powerPayload (bits : Binary) : Binary := secondPayload (unaryIteration step (powerInput bits))

def powerBlocks (bits : Binary) : Binary := block (powerPayload bits)

theorem bitPolyTime_initialState : BitPolyTime initialState :=
  bitPolyTime_firstPayload.pair bitPolyTime_onePayload

theorem bitPolyTime_powerInput : BitPolyTime powerInput :=
  bitPolyTime_initialState.pair bitPolyTime_secondPayload

/-- All finite machines are concrete: decode, initialize, run the bounded
multiplication loop, and project the accumulator. -/
theorem bitPolyTime_powerPayload : BitPolyTime powerPayload :=
  bitPolyTime_secondPayload.comp
    ((bitPolyTime_step.unaryIteration stateSize step_polynomialIntermediateSize).comp
      bitPolyTime_powerInput)

theorem bitPolyTime_powerBlocks : BitPolyTime powerBlocks :=
  BinaryCodecMachine.bitPolyTime_block.comp bitPolyTime_powerPayload

/-- Exact accumulator invariant, including the zero exponent and zero base. -/
theorem iterate_power (base : Binary) (count : ℕ) :
    step^[count] (pack base (encodeNat 1)) = pack base (encodeNat ((decodeNat base) ^ count)) := by
  induction count with
  | zero => simp
  | succ count ih =>
      rw [Function.iterate_succ_apply', ih, step_pack, decode_encodeNat]
      simp [pow_succ, Nat.mul_comm]

/-- Total semantics on every bitstring, with the same malformed-block
fallbacks as the existing concrete total decoders. -/
theorem powerPayload_formula (bits : Binary) :
    powerPayload bits = encodeNat ((decodeNat (firstPayload bits)) ^ (secondPayload bits).length) := by
  simp only [powerPayload, unaryIteration, powerInput, firstPayload_pack, secondPayload_pack,
    initialState, iterate_power]

theorem powerBlocks_formula (bits : Binary) :
    powerBlocks bits = natCodec.put ((decodeNat (firstPayload bits)) ^ (secondPayload bits).length) :=
  congrArg block (powerPayload_formula bits)

/-- Exact canonical codec output for every accepted base and unary clock
payload, including noncanonical natural base encodings and trailing data. -/
theorem powerBlocks_accepted_exact (bits tail suffix : Binary) (a : ℕ) (clock : Binary)
    (ha : natCodec.get bits = some (a, tail))
    (hk : readBlock tail = some (clock, suffix)) :
    powerBlocks bits = natCodec.put (a ^ clock.length) := by
  cases hp : readBlock bits with
  | none => simp [natCodec, hp] at ha
  | some pair =>
      obtain ⟨base, rest⟩ := pair
      simp only [natCodec, hp, Option.map_some, Option.some.injEq, Prod.mk.injEq] at ha
      obtain ⟨rfl, rfl⟩ := ha
      rw [powerBlocks_formula]
      simp [firstPayload, secondPayload, afterFirstBlock, hp, hk]

/-- The requested pair framing: `natCodec a` followed by an escaped unary
exponent. Runtime is polynomial in the encoded base length plus the unary
count, and the output is exactly `natCodec (a ^ count)`. -/
theorem powerBlocks_on_encoded_pair (a count : ℕ) :
    powerBlocks (natCodec.put a ++ block (List.replicate count true)) =
      natCodec.put (a ^ count) := by
  have h := powerBlocks_accepted_exact
    (natCodec.put a ++ block (List.replicate count true))
    (block (List.replicate count true)) [] a (List.replicate count true)
    (natCodec.get_put a _) (by simpa using readBlock_block_append (List.replicate count true) [])
  simpa using h

theorem powerBlocks_natCodec_decodes (bits tail suffix : Binary) (a : ℕ) (clock : Binary)
    (ha : natCodec.get bits = some (a, tail))
    (hk : readBlock tail = some (clock, suffix)) :
    natCodec.decode (powerBlocks bits) = some (a ^ clock.length) := by
  rw [powerBlocks_accepted_exact bits tail suffix a clock ha hk]
  exact Codec.decode_put _ _

end AdditiveDichotomyRebuild.BinaryNaturalPower
