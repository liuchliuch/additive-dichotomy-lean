import AdditiveDichotomyRebuild.BinaryNaturalMultiplicationRun

/-!
# Actual polynomial-time multiplication of two escaped naturals

The concrete preparation machine interprets every payload according to
Mathlib's `decodeNat`, including its noncanonical implicit-high-bit convention.
The finite shift-add machine multiplies the resulting positional values and
clears its work storage. The concrete block encoder then returns exactly the
canonical natural codec output. The polynomial-time certificate composes these
three real finite machines; no arithmetic or loop-time oracle is assumed.
-/
namespace AdditiveDichotomyRebuild.BinaryNaturalMultiplication

open ComputationalBitModel Computability BinaryAdditionMachine BinaryPairPreparation

def productPayload (bits : Binary) : Binary := rawMultiply (prepare bits)

def productBlocks (bits : Binary) : Binary := block (productPayload bits)

theorem bitPolyTime_productPayload : BitPolyTime productPayload :=
  bitPolyTime_rawMultiply.comp bitPolyTime_prepare

theorem bitPolyTime_productBlocks : BitPolyTime productBlocks :=
  BinaryCodecMachine.bitPolyTime_block.comp bitPolyTime_productPayload

/-- Every accepted pair of raw payloads has the decoder's actual numerical
meaning, without requiring either payload to be a canonical encoding. -/
theorem productPayload_accepted (bits a tail b suffix : Binary)
    (ha : readBlock bits = some (a, tail))
    (hb : readBlock tail = some (b, suffix)) :
    decodeNat (productPayload bits) = decodeNat a * decodeNat b := by
  unfold productPayload
  rw [decodeNat_eq_valueBits _ (rawMultiply_canonical _), rawMultiply_value,
    prepare_accepted bits a tail b suffix ha hb,
    (interleave_values (normalizePayload a) (normalizePayload b)).1,
    (interleave_values (normalizePayload a) (normalizePayload b)).2,
    ← decodeNat_eq_valueBits _ (normalizePayload_canonical a),
    ← decodeNat_eq_valueBits _ (normalizePayload_canonical b),
    normalizePayload_decodeNat, normalizePayload_decodeNat]

theorem productBlocks_accepted_exact (bits a tail b suffix : Binary)
    (ha : readBlock bits = some (a, tail))
    (hb : readBlock tail = some (b, suffix)) :
    productBlocks bits = natCodec.put (decodeNat a * decodeNat b) := by
  have hc : Canonical (productPayload bits) := rawMultiply_canonical _
  have he := BinaryNaturalAddition.canonical_encode_decode (productPayload bits) hc
  rw [productPayload_accepted bits a tail b suffix ha hb] at he
  exact congrArg block he.symm

/-- The exact output on all inputs accepted by two successive natural-codec
reads, including noncanonical input payloads and an arbitrary final suffix. -/
theorem productBlocks_natCodec_exact (bits tail suffix : Binary) (a b : ℕ)
    (ha : natCodec.get bits = some (a, tail))
    (hb : natCodec.get tail = some (b, suffix)) :
    productBlocks bits = natCodec.put (a * b) := by
  cases hp : readBlock bits with
  | none => simp [natCodec, hp] at ha
  | some p =>
      rcases p with ⟨x, rest⟩
      simp only [natCodec, hp, Option.map_some, Option.some.injEq, Prod.mk.injEq] at ha
      rcases ha with ⟨rfl, rfl⟩
      cases hq : readBlock rest with
      | none => simp [natCodec, hq] at hb
      | some q =>
          rcases q with ⟨y, final⟩
          simp only [natCodec, hq, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
          rcases hb with ⟨rfl, rfl⟩
          exact productBlocks_accepted_exact bits x rest y final hp hq

theorem productBlocks_on_encoded_pair (a b : ℕ) :
    productBlocks (natCodec.put a ++ natCodec.put b) = natCodec.put (a * b) := by
  apply productBlocks_natCodec_exact _ (natCodec.put b) [] a b
  · exact natCodec.get_put a _
  · simpa using natCodec.get_put b []

theorem productBlocks_natCodec_decodes (bits tail suffix : Binary) (a b : ℕ)
    (ha : natCodec.get bits = some (a, tail))
    (hb : natCodec.get tail = some (b, suffix)) :
    natCodec.decode (productBlocks bits) = some (a * b) := by
  rw [productBlocks_natCodec_exact bits tail suffix a b ha hb]
  exact Codec.decode_put _ _

end AdditiveDichotomyRebuild.BinaryNaturalMultiplication
