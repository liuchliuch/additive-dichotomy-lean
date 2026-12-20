import AdditiveDichotomyRebuild.BinaryNaturalSubtractionMachine

/-! Saturating subtraction on the actual natural codec. The finite preparation
machine materializes implicit leading bits in accepted noncanonical payloads;
the finite borrow machine computes the difference, clears underflow, and trims
high zeros. The output is exactly the canonical escaped natural encoding. -/
namespace AdditiveDichotomyRebuild.BinaryNaturalSubtraction

open ComputationalBitModel Computability BinaryAdditionMachine BinaryPairPreparation

def differencePayload (bits : Binary) : Binary := rawSubtract (prepare bits)

def differenceBlocks (bits : Binary) : Binary := block (differencePayload bits)

theorem bitPolyTime_differencePayload : BitPolyTime differencePayload :=
  bitPolyTime_rawSubtract.comp bitPolyTime_prepare

theorem bitPolyTime_differenceBlocks : BitPolyTime differenceBlocks :=
  BinaryCodecMachine.bitPolyTime_block.comp bitPolyTime_differencePayload

theorem differencePayload_canonical (bits : Binary) : Canonical (differencePayload bits) :=
  rawSubtract_canonical _

theorem differencePayload_accepted (bits a tail b suffix : Binary)
    (ha : readBlock bits = some (a, tail))
    (hb : readBlock tail = some (b, suffix)) :
    decodeNat (differencePayload bits) = decodeNat a - decodeNat b := by
  unfold differencePayload
  rw [decodeNat_eq_valueBits _ (rawSubtract_canonical _), rawSubtract_value,
    prepare_accepted bits a tail b suffix ha hb,
    (interleave_values (normalizePayload a) (normalizePayload b)).1,
    (interleave_values (normalizePayload a) (normalizePayload b)).2,
    ← decodeNat_eq_valueBits _ (normalizePayload_canonical a),
    ← decodeNat_eq_valueBits _ (normalizePayload_canonical b),
    normalizePayload_decodeNat, normalizePayload_decodeNat]

theorem differencePayload_accepted_exact (bits a tail b suffix : Binary)
    (ha : readBlock bits = some (a, tail))
    (hb : readBlock tail = some (b, suffix)) :
    differencePayload bits = encodeNat (decodeNat a - decodeNat b) := by
  have he := BinaryNaturalAddition.canonical_encode_decode (differencePayload bits)
    (differencePayload_canonical bits)
  rw [differencePayload_accepted bits a tail b suffix ha hb] at he
  exact he.symm

theorem differenceBlocks_accepted_exact (bits a tail b suffix : Binary)
    (ha : readBlock bits = some (a, tail))
    (hb : readBlock tail = some (b, suffix)) :
    differenceBlocks bits = natCodec.put (decodeNat a - decodeNat b) :=
  congrArg block (differencePayload_accepted_exact bits a tail b suffix ha hb)

/-- Every accepted pair is covered, including noncanonical natural payloads
and any suffix after the second escaped block. -/
theorem differenceBlocks_natCodec_exact (bits tail suffix : Binary) (a b : ℕ)
    (ha : natCodec.get bits = some (a, tail))
    (hb : natCodec.get tail = some (b, suffix)) :
    differenceBlocks bits = natCodec.put (a - b) := by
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
          exact differenceBlocks_accepted_exact bits x rest y final hp hq

theorem differenceBlocks_natCodec_accepted (bits tail suffix : Binary) (a b : ℕ)
    (ha : natCodec.get bits = some (a, tail))
    (hb : natCodec.get tail = some (b, suffix)) :
    natCodec.decode (differenceBlocks bits) = some (a - b) := by
  rw [differenceBlocks_natCodec_exact bits tail suffix a b ha hb]
  exact natCodec.decode_put _

theorem differenceBlocks_on_encoded_pair (a b : ℕ) :
    differenceBlocks (natCodec.put a ++ natCodec.put b) = natCodec.put (a - b) := by
  apply differenceBlocks_natCodec_exact _ (natCodec.put b) [] a b
  · exact natCodec.get_put a _
  · simpa using natCodec.get_put b []

end AdditiveDichotomyRebuild.BinaryNaturalSubtraction
