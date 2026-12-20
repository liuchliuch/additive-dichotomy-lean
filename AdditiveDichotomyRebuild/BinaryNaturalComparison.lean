import AdditiveDichotomyRebuild.BinaryNaturalComparisonMachine

/-! Total finite-machine comparison of two escaped natural payloads. The
output is exactly one Boolean bit, true precisely when the first decoded
natural is at most the second. Accepted noncanonical payloads retain Mathlib's
actual `decodeNat` meaning through the proved preparation machine. -/
namespace AdditiveDichotomyRebuild.BinaryNaturalComparison

open ComputationalBitModel Computability BinaryAdditionMachine BinaryPairPreparation

def compareBit (bits : Binary) : Bool := scan true (prepare bits)

def compareBlocks (bits : Binary) : Binary := [compareBit bits]

theorem bitPolyTime_compareBlocks : BitPolyTime compareBlocks :=
  bitPolyTime_rawOutput.comp bitPolyTime_prepare

theorem compareBit_accepted (bits a tail b suffix : Binary)
    (ha : readBlock bits = some (a, tail))
    (hb : readBlock tail = some (b, suffix)) :
    compareBit bits = true ↔ decodeNat a ≤ decodeNat b := by
  unfold compareBit
  rw [scan_le, prepare_accepted bits a tail b suffix ha hb,
    (interleave_values (normalizePayload a) (normalizePayload b)).1,
    (interleave_values (normalizePayload a) (normalizePayload b)).2,
    ← decodeNat_eq_valueBits _ (normalizePayload_canonical a),
    ← decodeNat_eq_valueBits _ (normalizePayload_canonical b),
    normalizePayload_decodeNat, normalizePayload_decodeNat]

theorem compareBlocks_accepted_exact (bits a tail b suffix : Binary)
    (ha : readBlock bits = some (a, tail))
    (hb : readBlock tail = some (b, suffix)) :
    compareBlocks bits = [decide (decodeNat a ≤ decodeNat b)] := by
  have he : compareBit bits = decide (decodeNat a ≤ decodeNat b) := by
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    exact compareBit_accepted bits a tail b suffix ha hb
  exact congrArg (fun b => [b]) he

/-- Exact output on all accepted natural-codec pairs, including arbitrary
noncanonical payloads and an ignored suffix after the second block. -/
theorem compareBlocks_natCodec_exact (bits tail suffix : Binary) (a b : ℕ)
    (ha : natCodec.get bits = some (a, tail))
    (hb : natCodec.get tail = some (b, suffix)) :
    compareBlocks bits = [decide (a ≤ b)] := by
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
          exact compareBlocks_accepted_exact bits x rest y final hp hq

theorem compareBlocks_natCodec_iff (bits tail suffix : Binary) (a b : ℕ)
    (ha : natCodec.get bits = some (a, tail))
    (hb : natCodec.get tail = some (b, suffix)) :
    compareBlocks bits = [true] ↔ a ≤ b := by
  rw [compareBlocks_natCodec_exact bits tail suffix a b ha hb]
  simp

theorem compareBlocks_on_encoded_pair (a b : ℕ) :
    compareBlocks (natCodec.put a ++ natCodec.put b) = [decide (a ≤ b)] := by
  apply compareBlocks_natCodec_exact _ (natCodec.put b) [] a b
  · exact natCodec.get_put a _
  · simpa using natCodec.get_put b []

end AdditiveDichotomyRebuild.BinaryNaturalComparison
