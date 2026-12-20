import AdditiveDichotomyRebuild.BinaryNaturalDivisionStep
import Mathlib.Data.Int.NatAbs

/-! A streaming sign/magnitude integer codec. The sign is a singleton
escaped Boolean block (`true` means negative), followed by the existing
natural codec. Its parser accepts negative zero and all natural payloads
accepted by Mathlib's actual decoder. -/
namespace AdditiveDichotomyRebuild.BinaryIntegerArithmetic

open ComputationalBitModel Computability
open BinaryNaturalPower (pack)
open BinaryBlockDecoderMachine BinarySecondBlockDecoder

def signedValue (negative : Bool) (magnitude : ℕ) : ℤ :=
  if negative then -(magnitude : ℤ) else magnitude

def signCodec : Codec Bool where
  put s := block [s]
  get bits := (readBlock bits).bind fun p =>
    match p.1 with
    | [s] => some (s, p.2)
    | _ => none
  get_put s tail := by simp

theorem signCodec_get_iff (bits tail : Binary) (s : Bool) :
    signCodec.get bits = some (s, tail) ↔ readBlock bits = some ([s], tail) := by
  cases h : readBlock bits with
  | none => simp [signCodec, h]
  | some p =>
      rcases p with ⟨xs, rest⟩
      cases xs with
      | nil => simp [signCodec, h]
      | cons b xs =>
          cases xs with
          | nil => simp [signCodec, h]
          | cons c xs => simp [signCodec, h]

theorem signedValue_canonical (z : ℤ) :
    signedValue (decide (z < 0)) z.natAbs = z := by
  cases z with
  | ofNat n => simp [signedValue]
  | negSucc n => simp [signedValue]; omega

def integerCodec : Codec ℤ where
  put z := block [decide (z < 0)] ++ natCodec.put z.natAbs
  get bits := do
    let (s, rest) ← signCodec.get bits
    let (n, tail) ← natCodec.get rest
    pure (signedValue s n, tail)
  get_put z tail := by
    change (do
      let (s, rest) ← signCodec.get (signCodec.put (decide (z < 0)) ++ natCodec.put z.natAbs ++ tail)
      let (n, final) ← natCodec.get rest
      pure (signedValue s n, final)) = _
    simp [List.append_assoc, signedValue_canonical]

@[simp] theorem integerCodec_put (z : ℤ) :
    integerCodec.put z = pack [decide (z < 0)] (encodeNat z.natAbs) := rfl

theorem integerCodec_get_iff (bits tail : Binary) (z : ℤ) :
    integerCodec.get bits = some (z, tail) ↔
      ∃ (s : Bool) (n : ℕ) (rest : Binary),
        signCodec.get bits = some (s, rest) ∧ natCodec.get rest = some (n, tail) ∧
          signedValue s n = z := by
  cases hs : signCodec.get bits with
  | none => simp [integerCodec, hs]
  | some p =>
      rcases p with ⟨s, rest⟩
      cases hn : natCodec.get rest with
      | none => simp [integerCodec, hs, hn]
      | some q =>
          rcases q with ⟨n, final⟩
          simp [integerCodec, hs, hn, and_comm]

theorem natCodec_get_payload (bits tail : Binary) (n : ℕ)
    (h : natCodec.get bits = some (n, tail)) :
    decodeNat (firstPayload bits) = n ∧ afterFirstBlock bits = tail := by
  cases hr : readBlock bits with
  | none => simp [natCodec, hr] at h
  | some p =>
      rcases p with ⟨xs, rest⟩
      simp only [natCodec, hr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      simpa [firstPayload, afterFirstBlock, hr] using h

theorem natAbs_difference (p n : ℕ) :
    ((p : ℤ) - n).natAbs = (p - n) + (n - p) := by
  by_cases h : p ≤ n
  · rw [Int.natAbs_natCast_sub_natCast_of_le h, Nat.sub_eq_zero_of_le h, zero_add]
  · have h' : n ≤ p := by omega
    rw [Int.natAbs_natCast_sub_natCast_of_ge h', Nat.sub_eq_zero_of_le h', add_zero]

end AdditiveDichotomyRebuild.BinaryIntegerArithmetic
