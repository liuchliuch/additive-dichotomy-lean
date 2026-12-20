import AdditiveDichotomyRebuild.BinaryIntegerPolynomial
import AdditiveDichotomyRebuild.RationalToDyadicFlatten

/-! Streaming common-denominator complex rational data. Both signed numerators
share one natural denominator; no reduction or canonical-input premise is used. -/
namespace AdditiveDichotomyRebuild.BinaryComplexRationalArithmetic
open ComputationalBitModel Computability BinaryIntegerArithmetic BinaryIntegerPolynomial
open BinaryBlockDecoderMachine BinarySecondBlockDecoder
noncomputable section
set_option backward.isDefEq.respectTransparency false

abbrev Data := ℤ × ℤ × ℕ

def codec : Codec Data := integerCodec.pair (integerCodec.pair natCodec)

def Valid (a : Data) : Prop := 0 < a.2.2

noncomputable def value (a : Data) : ℂ :=
  ((a.1 : ℂ) + (a.2.1 : ℂ) * Complex.I) / (a.2.2 : ℂ)

def addData (a b : Data) : Data :=
  (a.1 * (b.2.2 : ℤ) + b.1 * (a.2.2 : ℤ),
   a.2.1 * (b.2.2 : ℤ) + b.2.1 * (a.2.2 : ℤ), a.2.2 * b.2.2)

def multiplyData (a b : Data) : Data :=
  (a.1 * b.1 - a.2.1 * b.2.1, a.1 * b.2.1 + a.2.1 * b.1, a.2.2 * b.2.2)

def conjugateData (a : Data) : Data := (a.1, -a.2.1, a.2.2)

def normSqData (a : Data) : Data := (a.1 * a.1 + a.2.1 * a.2.1, 0, a.2.2 * a.2.2)

theorem addData_valid {a b : Data} (ha : Valid a) (hb : Valid b) : Valid (addData a b) :=
  Nat.mul_pos ha hb

theorem multiplyData_valid {a b : Data} (ha : Valid a) (hb : Valid b) : Valid (multiplyData a b) :=
  Nat.mul_pos ha hb

theorem conjugateData_valid {a : Data} (ha : Valid a) : Valid (conjugateData a) := ha

theorem normSqData_valid {a : Data} (ha : Valid a) : Valid (normSqData a) := Nat.mul_pos ha ha

/-- Total raw component interpretation, even when the streaming codec rejects. -/
def denominatorPayload (bits : Binary) : Binary := firstPayload (afterInteger (afterInteger bits))
def afterData (bits : Binary) : Binary := afterFirstBlock (afterInteger (afterInteger bits))
def rawData (bits : Binary) : Data :=
  (partsValue bits, partsValue (afterInteger bits), decodeNat (denominatorPayload bits))

theorem bitPolyTime_denominatorPayload : BitPolyTime denominatorPayload :=
  bitPolyTime_firstPayload.comp (bitPolyTime_afterInteger.comp bitPolyTime_afterInteger)

theorem bitPolyTime_afterData : BitPolyTime afterData :=
  bitPolyTime_afterFirstBlock.comp (bitPolyTime_afterInteger.comp bitPolyTime_afterInteger)

/-- Successful parsing supplies exact component semantics and the exact
unconsumed suffix, including noncanonical signed and natural payloads. -/
theorem codec_get_components (bits tail : Binary) (a : Data)
    (h : codec.get bits = some (a, tail)) : rawData bits = a ∧ afterData bits = tail := by
  cases hr : integerCodec.get bits with
  | none => simp [codec, Codec.pair, hr] at h
  | some r =>
      rcases r with ⟨re, rest⟩
      cases hi : integerCodec.get rest with
      | none => simp [codec, Codec.pair, hr, hi] at h
      | some q =>
          rcases q with ⟨im, rest'⟩
          cases hd : natCodec.get rest' with
          | none => simp [codec, Codec.pair, hr, hi, hd] at h
          | some s =>
              rcases s with ⟨den, final⟩
              have he : ((re, im, den), final) = (a, tail) := by
                simpa [codec, Codec.pair, hr, hi, hd] using h
              cases he
              obtain ⟨hre, hrest⟩ := integerCodec_get_parts bits rest re hr
              obtain ⟨him, hrest'⟩ := integerCodec_get_parts rest rest' im hi
              obtain ⟨hden, hfinal⟩ := natCodec_get_payload rest' tail den hd
              simp only [rawData, denominatorPayload, afterData, hre, hrest, him, hrest', hden, hfinal]
              exact ⟨True.intro, True.intro⟩

@[simp] theorem rawData_codec_put (a : Data) : rawData (codec.put a) = a :=
  (codec_get_components (codec.put a) [] a (by simpa using codec.get_put a [])).1

@[simp] theorem codec_put (a : Data) :
    codec.put a = integerCodec.put a.1 ++ (integerCodec.put a.2.1 ++ natCodec.put a.2.2) := rfl

end
end AdditiveDichotomyRebuild.BinaryComplexRationalArithmetic
