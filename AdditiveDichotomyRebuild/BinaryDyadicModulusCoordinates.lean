import AdditiveDichotomyRebuild.BinaryDyadicModulusError
import AdditiveDichotomyRebuild.BinaryDyadicArithmetic

/-! Actual prefix parsing for two dyadic coordinates and a unary precision
clock. Accepted signs, noncanonical naturals and suffixes are preserved. -/
namespace AdditiveDichotomyRebuild.BinaryDyadicModulus

open ComputationalBitModel BinaryAlgebraicComplexApproximation
open BinaryBlockDecoderMachine BinarySecondBlockDecoder
open BinaryDyadicArithmetic (magnitudePayload exponentPayload)

def afterDyadic (bits : Binary) : Binary :=
  afterFirstBlock (afterFirstBlock (afterFirstBlock bits))

def firstMagnitude (bits : Binary) : Binary := magnitudePayload bits
def secondMagnitude (bits : Binary) : Binary := magnitudePayload (afterDyadic bits)
def sharedExponent (bits : Binary) : Binary := exponentPayload bits
def precisionClock (bits : Binary) : Binary := firstPayload (afterDyadic (afterDyadic bits))

theorem bitPolyTime_afterDyadic : BitPolyTime afterDyadic :=
  bitPolyTime_afterFirstBlock.comp (bitPolyTime_afterFirstBlock.comp bitPolyTime_afterFirstBlock)

theorem bitPolyTime_firstMagnitude : BitPolyTime firstMagnitude :=
  BinaryDyadicArithmetic.bitPolyTime_magnitudePayload

theorem bitPolyTime_secondMagnitude : BitPolyTime secondMagnitude :=
  BinaryDyadicArithmetic.bitPolyTime_magnitudePayload.comp bitPolyTime_afterDyadic

theorem bitPolyTime_sharedExponent : BitPolyTime sharedExponent :=
  BinaryDyadicArithmetic.bitPolyTime_exponentPayload

theorem bitPolyTime_precisionClock : BitPolyTime precisionClock :=
  bitPolyTime_firstPayload.comp (bitPolyTime_afterDyadic.comp bitPolyTime_afterDyadic)

theorem afterDyadic_accepted (bits rest : Binary) (d : ComputationalBitModel.Dyadic)
    (hd : dyadicCodec.get bits = some (d, rest)) : afterDyadic bits = rest := by
  obtain ⟨r, t, hs, hn, he⟩ := BinaryDyadicArithmetic.dyadicCodec_get_parts bits rest d hd
  have hr : afterFirstBlock bits = r := by simp [afterFirstBlock, hs]
  have ht := (BinaryIntegerArithmetic.natCodec_get_payload r t d.2.1 hn).2
  have hu := (BinaryIntegerArithmetic.natCodec_get_payload t rest d.2.2 he).2
  simp only [afterDyadic, hr, ht, hu]

theorem complexCodec_get_parts (bits rest : Binary) (d : DyadicComplex)
    (hd : complexCodec.get bits = some (d, rest)) :
    ∃ tail, dyadicCodec.get bits = some (d.1, tail) ∧
      dyadicCodec.get tail = some (d.2, rest) := by
  cases ha : dyadicCodec.get bits with
  | none => simp [complexCodec, Codec.pair, ha] at hd
  | some p =>
      obtain ⟨a, tail⟩ := p
      cases hb : dyadicCodec.get tail with
      | none => simp [complexCodec, Codec.pair, ha, hb] at hd
      | some q =>
          obtain ⟨b, final⟩ := q
          have he : ((a, b), final) = (d, rest) := by
            simpa [complexCodec, Codec.pair, ha, hb] using hd
          cases he
          exact ⟨tail, rfl, hb⟩

theorem payloads_of_acceptance (bits rest suffix clock : Binary) (d : DyadicComplex)
    (hd : complexCodec.get bits = some (d, rest))
    (hc : readBlock rest = some (clock, suffix)) :
    Computability.decodeNat (firstMagnitude bits) = d.1.2.1 ∧
    Computability.decodeNat (secondMagnitude bits) = d.2.2.1 ∧
    Computability.decodeNat (sharedExponent bits) = d.1.2.2 ∧
    precisionClock bits = clock := by
  obtain ⟨tail, ha, hb⟩ := complexCodec_get_parts bits rest d hd
  have hpa := BinaryDyadicArithmetic.payloads_of_dyadic_acceptance bits tail d.1 ha
  have hpb := BinaryDyadicArithmetic.payloads_of_dyadic_acceptance tail rest d.2 hb
  have hta := afterDyadic_accepted bits tail d.1 ha
  have htb := afterDyadic_accepted tail rest d.2 hb
  exact ⟨hpa.1, by simpa only [secondMagnitude, hta] using hpb.1, hpa.2,
    by simp only [precisionClock, hta, htb, firstPayload, hc, Option.map_some, Option.getD_some]⟩

end AdditiveDichotomyRebuild.BinaryDyadicModulus
