import AdditiveDichotomyRebuild.RationalToDyadic
import AdditiveDichotomyRebuild.CodecAppendSemantics

/-! Exact dyadic squaring by actual finite bit machines. The exponent stays in
binary: doubling it does not materialize its power of two. Correctness covers
every accepted codec prefix, including noncanonical naturals, negative zero,
and arbitrary trailing suffixes; the machine is total on malformed inputs too. -/
namespace AdditiveDichotomyRebuild.BinaryDyadicArithmetic
open ComputationalBitModel Computability BinaryBlockDecoderMachine BinarySecondBlockDecoder
  BinaryNaturalPower BinaryNaturalMultiplication BinaryNaturalAddition
open BinaryNaturalDivision (bitPolyTime_const sumPayload_pack)
open BinaryIntegerArithmetic (natCodec_get_payload)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

def square (d : ComputationalBitModel.Dyadic) : ComputationalBitModel.Dyadic := (false, d.2.1 ^ 2, 2 * d.2.2)

def magnitudePayload (bits : Binary) : Binary := secondPayload bits

def exponentPayload (bits : Binary) : Binary := secondPayload (afterFirstBlock bits)

def squareMagnitudePayload (bits : Binary) : Binary :=
  productPayload (pack (magnitudePayload bits) (magnitudePayload bits))

def doubleExponentPayload (bits : Binary) : Binary :=
  sumPayload (pack (exponentPayload bits) (exponentPayload bits))

def squareOutput (bits : Binary) : Binary :=
  block [false] ++ (block (squareMagnitudePayload bits) ++ block (doubleExponentPayload bits))

theorem bitPolyTime_magnitudePayload : BitPolyTime magnitudePayload := bitPolyTime_secondPayload

theorem bitPolyTime_exponentPayload : BitPolyTime exponentPayload :=
  bitPolyTime_secondPayload.comp bitPolyTime_afterFirstBlock

theorem bitPolyTime_squareMagnitudePayload : BitPolyTime squareMagnitudePayload :=
  bitPolyTime_productPayload.comp (bitPolyTime_magnitudePayload.pair bitPolyTime_magnitudePayload)

theorem bitPolyTime_doubleExponentPayload : BitPolyTime doubleExponentPayload :=
  bitPolyTime_sumPayload.comp (bitPolyTime_exponentPayload.pair bitPolyTime_exponentPayload)

/-- A concrete composite finite machine, with a polynomial step bound on all
binary inputs. Copying, framing, decoding, multiplication and addition are each
implemented by already verified actual finite machines. -/
theorem bitPolyTime_squareOutput : BitPolyTime squareOutput := by
  have hn := BinaryCodecMachine.bitPolyTime_block.comp bitPolyTime_squareMagnitudePayload
  have he := BinaryCodecMachine.bitPolyTime_block.comp bitPolyTime_doubleExponentPayload
  exact (bitPolyTime_const (block [false])).append (hn.append he)

theorem squareOutput_formula (bits : Binary) :
    squareOutput bits = dyadicCodec.put
      (false, (decodeNat (magnitudePayload bits)) ^ 2, 2 * decodeNat (exponentPayload bits)) := by
  simp only [squareOutput, squareMagnitudePayload, doubleExponentPayload,
    productPayload_pack, sumPayload_pack, dyadicCodec, Codec.pair, binaryCodec, natCodec,
    pow_two, two_mul]

/-- A dyadic acceptance certificate exposes the three actual streaming reads;
no canonical encoding hypothesis is used. -/
theorem dyadicCodec_get_parts (bits suffix : Binary) (d : ComputationalBitModel.Dyadic)
    (hd : dyadicCodec.get bits = some (d, suffix)) :
    ∃ rest tail : Binary, readBlock bits = some ([d.1], rest) ∧
      natCodec.get rest = some (d.2.1, tail) ∧
      natCodec.get tail = some (d.2.2, suffix) := by
  cases hs : readBlock bits with
  | none => simp [dyadicCodec, binaryCodec, hs] at hd
  | some p =>
    rcases p with ⟨sign, rest⟩
    cases hn : natCodec.get rest with
    | none => simp [dyadicCodec, binaryCodec, Codec.pair, hs, hn] at hd
    | some q =>
      rcases q with ⟨a, tail⟩
      cases he : natCodec.get tail with
      | none => simp [dyadicCodec, binaryCodec, Codec.pair, hs, hn, he] at hd
      | some r =>
        rcases r with ⟨e, final⟩
        cases sign with
        | nil => simp [dyadicCodec, binaryCodec, Codec.pair, hs, hn, he] at hd
        | cons s sign =>
          cases sign with
          | cons t sign => simp [dyadicCodec, binaryCodec, Codec.pair, hs, hn, he] at hd
          | nil =>
            have hx : ((s, a, e), final) = (d, suffix) := by
              simpa [dyadicCodec, binaryCodec, Codec.pair, hs, hn, he] using hd
            cases hx
            exact ⟨rest, tail, rfl, hn, he⟩

theorem payloads_of_dyadic_acceptance (bits suffix : Binary) (d : ComputationalBitModel.Dyadic)
    (hd : dyadicCodec.get bits = some (d, suffix)) :
    decodeNat (magnitudePayload bits) = d.2.1 ∧ decodeNat (exponentPayload bits) = d.2.2 := by
  obtain ⟨rest, tail, hs, hn, he⟩ := dyadicCodec_get_parts bits suffix d hd
  have hrest : afterFirstBlock bits = rest := by simp [afterFirstBlock, hs]
  have hnum := natCodec_get_payload rest tail d.2.1 hn
  have hexp := natCodec_get_payload tail suffix d.2.2 he
  constructor
  · simpa only [magnitudePayload, secondPayload, hrest] using hnum.1
  · simpa only [exponentPayload, secondPayload, hrest, hnum.2] using hexp.1

/-- Exact canonical output for every accepted prefix, including either sign
of zero and all noncanonical numerator/exponent payloads. -/
theorem squareOutput_accepted_exact (bits suffix : Binary) (d : ComputationalBitModel.Dyadic)
    (hd : dyadicCodec.get bits = some (d, suffix)) :
    squareOutput bits = dyadicCodec.put (square d) := by
  have hp := payloads_of_dyadic_acceptance bits suffix d hd
  rw [squareOutput_formula, hp.1, hp.2]
  rfl

theorem squareOutput_on_encoded_suffix (d : ComputationalBitModel.Dyadic) (suffix : Binary) :
    squareOutput (dyadicCodec.put d ++ suffix) = dyadicCodec.put (square d) :=
  squareOutput_accepted_exact _ suffix d (dyadicCodec.get_put d suffix)

theorem squareOutput_accepted_decodes (bits suffix : Binary) (d : ComputationalBitModel.Dyadic)
    (hd : dyadicCodec.get bits = some (d, suffix)) :
    dyadicCodec.decode (squareOutput bits) = some (square d) := by
  rw [squareOutput_accepted_exact bits suffix d hd]
  exact Codec.decode_put _ _

theorem squareOutput_decode (bits : Binary) (d : ComputationalBitModel.Dyadic)
    (hd : dyadicCodec.decode bits = some d) :
    dyadicCodec.decode (squareOutput bits) = some (square d) :=
  squareOutput_accepted_decodes bits [] d (dyadicCodec.get_eq_of_decode_eq hd)

theorem square_value (d : ComputationalBitModel.Dyadic) : (square d).value = d.value ^ 2 := by
  rcases d with ⟨s,a,e⟩
  have hp : (2 : ℝ) ^ (2 * e) = ((2 : ℝ) ^ e) ^ 2 := by rw [Nat.mul_comm 2 e, pow_mul]
  cases s <;> simp only [square, ComputationalBitModel.Dyadic.value, Bool.false_eq_true, ite_false,
    ite_true, Nat.cast_pow, hp, one_mul] <;> ring

/-- Probability postprocessing endpoint: the produced dyadic is exactly the
square in real semantics, and its bit transformation has a real polynomial-time
machine certificate. -/
theorem squareOutput_correct (bits suffix : Binary) (d : ComputationalBitModel.Dyadic)
    (hd : dyadicCodec.get bits = some (d, suffix)) :
    ∃ out : ComputationalBitModel.Dyadic, dyadicCodec.decode (squareOutput bits) = some out ∧
      out.1 = false ∧ out.value = d.value ^ 2 :=
  ⟨square d, squareOutput_accepted_decodes bits suffix d hd, rfl, square_value d⟩

end AdditiveDichotomyRebuild.BinaryDyadicArithmetic
