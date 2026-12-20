import AdditiveDichotomyRebuild.BinaryNaturalDivisionPrimitives
import Mathlib.Data.List.TakeDrop

/-!
# Finite-machine unary length and length-controlled prefix removal

Both operations are implemented by the already verified finite clock-loop
machine. The first appends one literal token per input bit; the second
performs one actual stack pop per bit of its second decoded payload.
The intermediate-size bounds are proved internally on arbitrary words.
-/
namespace AdditiveDichotomyRebuild.BinaryUnaryLengthMachine

open ComputationalBitModel BinaryBlockDecoderMachine BinarySecondBlockDecoder
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)
open BinaryNaturalDivision (bitPolyTime_const bitPolyTime_tail)

private def appendTrue (bits : Binary) : Binary := bits ++ [true]

private theorem appendTrue_iterate (bits : Binary) (count : ℕ) :
    appendTrue^[count] bits = bits ++ List.replicate count true := by
  induction count with
  | zero => simp
  | succ count ih =>
      rw [Function.iterate_succ_apply', ih]
      simp only [appendTrue, List.replicate_succ', List.append_assoc]

private theorem appendTrue_intermediateSize :
    PolynomialIntermediateSize appendTrue Polynomial.X := by
  intro bits count stage hs
  simp only [appendTrue_iterate, List.length_append, List.length_replicate, Polynomial.eval_X]
  omega

/-- Emit one true token for every input bit, regardless of its value. -/
def lengthClock (bits : Binary) : Binary := List.replicate bits.length true

theorem bitPolyTime_lengthClock : BitPolyTime lengthClock := by
  have happend : BitPolyTime appendTrue := BinarySuffixMachine.bitPolyTime_append_fixed [true]
  have hloop := happend.unaryIteration Polynomial.X appendTrue_intermediateSize
  have h := hloop.comp ((bitPolyTime_const []).pair bitPolyTime_id)
  have hformula (bits : Binary) :
      unaryIteration appendTrue (binaryCodec.put [] ++ binaryCodec.put bits) = lengthClock bits := by
    change unaryIteration appendTrue (pack [] bits) = lengthClock bits
    simp only [unaryIteration, firstPayload_pack, secondPayload_pack, appendTrue_iterate,
      List.nil_append, lengthClock]
  simpa only [Function.comp_def, id_eq, hformula] using h

@[simp] theorem lengthClock_length (bits : Binary) : (lengthClock bits).length = bits.length := by
  simp [lengthClock]

private theorem tail_intermediateSize :
    PolynomialIntermediateSize (fun bits : Binary => bits.tail) Polynomial.X := by
  intro bits count stage _
  simp only [List.tail_iterate, List.length_drop, Polynomial.eval_X]
  omega

/-- Remove as many bits from the first payload as there are bits in the
second payload. All malformed framing is handled by the total decoders. -/
def dropByLength (bits : Binary) : Binary :=
  (firstPayload bits).drop (secondPayload bits).length

theorem dropByLength_eq_iteration (bits : Binary) :
    dropByLength bits = unaryIteration (fun xs : Binary => xs.tail) bits := by
  simp only [dropByLength, unaryIteration, List.tail_iterate]

theorem bitPolyTime_dropByLength : BitPolyTime dropByLength := by
  have h := bitPolyTime_tail.unaryIteration Polynomial.X tail_intermediateSize
  have he : dropByLength = unaryIteration (fun xs : Binary => xs.tail) :=
    funext dropByLength_eq_iteration
  rw [he]
  exact h

@[simp] theorem dropByLength_pack (payload clock : Binary) :
    dropByLength (pack payload clock) = payload.drop clock.length := by
  simp only [dropByLength, firstPayload_pack, secondPayload_pack]

theorem dropByLength_length (bits : Binary) :
    (dropByLength bits).length = (firstPayload bits).length - (secondPayload bits).length := by
  simp only [dropByLength, List.length_drop]

/-- The existing total decoder bound, available from the helper's namespace. -/
theorem firstPayload_length_le (bits : Binary) : (firstPayload bits).length ≤ bits.length :=
  BinaryNaturalPower.firstPayload_length_le bits

end AdditiveDichotomyRebuild.BinaryUnaryLengthMachine
