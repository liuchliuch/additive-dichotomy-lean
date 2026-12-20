import AdditiveDichotomyRebuild.BinaryIntegerArithmetic
import AdditiveDichotomyRebuild.BinaryNaturalDivision

/-! Unary precision is converted to binary by a physically charged loop of
actual natural increments. The loop's intermediate size is proved for every
starting word, including malformed/noncanonical words. -/
namespace AdditiveDichotomyRebuild.RationalToDyadic

open ComputationalBitModel Computability BinaryAdditionMachine
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)
open BinaryNaturalDivision (bitPolyTime_const sumPayload_pack)
open BinaryNaturalAddition

def increment (bits : Binary) : Binary := sumPayload (pack bits (encodeNat 1))

theorem bitPolyTime_increment : BitPolyTime increment := by
  unfold increment
  simpa only [Function.comp_def, id_eq, pack, binaryCodec] using
    bitPolyTime_sumPayload.comp (bitPolyTime_id.pair (bitPolyTime_const (encodeNat 1)))

theorem increment_formula (bits : Binary) : increment bits = encodeNat (decodeNat bits + 1) := by
  simp only [increment, sumPayload_pack, decode_encodeNat]

theorem increment_length (bits : Binary) : (increment bits).length ≤ bits.length + 2 := by
  have hsize := BinaryNaturalPower.encode_decode_length bits
  have hvalue := BinaryNaturalPower.valueBits_lt_two_pow_length (encodeNat (decodeNat bits))
  rw [valueBits_encodeNat] at hvalue
  have hp : 0 < 2 ^ (encodeNat (decodeNat bits)).length := pow_pos (by decide) _
  have hlen : (encodeNat (decodeNat bits + 1)).length ≤ (encodeNat (decodeNat bits)).length + 1 := by
    apply BinaryNaturalPower.canonical_length_le _ (canonical_encodeNat _)
    rw [valueBits_encodeNat, pow_succ]
    omega
  rw [increment_formula]
  omega

theorem increment_iterate_length (bits : Binary) (count : ℕ) :
    (increment^[count] bits).length ≤ bits.length + 2 * count := by
  induction count with
  | zero => simp
  | succ count ih =>
      rw [Function.iterate_succ_apply']
      have h := increment_length (increment^[count] bits)
      omega

noncomputable def incrementStateSize : Polynomial ℕ := 2 * Polynomial.X + 2

theorem increment_polynomialIntermediateSize :
    PolynomialIntermediateSize increment incrementStateSize := by
  intro bits count stage hs
  have h := increment_iterate_length bits stage
  simp only [incrementStateSize, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_X, Polynomial.eval_ofNat]
  omega

def lengthPayload (bits : Binary) : Binary :=
  unaryIteration increment (pack (encodeNat 0) bits)

theorem bitPolyTime_lengthPayload : BitPolyTime lengthPayload := by
  unfold lengthPayload
  simpa only [Function.comp_def, pack, binaryCodec, id_eq] using
    (bitPolyTime_increment.unaryIteration incrementStateSize increment_polynomialIntermediateSize).comp
      ((bitPolyTime_const (encodeNat 0)).pair bitPolyTime_id)

theorem increment_iterate_encode (n count : ℕ) :
    increment^[count] (encodeNat n) = encodeNat (n + count) := by
  induction count with
  | zero => simp
  | succ count ih =>
      rw [Function.iterate_succ_apply', ih, increment_formula, decode_encodeNat]
      congr 1

theorem lengthPayload_formula (bits : Binary) : lengthPayload bits = encodeNat bits.length := by
  simp only [lengthPayload, unaryIteration, firstPayload_pack, secondPayload_pack,
    increment_iterate_encode, zero_add]

end AdditiveDichotomyRebuild.RationalToDyadic
