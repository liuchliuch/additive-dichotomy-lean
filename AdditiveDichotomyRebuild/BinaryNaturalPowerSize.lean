import AdditiveDichotomyRebuild.BinaryNaturalMultiplication
import AdditiveDichotomyRebuild.BitMachineIteration
import AdditiveDichotomyRebuild.CodecSizeBounds

/-! Size proofs for repeated actual binary multiplication. Canonical output
length is derived from positional value bounds; noncanonical natural payloads
are normalized with their actual implicit-high-bit decoder convention. -/
namespace AdditiveDichotomyRebuild.BinaryNaturalPower

open ComputationalBitModel Computability BinaryAdditionMachine BinaryPairPreparation
open BinaryNaturalMultiplication BinaryBlockDecoderMachine BinarySecondBlockDecoder

/-- Ordinary positional values are strictly below the power specified by
word length, including noncanonical positional words. -/
theorem valueBits_lt_two_pow_length (bits : Binary) : valueBits bits < 2 ^ bits.length := by
  induction bits with
  | nil => simp [valueBits]
  | cons b bits ih =>
      cases b <;> simp [valueBits, bitValue, List.length_cons, pow_succ] <;> omega

/-- Canonicality excludes leading zero padding and therefore turns a
numeric value bound into the required output-bit-length bound. -/
theorem canonical_length_le (bits : Binary) (hcanon : Canonical bits) {length : ℕ}
    (hval : valueBits bits < 2 ^ length) : bits.length ≤ length := by
  induction bits generalizing length with
  | nil => simp
  | cons b bits ih =>
      cases length with
      | zero =>
          have hp := BinaryNaturalAddition.canonical_value_positive (b :: bits)
            hcanon (List.cons_ne_nil _ _)
          norm_num at hval
          omega
      | succ length =>
          have ht : valueBits bits < 2 ^ length := by
            simp only [valueBits, pow_succ] at hval
            omega
          have hi := ih (canonical_tail hcanon) ht
          simpa using Nat.succ_le_succ hi

theorem encodeNat_mul_length (a b : ℕ) :
    (encodeNat (a * b)).length ≤ (encodeNat a).length + (encodeNat b).length := by
  apply canonical_length_le _ (canonical_encodeNat _)
  rw [valueBits_encodeNat, pow_add]
  have ha : a < 2 ^ (encodeNat a).length := by
    simpa only [valueBits_encodeNat] using valueBits_lt_two_pow_length (encodeNat a)
  have hb : b < 2 ^ (encodeNat b).length := by
    simpa only [valueBits_encodeNat] using valueBits_lt_two_pow_length (encodeNat b)
  exact Nat.mul_lt_mul_of_lt_of_lt ha hb

theorem encode_decode_length (bits : Binary) :
    (encodeNat (decodeNat bits)).length ≤ bits.length + 1 := by
  have he : encodeNat (decodeNat bits) = normalizePayload bits := by
    rw [← normalizePayload_decodeNat bits]
    exact BinaryNaturalAddition.canonical_encode_decode _ (normalizePayload_canonical bits)
  rw [he]
  have h := normalizeReverse_length bits.reverse
  rw [normalize_reverse] at h
  simpa only [List.length_reverse] using h

def pack (a b : Binary) : Binary := block a ++ block b

@[simp] theorem firstPayload_pack (a b : Binary) : firstPayload (pack a b) = a := by
  simp [pack]

@[simp] theorem secondPayload_pack (a b : Binary) : secondPayload (pack a b) = b := by
  simpa [pack] using secondPayload_blocks a b []

theorem productPayload_pack (a b : Binary) :
    productPayload (pack a b) = encodeNat (decodeNat a * decodeNat b) := by
  have hc : Canonical (productPayload (pack a b)) := rawMultiply_canonical _
  have he := BinaryNaturalAddition.canonical_encode_decode _ hc
  have hv := productPayload_accepted (pack a b) a (block b) b []
    (readBlock_block_append a (block b)) (by simpa using readBlock_block_append b [])
  rw [hv] at he
  exact he.symm

/-- One multiplication step retains the actual base payload and replaces
the accumulator by the canonical product. Both input blocks are first
normalized by the actual total decoders. -/
def step (bits : Binary) : Binary :=
  pack (firstPayload bits) (productPayload (pack (firstPayload bits) (secondPayload bits)))

theorem bitPolyTime_step : BitPolyTime step := by
  have hnormalize := bitPolyTime_firstPayload.pair bitPolyTime_secondPayload
  have hproduct := bitPolyTime_productPayload.comp hnormalize
  exact bitPolyTime_firstPayload.pair hproduct

@[simp] theorem step_pack (a b : Binary) :
    step (pack a b) = pack a (encodeNat (decodeNat a * decodeNat b)) := by
  simp [step, productPayload_pack]

@[simp] theorem firstPayload_step (bits : Binary) :
    firstPayload (step bits) = firstPayload bits := by simp [step]

theorem firstPayload_iterate (bits : Binary) (j : ℕ) :
    firstPayload (step^[j] bits) = firstPayload bits := by
  induction j with
  | zero => rfl
  | succ j ih => simp [Function.iterate_succ_apply', ih]

theorem secondPayload_step_length (bits : Binary) :
    (secondPayload (step bits)).length ≤
      (firstPayload bits).length + (secondPayload bits).length + 2 := by
  simp only [step, secondPayload_pack, productPayload_pack]
  have h := encodeNat_mul_length (decodeNat (firstPayload bits)) (decodeNat (secondPayload bits))
  have ha := encode_decode_length (firstPayload bits)
  have hb := encode_decode_length (secondPayload bits)
  omega

theorem secondPayload_iterate_length (bits : Binary) (j : ℕ) :
    (secondPayload (step^[j] bits)).length ≤ (secondPayload bits).length +
      j * ((firstPayload bits).length + 2) := by
  induction j with
  | zero => simp
  | succ j ih =>
      rw [Function.iterate_succ_apply']
      have h := secondPayload_step_length (step^[j] bits)
      rw [firstPayload_iterate] at h
      nlinarith

theorem firstPayload_length_le (bits : Binary) : (firstPayload bits).length ≤ bits.length := by
  cases h : readBlock bits with
  | none => simp [firstPayload, h]
  | some pair =>
      obtain ⟨a, tail⟩ := pair
      have he := readBlock_eq_some_input bits a tail h
      simp only [firstPayload, h, Option.map_some, Option.getD_some]
      simp [he]
      omega

theorem afterFirstBlock_length_le (bits : Binary) : (afterFirstBlock bits).length ≤ bits.length := by
  cases h : readBlock bits with
  | none => simp [afterFirstBlock, h]
  | some pair =>
      obtain ⟨a, tail⟩ := pair
      have he := readBlock_eq_some_input bits a tail h
      simp [afterFirstBlock, he]

theorem secondPayload_length_le (bits : Binary) : (secondPayload bits).length ≤ bits.length :=
  (firstPayload_length_le _).trans (afterFirstBlock_length_le bits)

/-- This explicit quadratic uniformly bounds every intermediate state on
all starting bitstrings, not just states supplied by the power initializer. -/
noncomputable def stateSize : Polynomial ℕ := 2 * Polynomial.X ^ 2 + 8 * Polynomial.X + 2

theorem step_polynomialIntermediateSize : PolynomialIntermediateSize step stateSize := by
  intro bits count stage hs
  have ha := firstPayload_length_le bits
  have hb := secondPayload_length_le bits
  simp only [stateSize, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_ofNat]
  cases stage with
  | zero => simp only [Function.iterate_zero, id_eq]; nlinarith
  | succ j =>
      have hr := secondPayload_iterate_length bits (j + 1)
      have he : (step^[j + 1] bits).length =
          2 * (firstPayload bits).length + 2 * (secondPayload (step^[j + 1] bits)).length + 2 := by
        rw [Function.iterate_succ_apply']
        simp only [step, secondPayload_pack]
        simp only [pack, List.length_append, length_block, firstPayload_iterate]
        omega
      rw [he]
      have hm := Nat.mul_le_mul hs (Nat.add_le_add_right ha 2)
      have hcross : count * bits.length ≤ (bits.length + count) ^ 2 := by nlinarith
      nlinarith

end AdditiveDichotomyRebuild.BinaryNaturalPower
