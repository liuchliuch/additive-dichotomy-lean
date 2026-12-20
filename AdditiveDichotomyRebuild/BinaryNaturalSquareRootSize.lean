import AdditiveDichotomyRebuild.BinaryNaturalSquareRootStep

/-! Uniform intermediate-word bounds for the actual square-root loop,
including malformed and noncanonical starting words. -/
namespace AdditiveDichotomyRebuild.BinaryNaturalSquareRoot

open ComputationalBitModel Computability BinaryAdditionMachine
open BinaryNaturalPower (canonical_length_le valueBits_lt_two_pow_length encode_decode_length)
open BinaryNaturalDivision (divisorPayload remainderPayload quotientPayload encodeNat_length_mono
  divisorPayload_length_le remainderPayload_length_le quotientPayload_length_le state_length)

theorem encodeNat_add_length (a b : ℕ) :
    (encodeNat (a + b)).length ≤ (encodeNat a).length + (encodeNat b).length + 1 := by
  apply canonical_length_le _ (canonical_encodeNat _)
  rw [valueBits_encodeNat, pow_succ]
  have ha := valueBits_lt_two_pow_length (encodeNat a)
  have hb := valueBits_lt_two_pow_length (encodeNat b)
  rw [valueBits_encodeNat] at ha hb
  have hpa := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
    (Nat.le_add_right (encodeNat a).length (encodeNat b).length)
  have hpb := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
    (Nat.le_add_left (encodeNat b).length (encodeNat a).length)
  omega

theorem nextRootPayload_length (bits : Binary) :
    (nextRootPayload bits).length ≤
      (quotientPayload bits).length + (remainderPayload bits).length + 3 := by
  rw [nextRootPayload_formula]
  have hn := encodeNat_length_mono (nextRoot_le_add (Computability.decodeNat (divisorPayload bits))
    (Computability.decodeNat (remainderPayload bits)) (Computability.decodeNat (quotientPayload bits)))
  have ha := encodeNat_add_length (decodeNat (quotientPayload bits)) (decodeNat (remainderPayload bits))
  have hq := encode_decode_length (quotientPayload bits)
  have hw := encode_decode_length (remainderPayload bits)
  omega

@[simp] theorem divisorPayload_roundStep (bits : Binary) :
    divisorPayload (roundStep bits) = divisorPayload bits := by simp [roundStep]

theorem remainderPayload_roundStep_length (bits : Binary) :
    (remainderPayload (roundStep bits)).length ≤ (remainderPayload bits).length := by
  simp only [roundStep, BinaryNaturalDivision.remainderPayload_state, List.length_tail]
  omega

theorem quotientPayload_roundStep_length (bits : Binary) :
    (quotientPayload (roundStep bits)).length ≤
      (quotientPayload bits).length + (remainderPayload bits).length + 3 := by
  simpa only [roundStep, BinaryNaturalDivision.quotientPayload_state] using nextRootPayload_length bits

theorem divisorPayload_iterate (bits : Binary) (count : ℕ) :
    divisorPayload (roundStep^[count] bits) = divisorPayload bits := by
  induction count with
  | zero => rfl
  | succ count ih => simp [Function.iterate_succ_apply', ih]

theorem remainderPayload_iterate_length (bits : Binary) (count : ℕ) :
    (remainderPayload (roundStep^[count] bits)).length ≤ (remainderPayload bits).length := by
  induction count with
  | zero => rfl
  | succ count ih =>
      rw [Function.iterate_succ_apply']
      exact (remainderPayload_roundStep_length _).trans ih

theorem quotientPayload_iterate_length (bits : Binary) (count : ℕ) :
    (quotientPayload (roundStep^[count] bits)).length ≤
      (quotientPayload bits).length + count * ((remainderPayload bits).length + 3) := by
  induction count with
  | zero => simp
  | succ count ih =>
      rw [Function.iterate_succ_apply']
      have hq := quotientPayload_roundStep_length (roundStep^[count] bits)
      have hw := remainderPayload_iterate_length bits count
      nlinarith

noncomputable def stateSize : Polynomial ℕ := 20 * (Polynomial.X + 1) ^ 2

theorem roundStep_polynomialIntermediateSize : PolynomialIntermediateSize roundStep stateSize := by
  intro bits count stage hs
  simp only [stateSize, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_one]
  cases stage with
  | zero => simp only [Function.iterate_zero, id_eq]; nlinarith
  | succ j =>
      have hd := divisorPayload_length_le bits
      have hw := remainderPayload_iterate_length bits (j + 1)
      have hq := quotientPayload_iterate_length bits (j + 1)
      have hw0 := remainderPayload_length_le bits
      have hq0 := quotientPayload_length_le bits
      have he : (roundStep^[j+1] bits).length =
          2 * (divisorPayload bits).length +
          4 * (remainderPayload (roundStep^[j+1] bits)).length +
          4 * (quotientPayload (roundStep^[j+1] bits)).length + 6 := by
        rw [Function.iterate_succ_apply']
        simp only [roundStep, state_length, BinaryNaturalDivision.remainderPayload_state,
          BinaryNaturalDivision.quotientPayload_state, divisorPayload_iterate]
      rw [he]
      have hmul := Nat.mul_le_mul hs (show (remainderPayload bits).length + 3 ≤ bits.length + 3 by omega)
      nlinarith

theorem bitPolyTime_iterateRound : BitPolyTime (unaryIteration roundStep) :=
  bitPolyTime_roundStep.unaryIteration stateSize roundStep_polynomialIntermediateSize

end AdditiveDichotomyRebuild.BinaryNaturalSquareRoot
