import AdditiveDichotomyRebuild.BinaryNaturalDivisionStep

/-! Uniform bounds on every intermediate long-division state, including
arbitrary malformed starting words. These numeric length bounds instantiate
the actual unary-clock finite iteration machine. -/
namespace AdditiveDichotomyRebuild.BinaryNaturalDivision

open ComputationalBitModel Computability BinaryAdditionMachine
open BinaryNaturalPower (canonical_length_le valueBits_lt_two_pow_length encode_decode_length
  firstPayload_length_le secondPayload_length_le)
open BinaryBlockDecoderMachine BinarySecondBlockDecoder

theorem encodeNat_length_mono {a b : ℕ} (h : a ≤ b) :
    (encodeNat a).length ≤ (encodeNat b).length := by
  apply canonical_length_le _ (canonical_encodeNat _)
  rw [valueBits_encodeNat]
  have hb := valueBits_lt_two_pow_length (encodeNat b)
  rw [valueBits_encodeNat] at hb
  exact h.trans_lt hb

theorem encodeNat_double_add_length (a b : ℕ) (hb : b ≤ 1) :
    (encodeNat (2 * a + b)).length ≤ (encodeNat a).length + 1 := by
  apply canonical_length_le _ (canonical_encodeNat _)
  rw [valueBits_encodeNat, pow_succ]
  have ha := valueBits_lt_two_pow_length (encodeNat a)
  rw [valueBits_encodeNat] at ha
  omega

theorem nextRemainder_length (bits : Binary) :
    (nextRemainder bits).length ≤ (remainderPayload bits).length + 1 := by
  rw [nextRemainder_formula]
  exact (encodeNat_length_mono (Nat.sub_le _ _)).trans
    (encode_decode_length (remainderPayload bits))

theorem nextQuotient_length (bits : Binary) :
    (nextQuotient bits).length ≤ (quotientPayload bits).length + 2 := by
  rw [nextQuotient_formula]
  have h := encodeNat_double_add_length (decodeNat (quotientPayload bits))
    (flag (decodeNat (divisorPayload bits)) (decodeNat (remainderPayload bits))) (flag_le_one _ _)
  have hq := encode_decode_length (quotientPayload bits)
  omega

theorem divisorPayload_roundStep_length (bits : Binary) :
    (divisorPayload (roundStep bits)).length ≤ (divisorPayload bits).length := by
  simp only [roundStep, divisorPayload_state, List.length_tail]
  omega

theorem remainderPayload_roundStep_length (bits : Binary) :
    (remainderPayload (roundStep bits)).length ≤ (remainderPayload bits).length + 1 := by
  simpa only [roundStep, remainderPayload_state] using nextRemainder_length bits

theorem quotientPayload_roundStep_length (bits : Binary) :
    (quotientPayload (roundStep bits)).length ≤ (quotientPayload bits).length + 2 := by
  simpa only [roundStep, quotientPayload_state] using nextQuotient_length bits

theorem divisorPayload_iterate_length (bits : Binary) (count : ℕ) :
    (divisorPayload (roundStep^[count] bits)).length ≤ (divisorPayload bits).length := by
  induction count with
  | zero => rfl
  | succ count ih =>
      rw [Function.iterate_succ_apply']
      exact (divisorPayload_roundStep_length _).trans ih

theorem remainderPayload_iterate_length (bits : Binary) (count : ℕ) :
    (remainderPayload (roundStep^[count] bits)).length ≤ (remainderPayload bits).length + count := by
  induction count with
  | zero => simp
  | succ count ih =>
      rw [Function.iterate_succ_apply']
      have h := remainderPayload_roundStep_length (roundStep^[count] bits)
      omega

theorem quotientPayload_iterate_length (bits : Binary) (count : ℕ) :
    (quotientPayload (roundStep^[count] bits)).length ≤ (quotientPayload bits).length + 2 * count := by
  induction count with
  | zero => simp
  | succ count ih =>
      rw [Function.iterate_succ_apply']
      have h := quotientPayload_roundStep_length (roundStep^[count] bits)
      omega

theorem divisorPayload_length_le (bits : Binary) : (divisorPayload bits).length ≤ bits.length :=
  firstPayload_length_le bits

theorem remainderPayload_length_le (bits : Binary) : (remainderPayload bits).length ≤ bits.length :=
  (firstPayload_length_le _).trans (secondPayload_length_le bits)

theorem quotientPayload_length_le (bits : Binary) : (quotientPayload bits).length ≤ bits.length :=
  (secondPayload_length_le _).trans (secondPayload_length_le bits)

theorem roundStep_state_length (bits : Binary) :
    (roundStep bits).length = 2 * (divisorPayload (roundStep bits)).length +
      4 * (remainderPayload (roundStep bits)).length +
      4 * (quotientPayload (roundStep bits)).length + 6 := by
  simp only [roundStep, state_length, divisorPayload_state, remainderPayload_state, quotientPayload_state]

/-- The data grow by at most twelve encoded symbols per round, in addition
to a fixed linear bound in the original arbitrary input word. -/
noncomputable def divisionStateSize : Polynomial ℕ := 12 * Polynomial.X + 6

theorem roundStep_polynomialIntermediateSize :
    PolynomialIntermediateSize roundStep divisionStateSize := by
  intro bits count stage hs
  simp only [divisionStateSize, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_X, Polynomial.eval_ofNat]
  cases stage with
  | zero => simp only [Function.iterate_zero, id_eq]; omega
  | succ j =>
      have hd := (divisorPayload_iterate_length bits j.succ).trans (divisorPayload_length_le bits)
      have hr := remainderPayload_iterate_length bits j.succ
      have hq := quotientPayload_iterate_length bits j.succ
      have hr0 := remainderPayload_length_le bits
      have hq0 := quotientPayload_length_le bits
      have he := roundStep_state_length (roundStep^[j] bits)
      rw [← Function.iterate_succ_apply' roundStep] at he
      rw [he]
      omega

theorem bitPolyTime_iterateRound : BitPolyTime (unaryIteration roundStep) :=
  bitPolyTime_roundStep.unaryIteration divisionStateSize roundStep_polynomialIntermediateSize

end AdditiveDichotomyRebuild.BinaryNaturalDivision
