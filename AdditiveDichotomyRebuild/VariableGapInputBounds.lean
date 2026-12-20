import AdditiveDichotomyRebuild.CodecSizeBounds
import AdditiveDichotomyRebuild.VariableGapSpecification

/-!
# Actual input bounds for inverse-polynomial gap instances

The promise admits arbitrary successful binary encodings. These theorems
charge the unary accuracy request and full native endpoints to those actual
bits; they do not silently replace the input by its canonical serialization.
-/
namespace AdditiveDichotomyRebuild.VariableGapSpecification

open ComputationalBitModel

def RawGapInstance.bitCost (r : RawGapInstance) : ℕ :=
  r.1.bitCost + 5 + 2 * r.2.2.2.length

theorem thresholdCodec_consumes : thresholdCodec.Consumes (fun _ => 2) := by
  exact natCodec_consumes.pair natCodec_consumes

theorem gapCodec_consumes : gapCodec.Consumes RawGapInstance.bitCost := by
  have hc := rawCodec_consumes.pair
    (thresholdCodec_consumes.pair (thresholdCodec_consumes.pair binaryCodec_consumes))
  intro bits r rest h
  have hb := hc bits r rest h
  convert hb using 1
  dsimp [RawGapInstance.bitCost]
  omega

theorem decodeGapInstance_get_eq {S : Signature} {bits : Binary} {i : GapInstance S}
    (h : decodeGapInstance S bits = some i) : gapCodec.get bits = some (i.val, []) := by
  cases hd : gapCodec.decode bits with
  | none => simp [decodeGapInstance, hd] at h
  | some r =>
      by_cases hr : r.Valid S
      · have hi : (⟨r, hr⟩ : GapInstance S) = i := by
          simpa [decodeGapInstance, hd, hr] using h
        have he : r = i.val := congrArg Subtype.val hi
        exact gapCodec.get_eq_of_decode_eq (he ▸ hd)
      · simp [decodeGapInstance, hd, hr] at h

theorem decoded_gapInstance_bitCost {S : Signature} {bits : Binary} {i : GapInstance S}
    (h : decodeGapInstance S bits = some i) : i.val.bitCost ≤ bits.length := by
  simpa using gapCodec_consumes bits i.val [] (decodeGapInstance_get_eq h)

namespace GapInstance

theorem budget_le_decoded_input_length {S : Signature} {bits : Binary} {i : GapInstance S}
    (h : decodeGapInstance S bits = some i) : i.budget ≤ bits.length := by
  have hb := decoded_gapInstance_bitCost h
  simp only [RawGapInstance.bitCost] at hb
  change i.val.2.2.2.length ≤ bits.length
  omega

theorem width_le_decoded_input_length {S : Signature} {bits : Binary} {i : GapInstance S}
    (h : decodeGapInstance S bits = some i) : i.native.width ≤ bits.length := by
  have hb := decoded_gapInstance_bitCost h
  have hx := i.property.1.1
  simp only [RawGapInstance.bitCost, RawInstance.bitCost] at hb
  change i.val.1.1 ≤ bits.length
  omega

theorem gate_count_le_decoded_input_length {S : Signature} {bits : Binary}
    {i : GapInstance S} (h : decodeGapInstance S bits = some i) :
    i.native.val.2.2.2.length ≤ bits.length := by
  have hb := decoded_gapInstance_bitCost h
  have hg := length_le_sum_application_cost i.val.1.2.2.2
  simp only [RawGapInstance.bitCost, RawInstance.bitCost] at hb
  change i.val.1.2.2.2.length ≤ bits.length
  omega

/-- Inverse-polynomial gap in the length of every accepted description. -/
theorem inverse_decoded_input_length_le_gap {S : Signature} {bits : Binary}
    {i : GapInstance S} (h : decodeGapInstance S bits = some i) :
    1 / ((bits.length : ℝ) + 1) ≤ i.high - i.low := by
  have hb : (i.budget : ℝ) + 1 ≤ (bits.length : ℝ) + 1 := by
    exact_mod_cast Nat.add_le_add_right (budget_le_decoded_input_length h) 1
  exact (one_div_le_one_div_of_le (by positivity) hb).trans i.inverse_budget_le_gap

theorem squared_inverse_decoded_input_length_le_probability_gap
    {S : Signature} {bits : Binary} {i : GapInstance S}
    (h : decodeGapInstance S bits = some i) :
    (1 / ((bits.length : ℝ) + 1)) ^ 2 ≤ i.high ^ 2 - i.low ^ 2 := by
  have hg := inverse_decoded_input_length_le_gap h
  have h0 : (0 : ℝ) ≤ 1 / ((bits.length : ℝ) + 1) := by positivity
  have hs := mul_self_le_mul_self h0 hg
  nlinarith [i.squared_gap_lower_bound]

end GapInstance
end AdditiveDichotomyRebuild.VariableGapSpecification
