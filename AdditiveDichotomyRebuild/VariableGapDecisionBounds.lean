import AdditiveDichotomyRebuild.VariableGapInputBounds
import AdditiveDichotomyRebuild.BinaryGapThreshold

/-! Numerical bounds for the original variable-gap decision procedure.
The threshold separation is charged to the literal successful input, and
the actual integer cutoff compares the measured frequency to the midpoint. -/
namespace AdditiveDichotomyRebuild.VariableGapDecisionBounds

open GateSemantics ComputationalBitModel VariableGapSpecification
open BinaryGapThreshold Computability
open BinaryNaturalPower (pack)
noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem low_mem_unitInterval {S : Signature} (i : GapInstance S) :
    i.low ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨i.low_nonneg, i.low_lt_high.le.trans i.high_le_one⟩

theorem high_mem_unitInterval {S : Signature} (i : GapInstance S) :
    i.high ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨i.low_nonneg.trans i.low_lt_high.le, i.high_le_one⟩

theorem probabilityThreshold_mem_unitInterval (sq : Bool) (a : Threshold)
    (ha : a.value ∈ Set.Icc (0 : ℝ) 1) :
    probabilityThreshold sq a ∈ Set.Icc (0 : ℝ) 1 := by
  cases sq
  · exact ha
  · change a.value ^ 2 ∈ Set.Icc (0 : ℝ) 1
    exact ⟨sq_nonneg _, (pow_le_pow_left₀ ha.1 ha.2 2).trans_eq (one_pow 2)⟩

theorem thresholds_mem_unitInterval {S : Signature} (sq : Bool) (i : GapInstance S) :
    probabilityThreshold sq i.lowThreshold ∈ Set.Icc (0 : ℝ) 1 ∧
      probabilityThreshold sq i.highThreshold ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨probabilityThreshold_mem_unitInterval sq _ (low_mem_unitInterval i),
    probabilityThreshold_mem_unitInterval sq _ (high_mem_unitInterval i)⟩

theorem inverse_square_le_probability_gap {S : Signature} (sq : Bool)
    {bits : Binary} {i : GapInstance S} (h : decodeGapInstance S bits = some i) :
    1 / ((bits.length : ℝ) + 1)^2 ≤
      probabilityThreshold sq i.highThreshold - probabilityThreshold sq i.lowThreshold := by
  cases sq
  · change 1 / ((bits.length : ℝ) + 1)^2 ≤ i.high - i.low
    have hx : (1 : ℝ) ≤ (bits.length : ℝ) + 1 := by
      linarith [(Nat.cast_nonneg bits.length : (0 : ℝ) ≤ (bits.length : ℝ))]
    have hsq : (bits.length : ℝ) + 1 ≤ ((bits.length : ℝ) + 1)^2 :=
      le_self_pow₀ hx (by decide)
    exact (one_div_le_one_div_of_le (by positivity) hsq).trans
      (GapInstance.inverse_decoded_input_length_le_gap h)
  · change 1 / ((bits.length : ℝ) + 1)^2 ≤ i.high^2 - i.low^2
    simpa only [div_pow, one_pow] using
      GapInstance.squared_inverse_decoded_input_length_le_probability_gap h

theorem midpoint_margins_of_decoded {S : Signature} (sq : Bool)
    {bits : Binary} {i : GapInstance S} (h : decodeGapInstance S bits = some i) :
    probabilityThreshold sq i.lowThreshold + (1 / ((bits.length : ℝ) + 1)^2)/2 ≤
      midpoint sq i.lowThreshold i.highThreshold ∧
    midpoint sq i.lowThreshold i.highThreshold + (1 / ((bits.length : ℝ) + 1)^2)/2 ≤
      probabilityThreshold sq i.highThreshold := by
  have hm := inverse_square_le_probability_gap sq h
  unfold BinaryGapThreshold.midpoint
  constructor <;> linarith

theorem cutoff_eq_ceil (sq : Bool) (M : ℕ) (a b : Threshold) :
    cutoff sq M a b = Nat.ceil ((M:ℝ)*midpoint sq a b) := by
  apply le_antisymm
  · exact (cutoff_le_iff_real sq M _ a b).2 (Nat.le_ceil _)
  · exact Nat.ceil_le.2 ((cutoff_le_iff_real sq M _ a b).1 le_rfl)

theorem cutoff_le_trial_count {S : Signature} (sq : Bool) (M : ℕ) (i : GapInstance S) :
    cutoff sq M i.lowThreshold i.highThreshold ≤ M := by
  have ha := (thresholds_mem_unitInterval sq i).1.2
  have hb := (thresholds_mem_unitInterval sq i).2.2
  have hm : BinaryGapThreshold.midpoint sq i.lowThreshold i.highThreshold ≤ 1 := by
    unfold BinaryGapThreshold.midpoint
    linarith
  apply (cutoff_le_iff_real _ _ _ _ _).2
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg M : (0:ℝ) ≤ M)

/-- The cutoff is the first integer sample count whose empirical frequency
reaches the exact real midpoint. The sample clock must be nonempty. -/
theorem cutoff_le_iff_relative_frequency (sq : Bool) (M count : ℕ) (a b : Threshold)
    (hM : 0 < M) :
    cutoff sq M a b ≤ count ↔ midpoint sq a b ≤ (count:ℝ)/(M:ℝ) := by
  rw [cutoff_le_iff_real, le_div_iff₀ (show (0:ℝ) < M by exact_mod_cast hM),mul_comm]

theorem cutoff_output_decoded {S : Signature} (sq : Bool) (clock : Binary)
    {bits : Binary} {i : GapInstance S} (h : decodeGapInstance S bits = some i) :
    BinaryGapThreshold.output sq (pack clock (BinaryGapInput.inputSuffix bits)) =
      encodeNat (Nat.ceil ((clock.length : ℝ)*midpoint sq i.lowThreshold i.highThreshold)) := by
  have hs : BinaryGapInput.suffixCodec.decode (BinaryGapInput.inputSuffix bits) =
      some (i.lowThreshold,i.highThreshold,i.val.2.2.2) :=
    (BinaryGapInput.inputFields_decoded h).2.1
  rw [BinaryGapThreshold.output_decoded sq clock _ hs, cutoff_eq_ceil]

/-- Translate the promise of the original modulus or probability instance
into one common probability inequality for the acceptance trial. -/
theorem probability_high_le {G : GateLibrary} (sq : Bool) (i : GapInstance (nativeSignature G))
    (h : if sq then i.high ≤ i.native.modulus else i.high ≤ i.native.probability) :
    probabilityThreshold sq i.highThreshold ≤ i.native.probability := by
  cases sq
  · exact h
  · change i.high ^ 2 ≤ i.native.probability
    rw [Instance.probability_eq_modulus_sq]
    exact pow_le_pow_left₀ (high_mem_unitInterval i).1 h 2

theorem probability_le_low {G : GateLibrary} (sq : Bool) (i : GapInstance (nativeSignature G))
    (h : if sq then i.native.modulus ≤ i.low else i.native.probability ≤ i.low) :
    i.native.probability ≤ probabilityThreshold sq i.lowThreshold := by
  cases sq
  · exact h
  · change i.native.probability ≤ i.low ^ 2
    rw [Instance.probability_eq_modulus_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) h 2

end
end AdditiveDichotomyRebuild.VariableGapDecisionBounds
