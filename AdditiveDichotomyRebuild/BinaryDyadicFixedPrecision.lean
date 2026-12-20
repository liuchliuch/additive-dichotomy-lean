import AdditiveDichotomyRebuild.BinaryDyadicFixedPrecisionIteration

/-! A varying common-precision scalar product, with actual finite-machine
iteration and an explicit accumulated rounding bound. The runtime theorem
holds on all raw input words; the contraction premise is used only for
the numerical error bound of the specified factor list. -/
namespace AdditiveDichotomyRebuild.BinaryDyadicFixedPrecision

open ComputationalBitModel BinaryIntegerArithmetic
open BinaryBlockDecoderMachine BinarySecondBlockDecoder
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)

noncomputable def exactProduct (precision : ℕ) : List ℤ → ℝ
  | [] => 1
  | a :: factors => fixedValue a precision * exactProduct precision factors

theorem exactProduct_eq_list_prod (precision : ℕ) (factors : List ℤ) :
    exactProduct precision factors = (factors.map (fun a => fixedValue a precision)).prod := by
  induction factors with
  | nil => rfl
  | cons a factors ih => simp only [exactProduct, List.map_cons, List.prod_cons, ih]

theorem exactProduct_abs_le_one (precision : ℕ) (factors : List ℤ)
    (h : ∀ a ∈ factors, |fixedValue a precision| ≤ 1) :
    |exactProduct precision factors| ≤ 1 := by
  induction factors with
  | nil => simp [exactProduct]
  | cons a factors ih =>
      have ha := h a (by simp)
      have hs := ih (fun b hb => h b (by simp only [List.mem_cons]; exact Or.inr hb))
      rw [exactProduct, abs_mul]
      calc
        |fixedValue a precision| * |exactProduct precision factors| ≤ 1 * 1 :=
          mul_le_mul ha hs (abs_nonneg _) (by norm_num)
        _ = 1 := by norm_num

/-- At most one dyadic unit is lost per real multiplication. Products of
the remaining contraction factors cannot amplify an earlier rounding error. -/
theorem roundList_error (precision : ℕ) (factors : List ℤ) (initial : ℤ)
    (h : ∀ a ∈ factors, |fixedValue a precision| ≤ 1) :
    |fixedValue (roundList precision factors initial) precision -
      exactProduct precision factors * fixedValue initial precision| ≤
      (factors.length : ℝ) * (1 / (2 : ℝ) ^ precision) := by
  induction factors generalizing initial with
  | nil => simp [roundList, exactProduct]
  | cons a factors ih =>
      have htail : ∀ b ∈ factors, |fixedValue b precision| ≤ 1 :=
        fun b hb => h b (by simp only [List.mem_cons]; exact Or.inr hb)
      have hacc := ih (multiplyValue a initial precision) htail
      have hround := (multiplyValue_error a initial precision).le
      have htailnorm := exactProduct_abs_le_one precision factors htail
      simp only [roundList, exactProduct, List.length_cons]
      calc
        |fixedValue (roundList precision factors (multiplyValue a initial precision)) precision -
            (fixedValue a precision * exactProduct precision factors) * fixedValue initial precision| =
          |(fixedValue (roundList precision factors (multiplyValue a initial precision)) precision -
              exactProduct precision factors * fixedValue (multiplyValue a initial precision) precision) +
            exactProduct precision factors *
              (fixedValue (multiplyValue a initial precision) precision -
                fixedValue a precision * fixedValue initial precision)| := by
          congr 1
          ring
        _ ≤ |fixedValue (roundList precision factors (multiplyValue a initial precision)) precision -
              exactProduct precision factors * fixedValue (multiplyValue a initial precision) precision| +
            |exactProduct precision factors| *
              |fixedValue (multiplyValue a initial precision) precision -
                fixedValue a precision * fixedValue initial precision| := by
          simpa only [abs_mul] using abs_add_le
            (fixedValue (roundList precision factors (multiplyValue a initial precision)) precision -
              exactProduct precision factors * fixedValue (multiplyValue a initial precision) precision)
            (exactProduct precision factors *
              (fixedValue (multiplyValue a initial precision) precision -
                fixedValue a precision * fixedValue initial precision))
        _ ≤ (factors.length : ℝ) * (1 / (2 : ℝ) ^ precision) + 1 * (1 / (2 : ℝ) ^ precision) :=
          add_le_add hacc (mul_le_mul htailnorm hround (abs_nonneg _) (by norm_num))
        _ = ((factors.length + 1 : ℕ) : ℝ) * (1 / (2 : ℝ) ^ precision) := by push_cast; ring

theorem roundList_magnitude (precision : ℕ) (factors : List ℤ) (initial : ℤ)
    (h : ∀ a ∈ factors, |fixedValue a precision| ≤ 1) :
    |fixedValue (roundList precision factors initial) precision| ≤ |fixedValue initial precision| := by
  induction factors generalizing initial with
  | nil => rfl
  | cons a factors ih =>
      have ha := h a (by simp)
      have hs := ih (multiplyValue a initial precision)
        (fun b hb => h b (by simp only [List.mem_cons]; exact Or.inr hb))
      exact hs.trans ((multiplyValue_magnitude a initial precision).trans
        (by simpa using mul_le_mul_of_nonneg_right ha (abs_nonneg (fixedValue initial precision))))

/-- Preserve the original shared precision in the existing dyadic output
codec. Precision is extracted from the input state and converted to binary
by the already proved physical unary-counter machine. -/
def streamDyadicOutput (bits : Binary) : Binary :=
  streamProductOutput bits ++ block (RationalToDyadic.lengthPayload (clockInput (firstPayload bits)))

theorem bitPolyTime_streamDyadicOutput : BitPolyTime streamDyadicOutput := by
  unfold streamDyadicOutput
  simpa only [Function.comp_def] using bitPolyTime_streamProductOutput.append
    (BinaryCodecMachine.bitPolyTime_block.comp (RationalToDyadic.bitPolyTime_lengthPayload.comp
      (bitPolyTime_clockInput.comp bitPolyTime_firstPayload)))

theorem streamDyadicOutput_encoded (factors precisionClock iterationClock : Binary) (initial : ℤ) :
    streamDyadicOutput (pack (frameState factors (integerCodec.put initial) precisionClock) iterationClock) =
      dyadicCodec.put (dyadicOfFixed
        (roundStream precisionClock.length iterationClock.length factors initial) precisionClock.length) := by
  rw [streamDyadicOutput, streamProductOutput_encoded, firstPayload_pack,
    clockInput_state, RationalToDyadic.lengthPayload_formula]
  simp only [dyadicCodec, dyadicOfFixed, integerCodec, Codec.pair, binaryCodec, natCodec, List.append_assoc]

theorem streamDyadicOutput_list (factors : List ℤ) (precisionClock : Binary) (initial : ℤ) :
    streamDyadicOutput (pack (frameState (encodeFactors factors) (integerCodec.put initial) precisionClock)
      (List.replicate factors.length true)) =
      dyadicCodec.put (dyadicOfFixed (roundList precisionClock.length factors initial) precisionClock.length) := by
  rw [streamDyadicOutput_encoded, List.length_replicate, roundStream_encoded]

/-- The actual varying-factor product machine returns a decoded dyadic
with at most `number of factors / 2^precision` total error. -/
theorem streamDyadicOutput_list_error (factors : List ℤ) (precisionClock : Binary) (initial : ℤ)
    (h : ∀ a ∈ factors, |fixedValue a precisionClock.length| ≤ 1) :
    ∃ dy : ComputationalBitModel.Dyadic,
      dyadicCodec.decode (streamDyadicOutput
        (pack (frameState (encodeFactors factors) (integerCodec.put initial) precisionClock)
          (List.replicate factors.length true))) = some dy ∧
      |dy.value - exactProduct precisionClock.length factors * fixedValue initial precisionClock.length| ≤
        (factors.length : ℝ) * (1 / (2 : ℝ) ^ precisionClock.length) := by
  refine ⟨dyadicOfFixed (roundList precisionClock.length factors initial) precisionClock.length, ?_, ?_⟩
  · rw [streamDyadicOutput_list]
    exact dyadicCodec.decode_put _
  · rw [dyadicOfFixed_value]
    exact roundList_error precisionClock.length factors initial h

end AdditiveDichotomyRebuild.BinaryDyadicFixedPrecision
