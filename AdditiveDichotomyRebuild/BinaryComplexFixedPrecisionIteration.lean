import AdditiveDichotomyRebuild.BinaryComplexFixedPrecisionIterationMachine

/-! Quantitative correctness of the actual varying complex-factor product
machine. Coordinatewise rounding loses less than two dyadic units per
factor, and contraction factors cannot amplify previous rounding errors. -/
namespace AdditiveDichotomyRebuild.BinaryComplexFixedPrecisionIteration

open ComputationalBitModel
open BinaryComplexFixedPrecision (Numerator pairCodec value multiply)
open BinaryDyadicFixedPrecision (frameState)
open BinaryNaturalPower (pack)
noncomputable section

def exactProduct (precision : ℕ) : List Numerator → ℂ
  | [] => 1
  | a :: factors => value a precision * exactProduct precision factors

theorem exactProduct_eq_list_prod (precision : ℕ) (factors : List Numerator) :
    exactProduct precision factors = (factors.map (fun a => value a precision)).prod := by
  induction factors with
  | nil => rfl
  | cons a factors ih => simp only [exactProduct, List.map_cons, List.prod_cons, ih]

theorem exactProduct_norm_le_one (precision : ℕ) (factors : List Numerator)
    (h : ∀ a ∈ factors, ‖value a precision‖ ≤ 1) : ‖exactProduct precision factors‖ ≤ 1 := by
  induction factors with
  | nil => simp [exactProduct]
  | cons a factors ih =>
      have ha := h a (by simp)
      have hs := ih (fun b hb => h b (by simp only [List.mem_cons]; exact Or.inr hb))
      rw [exactProduct, norm_mul]
      calc
        ‖value a precision‖ * ‖exactProduct precision factors‖ ≤ 1 * 1 :=
          mul_le_mul ha hs (norm_nonneg _) (by norm_num)
        _ = 1 := by norm_num

theorem roundList_error (precision : ℕ) (factors : List Numerator) (initial : Numerator)
    (h : ∀ a ∈ factors, ‖value a precision‖ ≤ 1) :
    ‖value (roundList precision factors initial) precision -
      exactProduct precision factors * value initial precision‖ ≤
      (factors.length : ℝ) * (2 / (2 : ℝ) ^ precision) := by
  induction factors generalizing initial with
  | nil => simp [roundList, exactProduct]
  | cons a factors ih =>
      have htail : ∀ b ∈ factors, ‖value b precision‖ ≤ 1 :=
        fun b hb => h b (by simp only [List.mem_cons]; exact Or.inr hb)
      have hacc := ih (multiply a initial precision) htail
      have hround := (BinaryComplexFixedPrecision.multiply_error a initial precision).le
      have htailnorm := exactProduct_norm_le_one precision factors htail
      simp only [roundList, exactProduct, List.length_cons]
      calc
        ‖value (roundList precision factors (multiply a initial precision)) precision -
            (value a precision * exactProduct precision factors) * value initial precision‖ =
          ‖(value (roundList precision factors (multiply a initial precision)) precision -
              exactProduct precision factors * value (multiply a initial precision) precision) +
            exactProduct precision factors *
              (value (multiply a initial precision) precision - value a precision * value initial precision)‖ := by
          congr 1
          ring
        _ ≤ ‖value (roundList precision factors (multiply a initial precision)) precision -
              exactProduct precision factors * value (multiply a initial precision) precision‖ +
            ‖exactProduct precision factors‖ *
              ‖value (multiply a initial precision) precision - value a precision * value initial precision‖ := by
          simpa only [norm_mul] using norm_add_le
            (value (roundList precision factors (multiply a initial precision)) precision -
              exactProduct precision factors * value (multiply a initial precision) precision)
            (exactProduct precision factors *
              (value (multiply a initial precision) precision - value a precision * value initial precision))
        _ ≤ (factors.length : ℝ) * (2 / (2 : ℝ) ^ precision) + 1 * (2 / (2 : ℝ) ^ precision) :=
          add_le_add hacc (mul_le_mul htailnorm hround (norm_nonneg _) (by norm_num))
        _ = ((factors.length + 1 : ℕ) : ℝ) * (2 / (2 : ℝ) ^ precision) := by push_cast; ring

theorem roundList_norm_le (precision : ℕ) (factors : List Numerator) (initial : Numerator)
    (h : ∀ a ∈ factors, ‖value a precision‖ ≤ 1) :
    ‖value (roundList precision factors initial) precision‖ ≤ ‖value initial precision‖ := by
  induction factors generalizing initial with
  | nil => rfl
  | cons a factors ih =>
      have ha := h a (by simp)
      have hs := ih (multiply a initial precision)
        (fun b hb => h b (by simp only [List.mem_cons]; exact Or.inr hb))
      exact hs.trans ((BinaryComplexFixedPrecision.multiply_norm_le a initial precision).trans
        (by simpa using mul_le_mul_of_nonneg_right ha (norm_nonneg (value initial precision))))

/-- The final actual-machine output is canonical and decodes to the
specified rounded product. Runtime requires no contraction assumption. -/
theorem streamProductOutput_list_correct (factors : List Numerator) (precisionClock : Binary) (initial : Numerator)
    (h : ∀ a ∈ factors, ‖value a precisionClock.length‖ ≤ 1) :
    ∃ out : Numerator,
      pairCodec.decode (streamProductOutput
        (pack (frameState (encodeFactors factors) (pairCodec.put initial) precisionClock)
          (List.replicate factors.length true))) = some out ∧
      ‖value out precisionClock.length -
        exactProduct precisionClock.length factors * value initial precisionClock.length‖ ≤
        (factors.length : ℝ) * (2 / (2 : ℝ) ^ precisionClock.length) ∧
      ‖value out precisionClock.length‖ ≤ ‖value initial precisionClock.length‖ := by
  refine ⟨roundList precisionClock.length factors initial, ?_,
    roundList_error precisionClock.length factors initial h, roundList_norm_le precisionClock.length factors initial h⟩
  rw [streamProductOutput_list]
  exact pairCodec.decode_put _

end
end AdditiveDichotomyRebuild.BinaryComplexFixedPrecisionIteration
