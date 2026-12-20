import AdditiveDichotomyRebuild.ProductSimulationErrorRounding
import AdditiveDichotomyRebuild.BinaryComplexFixedPrecisionIteration
import AdditiveDichotomyRebuild.BinaryFixedPrecisionModulus
import AdditiveDichotomyRebuild.FiniteProductPrecision

/-! Endpoint budgets for the actual rounded complex product and actual
modulus postprocessor. Disk contraction prevents amplification of earlier
rounding errors, including the empty product. -/
namespace AdditiveDichotomyRebuild.ProductSimulationError

open ComputationalBitModel BinaryComplexFixedPrecision BinaryComplexFixedPrecisionIteration
open BinaryIntegerArithmetic
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1000000

def oneNumerator (M : ℕ) : Numerator := ((2 ^ M : ℕ), 0)

@[simp] theorem oneNumerator_value (M : ℕ) : value (oneNumerator M) M = 1 := by
  simp [oneNumerator, value, BinaryDyadicFixedPrecision.fixedValue]

def roundedProduct {n : ℕ} (factors : Fin n → Numerator) (M : ℕ) : Numerator :=
  roundList M (List.ofFn factors) (oneNumerator M)

theorem exactProduct_ofFn {n : ℕ} (factors : Fin n → Numerator) (M : ℕ) :
    exactProduct M (List.ofFn factors) = ∏ i : Fin n, value (factors i) M := by
  rw [exactProduct_eq_list_prod, List.map_ofFn, List.prod_ofFn]
  rfl

theorem roundedProduct_error {n : ℕ} (factors : Fin n → Numerator) (z : Fin n → ℂ)
    (M : ℕ) (η : ℝ) (hf : ∀ i, ‖value (factors i) M‖ ≤ 1)
    (hz : ∀ i, ‖z i‖ ≤ 1) (he : ∀ i, ‖value (factors i) M - z i‖ ≤ η) :
    ‖value (roundedProduct factors M) M‖ ≤ 1 ∧
      ‖value (roundedProduct factors M) M - ∏ i : Fin n, z i‖ ≤
        (n : ℝ) * (η + 2 / (2 : ℝ) ^ M) := by
  have hlist : ∀ a ∈ List.ofFn factors, ‖value a M‖ ≤ 1 := by
    intro a ha
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    exact hf i
  have hr := roundList_error M (List.ofFn factors) (oneNumerator M) hlist
  simp only [oneNumerator_value, mul_one, List.length_ofFn, exactProduct_ofFn] at hr
  have hp := FiniteProductPrecision.bounded_product_error Finset.univ
    (fun i => value (factors i) M) z (fun i _ => hf i) (fun i _ => hz i)
  have hsum : (∑ i : Fin n, ‖value (factors i) M - z i‖) ≤ (n : ℝ) * η := by
    simpa using Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) => he i)
  have ht := BinaryAlgebraicComplexFixedPrecision.norm_sub_triangle
    (value (roundedProduct factors M) M) (∏ i : Fin n, value (factors i) M) (∏ i : Fin n, z i)
  refine ⟨?_, ht.trans ?_⟩
  · simpa only [roundedProduct, oneNumerator_value, norm_one] using
      roundList_norm_le M (List.ofFn factors) (oneNumerator M) hlist
  · change ‖value (roundList M (List.ofFn factors) (oneNumerator M)) M -
        ∏ i : Fin n, value (factors i) M‖ +
      ‖(∏ i : Fin n, value (factors i) M) - ∏ i : Fin n, z i‖ ≤ _
    nlinarith [hp.trans hsum]

theorem shrink_roundedProduct_error {n : ℕ} (a : Fin n → Numerator) (z : Fin n → ℂ)
    (M K : ℕ) (hz : ∀ i, ‖z i‖ ≤ 1)
    (he : ∀ i, ‖value (a i) M - z i‖ ≤ 48 * (K : ℝ) / (2 : ℝ) ^ M) :
    ‖value (roundedProduct (fun i => roundedPair (a i) (2 ^ M + 48 * K) M) M) M‖ ≤ 1 ∧
      ‖value (roundedProduct (fun i => roundedPair (a i) (2 ^ M + 48 * K) M) M) M -
        ∏ i : Fin n, z i‖ ≤
        (n : ℝ) * (2 * (48 * (K : ℝ) / (2 : ℝ) ^ M) + 4 / (2 : ℝ) ^ M) := by
  have hs (i : Fin n) := roundPair_safe (a i) M K (z i) (hz i) (he i)
  have h := roundedProduct_error (fun i => roundedPair (a i) (2 ^ M + 48 * K) M) z M
    (2 * (48 * (K : ℝ) / (2 : ℝ) ^ M) + 2 / (2 : ℝ) ^ M)
    (fun i => (hs i).1) hz (fun i => (hs i).2)
  have hbudget : 2 * (48 * (K : ℝ) / (2 : ℝ)^M) + 2 / (2 : ℝ)^M + 2 / (2 : ℝ)^M =
      2 * (48 * (K : ℝ) / (2 : ℝ)^M) + 4 / (2 : ℝ)^M := by ring
  rw [hbudget] at h
  exact h

theorem fixedPrecision_complexValue_eq (a : Numerator) (M : ℕ) :
    BinaryFixedPrecisionModulus.complexValue a.1 a.2 M = value a M := by
  simp [BinaryFixedPrecisionModulus.complexValue, value, BinaryDyadicFixedPrecision.fixedValue]

def modulusInput (a : Numerator) (clock : Binary) : Binary :=
  integerCodec.put a.1 ++ (integerCodec.put a.2 ++ block clock)

/-- The final modulus is computed by the actual finite square-root based
machine. The stated two-unit allowance also covers the sharper one-unit
modulus error supplied by that machine. -/
theorem roundedProduct_modulus_output {n : ℕ} (factors : Fin n → Numerator) (z : Fin n → ℂ)
    (clock : Binary) (η : ℝ) (hf : ∀ i, ‖value (factors i) clock.length‖ ≤ 1)
    (hz : ∀ i, ‖z i‖ ≤ 1) (he : ∀ i, ‖value (factors i) clock.length - z i‖ ≤ η) :
    ∃ d : ComputationalBitModel.Dyadic,
      dyadicCodec.decode (BinaryFixedPrecisionModulus.outputNorm
        (modulusInput (roundedProduct factors clock.length) clock)) = some d ∧
      0 ≤ d.value ∧ |d.value - ‖∏ i : Fin n, z i‖| ≤
        (n : ℝ) * (η + 2 / (2 : ℝ) ^ clock.length) + 2 / (2 : ℝ) ^ clock.length := by
  obtain ⟨d, hd, _, hpos, herr⟩ := BinaryFixedPrecisionModulus.outputNorm_on_encoded
    (roundedProduct factors clock.length).1 (roundedProduct factors clock.length).2 clock
  rw [fixedPrecision_complexValue_eq] at herr
  have hp := (roundedProduct_error factors z clock.length η hf hz he).2
  have hn := (abs_norm_sub_norm_le (value (roundedProduct factors clock.length) clock.length)
    (∏ i : Fin n, z i)).trans hp
  refine ⟨d, hd, hpos, ?_⟩
  have ht := abs_sub_le d.value ‖value (roundedProduct factors clock.length) clock.length‖
    ‖∏ i : Fin n, z i‖
  simp only [zpow_neg, zpow_natCast, ← one_div] at herr
  have hunit : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ clock.length := by positivity
  have hround : (1 : ℝ) / (2 : ℝ)^clock.length ≤ 2 / (2 : ℝ)^clock.length := by
    apply div_le_div_of_nonneg_right (by norm_num) (by positivity)
  exact ht.trans ((add_le_add (herr.trans hround) hn).trans_eq (by ring))

theorem shrink_roundedProduct_modulus_output {n : ℕ} (a : Fin n → Numerator) (z : Fin n → ℂ)
    (clock : Binary) (K : ℕ) (hz : ∀ i, ‖z i‖ ≤ 1)
    (he : ∀ i, ‖value (a i) clock.length - z i‖ ≤ 48 * (K : ℝ) / (2 : ℝ) ^ clock.length) :
    ∃ d : ComputationalBitModel.Dyadic,
      dyadicCodec.decode (BinaryFixedPrecisionModulus.outputNorm
        (modulusInput (roundedProduct (fun i => roundedPair (a i)
          (2 ^ clock.length + 48 * K) clock.length) clock.length) clock)) = some d ∧
      0 ≤ d.value ∧ |d.value - ‖∏ i : Fin n, z i‖| ≤
        (n : ℝ) * (2 * (48 * (K : ℝ) / (2 : ℝ) ^ clock.length) +
          4 / (2 : ℝ) ^ clock.length) + 2 / (2 : ℝ) ^ clock.length := by
  have hs (i : Fin n) := roundPair_safe (a i) clock.length K (z i) (hz i) (he i)
  have h := roundedProduct_modulus_output
    (fun i => roundedPair (a i) (2 ^ clock.length + 48 * K) clock.length) z clock
    (2 * (48 * (K : ℝ) / (2 : ℝ) ^ clock.length) + 2 / (2 : ℝ) ^ clock.length)
    (fun i => (hs i).1) hz (fun i => (hs i).2)
  have hbudget : 2 * (48 * (K : ℝ) / (2 : ℝ)^clock.length) +
      2 / (2 : ℝ)^clock.length + 2 / (2 : ℝ)^clock.length =
      2 * (48 * (K : ℝ) / (2 : ℝ)^clock.length) + 4 / (2 : ℝ)^clock.length := by ring
  rw [hbudget] at h
  exact h

end
end AdditiveDichotomyRebuild.ProductSimulationError
