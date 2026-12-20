import AdditiveDichotomyRebuild.FiniteProductPrecision

/-!
# Precision for endpoint and phase products

Radially clipping each approximate table entry controls errors in
the endpoint products and the circuit phase. The per-entry precision
bound gives the numerator and denominator bounds required by
`FiniteCoordinateSeparation.mixture_ratio_quarter_error`. Computing
the table entries is a separate algorithmic question.
-/

namespace AdditiveDichotomyRebuild.FiniteTablePrecision

open FiniteProductPrecision
open scoped BigOperators

noncomputable section

def tableProduct {n : ℕ} (a : Fin n → ℂ) : ℂ := ∏ i, a i

def approximateTableProduct {n : ℕ} (a : Fin n → ℂ) : ℂ :=
  ∏ i, radialClamp (a i)

theorem tableProduct_norm_le_one {n : ℕ} (a : Fin n → ℂ)
    (ha : ∀ i, ‖a i‖ ≤ 1) : ‖tableProduct a‖ ≤ 1 :=
  norm_product_le_one Finset.univ a (fun i _ => ha i)

theorem approximateTableProduct_norm_le_one {n : ℕ} (a : Fin n → ℂ) :
    ‖approximateTableProduct a‖ ≤ 1 :=
  norm_product_le_one Finset.univ _ (fun i _ => radialClamp_norm_le_one _)

theorem approximateTableProduct_error {n : ℕ} (a a' : Fin n → ℂ)
    (ha : ∀ i, ‖a i‖ ≤ 1) {τ : ℝ} (herr : ∀ i, ‖a' i - a i‖ ≤ τ) :
    ‖approximateTableProduct a' - tableProduct a‖ ≤ 2 * n * τ := by
  simpa [tableProduct, approximateTableProduct] using
    clamped_product_error Finset.univ a a' (fun i _ => ha i) (fun i _ => herr i)

/-- Literal two endpoint products and the full circuit phase product.
No boundedness assumption is imposed on the approximate input entries. -/
theorem endpoint_phase_products_error {n L : ℕ}
    (a b a' b' : Fin n → ℂ) (phase phase' : Fin L → ℂ)
    (ha : ∀ i, ‖a i‖ ≤ 1) (hb : ∀ i, ‖b i‖ ≤ 1)
    (hp : ∀ i, ‖phase i‖ ≤ 1) {τ : ℝ}
    (haerr : ∀ i, ‖a' i - a i‖ ≤ τ) (hberr : ∀ i, ‖b' i - b i‖ ≤ τ)
    (hperr : ∀ i, ‖phase' i - phase i‖ ≤ τ) :
    ‖productNumerator (approximateTableProduct a') (approximateTableProduct b')
        (approximateTableProduct phase') -
      productNumerator (tableProduct a) (tableProduct b) (tableProduct phase)‖ ≤
        2 * (2 * (n : ℝ) + L) * τ ∧
    |productMixtureMass (approximateTableProduct a') (approximateTableProduct b') -
      productMixtureMass (tableProduct a) (tableProduct b)| ≤ 4 * n * τ := by
  have hae := approximateTableProduct_error a a' ha haerr
  have hbe := approximateTableProduct_error b b' hb hberr
  have hpe := approximateTableProduct_error phase phase' hp hperr
  have hnum := product_numerator_error
    (tableProduct a) (tableProduct b) (tableProduct phase)
    (approximateTableProduct a') (approximateTableProduct b')
    (approximateTableProduct phase')
    (tableProduct_norm_le_one a ha) (tableProduct_norm_le_one b hb)
    (tableProduct_norm_le_one phase hp) (approximateTableProduct_norm_le_one a')
    (approximateTableProduct_norm_le_one phase')
  have hmass := product_mixture_mass_error
    (tableProduct a) (tableProduct b) (approximateTableProduct a') (approximateTableProduct b')
    (tableProduct_norm_le_one a ha) (tableProduct_norm_le_one b hb)
    (approximateTableProduct_norm_le_one a') (approximateTableProduct_norm_le_one b')
  constructor <;> linarith

/-- A sufficient local precision allocation, including empty endpoints or
an empty circuit. No logarithmic or machine-cost estimate is asserted. -/
def entryBudget (n L : ℕ) (η d : ℝ) : ℝ :=
  η * d / (64 * ((n : ℝ) + L + 1))

theorem entryBudget_nonneg (n L : ℕ) {η d : ℝ} (hη : 0 ≤ η) (hd : 0 ≤ d) :
    0 ≤ entryBudget n L η d := by unfold entryBudget; positivity

theorem entryBudget_numerator (n L : ℕ) {η d τ : ℝ} (hη : 0 ≤ η) (hd : 0 ≤ d)
    (hτ : 0 ≤ τ) (hbudget : τ ≤ entryBudget n L η d) :
    2 * (2 * (n : ℝ) + L) * τ ≤ η * d / 16 := by
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have hL : 0 ≤ (L : ℝ) := Nat.cast_nonneg _
  have hpos : 0 < 64 * ((n : ℝ) + L + 1) := by positivity
  have h := (le_div_iff₀ hpos).mp hbudget
  nlinarith

theorem entryBudget_denominator (n L : ℕ) {η d τ : ℝ} (hη : 0 ≤ η) (hd : 0 ≤ d)
    (hτ : 0 ≤ τ) (hbudget : τ ≤ entryBudget n L η d) :
    4 * (n : ℝ) * τ ≤ η * d / 16 := by
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have hL : 0 ≤ (L : ℝ) := Nat.cast_nonneg _
  have hpos : 0 < 64 * ((n : ℝ) + L + 1) := by positivity
  have h := (le_div_iff₀ hpos).mp hbudget
  nlinarith

end
end AdditiveDichotomyRebuild.FiniteTablePrecision
