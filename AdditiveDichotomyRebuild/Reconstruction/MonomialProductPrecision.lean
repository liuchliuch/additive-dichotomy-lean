import Mathlib

/-! For monomial phase and endpoint products, the sum of the individual errors
bounds both the product error and the error in its modulus. Each exact and
approximate factor must lie in the closed unit disk. -/
namespace AdditiveDichotomyReconstruction.MonomialProductPrecision

noncomputable section

def productLeft : List (ℂ × ℂ) → ℂ
  | [] => 1
  | z :: zs => z.1 * productLeft zs

def productRight : List (ℂ × ℂ) → ℂ
  | [] => 1
  | z :: zs => z.2 * productRight zs

def errorBudget : List (ℂ × ℂ) → ℝ
  | [] => 0
  | z :: zs => ‖z.1 - z.2‖ + errorBudget zs

def InUnitDisk (zs : List (ℂ × ℂ)) : Prop :=
  ∀ z ∈ zs, ‖z.1‖ ≤ 1 ∧ ‖z.2‖ ≤ 1

theorem products_norm_le_one (zs : List (ℂ × ℂ)) (h : InUnitDisk zs) :
    ‖productLeft zs‖ ≤ 1 ∧ ‖productRight zs‖ ≤ 1 := by
  induction zs with
  | nil => simp [productLeft, productRight]
  | cons z zs ih =>
    have hz := h z (by simp)
    have ht : InUnitDisk zs := fun w hw => h w (by simp [hw])
    rcases ih ht with ⟨hl, hr⟩
    constructor
    · simpa [productLeft, norm_mul] using
        (mul_le_mul hz.1 hl (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1))
    · simpa [productRight, norm_mul] using
        (mul_le_mul hz.2 hr (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1))

theorem product_error (zs : List (ℂ × ℂ)) (h : InUnitDisk zs) :
    ‖productLeft zs - productRight zs‖ ≤ errorBudget zs := by
  induction zs with
  | nil => simp [productLeft, productRight, errorBudget]
  | cons z zs ih =>
    have hz := h z (by simp)
    have ht : InUnitDisk zs := fun w hw => h w (by simp [hw])
    have hp := (products_norm_le_one zs ht).1
    have he := ih ht
    calc
      ‖productLeft (z :: zs) - productRight (z :: zs)‖ =
          ‖(z.1-z.2) * productLeft zs +
            z.2 * (productLeft zs-productRight zs)‖ := by
              congr 1; simp only [productLeft, productRight]; ring
      _ ≤ ‖z.1-z.2‖ * ‖productLeft zs‖ +
          ‖z.2‖ * ‖productLeft zs-productRight zs‖ := by
            simpa only [norm_mul] using norm_add_le
              ((z.1-z.2) * productLeft zs)
              (z.2 * (productLeft zs-productRight zs))
      _ ≤ ‖z.1-z.2‖ + errorBudget zs := by
        have h₁ := mul_le_mul_of_nonneg_left hp (norm_nonneg (z.1-z.2))
        have h₂ := mul_le_mul_of_nonneg_right hz.2
          (norm_nonneg (productLeft zs-productRight zs))
        nlinarith
      _ = errorBudget (z :: zs) := rfl

theorem modulus_error (zs : List (ℂ × ℂ)) (h : InUnitDisk zs) :
    |‖productLeft zs‖ - ‖productRight zs‖| ≤ errorBudget zs :=
  (abs_norm_sub_norm_le _ _).trans (product_error zs h)

end
end AdditiveDichotomyReconstruction.MonomialProductPrecision
