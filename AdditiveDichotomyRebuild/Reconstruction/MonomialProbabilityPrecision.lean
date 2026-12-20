import AdditiveDichotomyRebuild.Reconstruction.MonomialProductPrecision

/-! With both exact and approximate factors in the closed unit disk, the
squared moduli of the products differ by at most twice the sum of the
individual errors. A uniform precision bound on the factors then ensures the
requested probability error. -/
namespace AdditiveDichotomyReconstruction.MonomialProductPrecision

noncomputable section

/-- The same additive amplitude error budget controls squared moduli,
with an explicit factor two, because both complete products lie in the disk. -/
theorem probability_error (zs : List (ℂ × ℂ)) (h : InUnitDisk zs) :
    |‖productLeft zs‖ ^ 2 - ‖productRight zs‖ ^ 2| ≤
      2 * errorBudget zs := by
  obtain ⟨hl, hr⟩ := products_norm_le_one zs h
  have he := modulus_error zs h
  have hn : 0 ≤ ‖productLeft zs‖ + ‖productRight zs‖ :=
    add_nonneg (norm_nonneg _) (norm_nonneg _)
  calc
    |‖productLeft zs‖ ^ 2 - ‖productRight zs‖ ^ 2| =
        |‖productLeft zs‖ - ‖productRight zs‖| *
          (‖productLeft zs‖ + ‖productRight zs‖) := by
            rw [← abs_of_nonneg hn, ← abs_mul]
            congr 1
            ring
    _ ≤ |‖productLeft zs‖ - ‖productRight zs‖| * 2 := by
      exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    _ ≤ 2 * errorBudget zs := by linarith

/-- A uniform error allowance gives a budget linear in the actual list length. -/
theorem errorBudget_le_length_mul (zs : List (ℂ × ℂ)) (δ : ℝ)
    (hδ : ∀ z ∈ zs, ‖z.1 - z.2‖ ≤ δ) :
    errorBudget zs ≤ (zs.length : ℝ) * δ := by
  induction zs with
  | nil => simp [errorBudget]
  | cons z zs ih =>
    have hz := hδ z (by simp)
    have ht := ih (fun w hw => hδ w (by simp [hw]))
    simp only [errorBudget, List.length_cons, Nat.cast_add, Nat.cast_one]
    nlinarith

/-- Choose a safe denominator even for the empty circuit/product. No division
by the number of gates is needed, and the empty product case is included. -/
theorem probability_error_of_uniform_precision
    (zs : List (ℂ × ℂ)) (h : InUnitDisk zs) (ε : ℝ) (hε : 0 ≤ ε)
    (he : ∀ z ∈ zs,
      ‖z.1 - z.2‖ ≤ ε / (2 * ((zs.length : ℝ) + 1))) :
    |‖productLeft zs‖ ^ 2 - ‖productRight zs‖ ^ 2| ≤ ε := by
  have hn : 0 ≤ (zs.length : ℝ) := Nat.cast_nonneg _
  have hd : 0 < 2 * ((zs.length : ℝ) + 1) := by positivity
  have hb := errorBudget_le_length_mul zs
    (ε / (2 * ((zs.length : ℝ) + 1))) he
  have hq : 0 ≤ ε / (2 * ((zs.length : ℝ) + 1)) :=
    div_nonneg hε (le_of_lt hd)
  have hid : (ε / (2 * ((zs.length : ℝ) + 1))) *
      (2 * ((zs.length : ℝ) + 1)) = ε :=
    div_mul_cancel₀ ε (ne_of_gt hd)
  have hp := probability_error zs h
  nlinarith

end
end AdditiveDichotomyReconstruction.MonomialProductPrecision
