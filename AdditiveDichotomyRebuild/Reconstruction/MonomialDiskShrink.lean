import AdditiveDichotomyRebuild.Reconstruction.MonomialProbabilityPrecision

/-! If `q` approximates a point of the closed unit disk within `δ ≥ 0`, scaling
`q` by `1 / (1 + δ)` puts it in the disk with error at most `2 * δ`. Rational
inputs and a rational error bound suffice for this scaling. -/
namespace AdditiveDichotomyReconstruction.MonomialProductPrecision

noncomputable section

/-- Scaling uses only a reciprocal; rational complex input and rational margin
therefore admit rational output. -/
def diskShrink (δ : ℝ) (q : ℂ) : ℂ := (1 / (1 + δ)) • q

theorem diskShrink_norm_le_one (z q : ℂ) (δ : ℝ)
    (hδ : 0 ≤ δ) (hz : ‖z‖ ≤ 1) (he : ‖z - q‖ ≤ δ) :
    ‖diskShrink δ q‖ ≤ 1 := by
  have hd : 0 < 1 + δ := by linarith
  have ht : 0 ≤ 1 / (1 + δ) := by positivity
  have hq : ‖q‖ ≤ 1 + δ := by
    have hh := norm_add_le z (q - z)
    rw [add_sub_cancel, norm_sub_rev] at hh
    linarith
  calc
    ‖diskShrink δ q‖ = (1 / (1 + δ)) * ‖q‖ := by
      simp only [diskShrink, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]
    _ ≤ (1 / (1 + δ)) * (1 + δ) := mul_le_mul_of_nonneg_left hq ht
    _ = 1 := by field_simp

/-- The safety scaling loses at most a factor two in the approximation error. -/
theorem diskShrink_error (z q : ℂ) (δ : ℝ)
    (hδ : 0 ≤ δ) (hz : ‖z‖ ≤ 1) (he : ‖z - q‖ ≤ δ) :
    ‖z - diskShrink δ q‖ ≤ 2 * δ := by
  let t : ℝ := 1 / (1 + δ)
  have hd : 0 < 1 + δ := by linarith
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have ht1 : t ≤ 1 := by
    dsimp [t]
    exact (div_le_one hd).2 (by linarith)
  have hs : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have hid : t * (1 + δ) = 1 := by dsimp [t]; field_simp
  have hdecomp : z - t • q = (1-t) • z + t • (z-q) := by
    rw [sub_smul, one_smul, smul_sub]
    abel
  have hbound : ‖z - diskShrink δ q‖ ≤ (1-t) + t*δ := by
    change ‖z - t • q‖ ≤ _
    rw [hdecomp]
    calc
      ‖(1-t) • z + t • (z-q)‖ ≤
          ‖(1-t) • z‖ + ‖t • (z-q)‖ := norm_add_le _ _
      _ = (1-t)*‖z‖ + t*‖z-q‖ := by
        simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs, abs_of_nonneg ht]
      _ ≤ (1-t) + t*δ := by
        have h₁ := mul_le_mul_of_nonneg_left hz hs
        have h₂ := mul_le_mul_of_nonneg_left he ht
        linarith
  have htd : t * δ ≤ δ := by nlinarith
  nlinarith

end
end AdditiveDichotomyReconstruction.MonomialProductPrecision
