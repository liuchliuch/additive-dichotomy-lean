import AdditiveDichotomyRebuild.Reconstruction.MonomialDiskShrink
import Mathlib.Algebra.Order.Floor.Ring

/-! Rounding down to a dyadic grid of spacing `1 / 2^b` bounds the error in
each real coordinate by the grid spacing. The floor operation on arbitrary real
inputs is noncomputable. -/
namespace AdditiveDichotomyReconstruction.MonomialProductPrecision
noncomputable section

def dyadicDenom (b : ℕ) : ℝ := 2 ^ b

def dyadicFloor (b : ℕ) (x : ℝ) : ℝ :=
  (⌊dyadicDenom b * x⌋ : ℝ) / dyadicDenom b

theorem dyadicDenom_pos (b : ℕ) : 0 < dyadicDenom b := by
  exact pow_pos (by norm_num) b

theorem dyadicFloor_le (b : ℕ) (x : ℝ) : dyadicFloor b x ≤ x := by
  rw [dyadicFloor, div_le_iff₀ (dyadicDenom_pos b)]
  simpa [mul_comm] using (Int.floor_le (dyadicDenom b * x))

theorem sub_dyadicFloor_lt (b : ℕ) (x : ℝ) :
    x - dyadicFloor b x < 1 / dyadicDenom b := by
  have h := Int.lt_floor_add_one (dyadicDenom b * x)
  have hd := dyadicDenom_pos b
  have he : dyadicFloor b x * dyadicDenom b =
      (⌊dyadicDenom b * x⌋ : ℝ) := by
    simp [dyadicFloor, ne_of_gt hd]
  apply (lt_div_iff₀ hd).2
  nlinarith

theorem dyadicFloor_abs_error (b : ℕ) (x : ℝ) :
    |x - dyadicFloor b x| ≤ 1 / dyadicDenom b := by
  rw [abs_of_nonneg (sub_nonneg.mpr (dyadicFloor_le b x))]
  exact (sub_dyadicFloor_lt b x).le

/-- Both coordinates have explicit integer numerators and denominator 2^b. -/
def dyadicComplex (b : ℕ) (z : ℂ) : ℂ :=
  ⟨dyadicFloor b z.re, dyadicFloor b z.im⟩

theorem dyadicComplex_coordinate_error (b : ℕ) (z : ℂ) :
    |z.re - (dyadicComplex b z).re| ≤ 1 / dyadicDenom b ∧
    |z.im - (dyadicComplex b z).im| ≤ 1 / dyadicDenom b := by
  exact ⟨dyadicFloor_abs_error b z.re, dyadicFloor_abs_error b z.im⟩

/-- The rational representative is explicit once the two integer floors have
been obtained. Computing those floors from a gate encoding remains separate. -/
def dyadicRational (b : ℕ) (x : ℝ) : ℚ :=
  (⌊dyadicDenom b * x⌋ : ℚ) / (2 : ℚ)^b

theorem dyadicRational_cast (b : ℕ) (x : ℝ) :
    (dyadicRational b x : ℝ) = dyadicFloor b x := by
  simp [dyadicRational, dyadicFloor, dyadicDenom]

end
end AdditiveDichotomyReconstruction.MonomialProductPrecision
