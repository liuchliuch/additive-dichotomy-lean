import AdditiveDichotomyRebuild.Reconstruction.MonomialDyadicCoordinates

/-! Dyadic coordinate rounding gives a complex norm error of at most `2 / 2^b`.
For inputs in the closed unit disk, radial scaling restores disk membership
with error at most `4 / 2^b`. The rounding definition uses the noncomputable
real floor. -/
namespace AdditiveDichotomyReconstruction.MonomialProductPrecision
noncomputable section

/-- The l1 coordinate bound avoids any square-root calculation. -/
theorem complex_norm_le_coordinate_sum (w : ℂ) :
    ‖w‖ ≤ |w.re| + |w.im| := by
  calc
    ‖w‖ = ‖(w.re : ℂ) + (w.im : ℂ) * Complex.I‖ := by
      rw [Complex.re_add_im]
    _ ≤ ‖(w.re : ℂ)‖ + ‖(w.im : ℂ) * Complex.I‖ := norm_add_le _ _
    _ = |w.re| + |w.im| := by simp [norm_mul]

theorem dyadicComplex_norm_error (b : ℕ) (z : ℂ) :
    ‖z - dyadicComplex b z‖ ≤ 2 / dyadicDenom b := by
  obtain ⟨hr, hi⟩ := dyadicComplex_coordinate_error b z
  have hn := complex_norm_le_coordinate_sum (z - dyadicComplex b z)
  simp only [Complex.sub_re, Complex.sub_im] at hn
  calc
    _ ≤ 1 / dyadicDenom b + 1 / dyadicDenom b := hn.trans (add_le_add hr hi)
    _ = 2 / dyadicDenom b := by ring

/-- Shrinking the dyadic approximation gives disk membership with an
explicit error, rather than assuming the rounded number is in the disk. -/
def dyadicDisk (b : ℕ) (z : ℂ) : ℂ :=
  diskShrink (2 / dyadicDenom b) (dyadicComplex b z)

theorem dyadicDisk_norm_le_one (b : ℕ) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ‖dyadicDisk b z‖ ≤ 1 := by
  apply diskShrink_norm_le_one z (dyadicComplex b z)
  · exact div_nonneg (by norm_num) (le_of_lt (dyadicDenom_pos b))
  · exact hz
  · exact dyadicComplex_norm_error b z

theorem dyadicDisk_norm_error (b : ℕ) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ‖z - dyadicDisk b z‖ ≤ 4 / dyadicDenom b := by
  have hδ : 0 ≤ 2 / dyadicDenom b :=
    div_nonneg (by norm_num) (le_of_lt (dyadicDenom_pos b))
  have he := diskShrink_error z (dyadicComplex b z)
    (2 / dyadicDenom b) hδ hz (dyadicComplex_norm_error b z)
  change ‖z - diskShrink (2 / dyadicDenom b) (dyadicComplex b z)‖ ≤ _
  calc
    _ ≤ 2 * (2 / dyadicDenom b) := he
    _ = 4 / dyadicDenom b := by ring

end
end AdditiveDichotomyReconstruction.MonomialProductPrecision
