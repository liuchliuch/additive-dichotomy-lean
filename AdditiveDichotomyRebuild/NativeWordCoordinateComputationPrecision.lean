import AdditiveDichotomyRebuild.NativeFixedMatrixGramError
import AdditiveDichotomyRebuild.FixedMatrixLogPrecision
import AdditiveDichotomyRebuild.NativeWordCoordinateComputationError

/-! A fixed precision offset absorbs the real Gram-inverse norm and the
fixed trace-functional coefficient. The variable raw-input magnitude is
paid by a linear increase of the physical precision clock. -/
namespace AdditiveDichotomyRebuild.NativeWordCoordinateComputation

open NativeFixedMatrixGramError
open FixedMatrixLogPrecision (δ)
noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

def fixedCoordinateCoefficient (D r : ℕ) (g : ℝ) : ℝ :=
  2 * (r : ℝ) ^ 3 + 2 * (g + 1) * (r : ℝ) ^ 2 * (D : ℝ) ^ 2 +
    (r : ℝ) ^ 2 * traceBound (Fin D) * (D : ℝ) ^ 2 * (22 * (g + 1) + 32)

theorem delta_nonneg (B : ℕ) : 0 ≤ δ B := by unfold δ; positivity

theorem delta_le_one (B : ℕ) : δ B ≤ 1 := by
  have hp : (1 : ℝ) ≤ (2 : ℝ) ^ B := one_le_pow₀ (by norm_num)
  have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hp
  simpa only [δ, div_one] using h

theorem delta_mono (a b : ℕ) (hab : a ≤ b) : δ b ≤ δ a := by
  unfold δ
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) hab)

theorem exists_coordinateShift (D r : ℕ) (g : ℝ) :
    ∃ K : ℕ, fixedCoordinateCoefficient D r g ≤ (2 : ℝ) ^ K := by
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt (fixedCoordinateCoefficient D r g)
    (by norm_num : (1 : ℝ) < 2)
  exact ⟨K, hK.le⟩

def coordinateShift (D r : ℕ) (g : ℝ) : ℕ := Classical.choose (exists_coordinateShift D r g)

theorem fixedCoordinateCoefficient_le_two_pow (D r : ℕ) (g : ℝ) :
    fixedCoordinateCoefficient D r g ≤ (2 : ℝ) ^ coordinateShift D r g :=
  Classical.choose_spec (exists_coordinateShift D r g)

/-- The raw input norm contributes only the displayed power of the raw
request length; every remaining coefficient is fixed preprocessing data. -/
theorem coordinate_coefficient_absorption (D r : ℕ) (g : ℝ) (L : ℕ) (hg : 0 ≤ g) :
    coordinateErrorCoefficient D r g ((D : ℝ) ^ 2 * (2 : ℝ) ^ (2 * L + 4)) ≤
      fixedCoordinateCoefficient D r g * (2 : ℝ) ^ (2 * L) := by
  have hP : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * L) := one_le_pow₀ (by norm_num)
  have hT : 0 ≤ traceBound (Fin D) := (traceBound_pos (ι := Fin D)).le
  have hc : 0 ≤ 2 * (r : ℝ) ^ 3 + 2 * (g + 1) * (r : ℝ) ^ 2 * (D : ℝ) ^ 2 +
      6 * (r : ℝ) ^ 2 * traceBound (Fin D) * (D : ℝ) ^ 2 * (g + 1) := by positivity
  have heq : fixedCoordinateCoefficient D r g * (2 : ℝ) ^ (2 * L) -
      coordinateErrorCoefficient D r g ((D : ℝ) ^ 2 * (2 : ℝ) ^ (2 * L + 4)) =
      ((2 : ℝ) ^ (2 * L) - 1) *
        (2 * (r : ℝ) ^ 3 + 2 * (g + 1) * (r : ℝ) ^ 2 * (D : ℝ) ^ 2 +
          6 * (r : ℝ) ^ 2 * traceBound (Fin D) * (D : ℝ) ^ 2 * (g + 1)) := by
    unfold fixedCoordinateCoefficient coordinateErrorCoefficient
    rw [pow_add]
    norm_num
    ring
  have h := mul_nonneg (sub_nonneg.mpr hP) hc
  rw [← heq] at h
  exact sub_nonneg.mp h

/-- The full raw input length pays for its exponential magnitude, while
the inverse-Gram and trace coefficients only add a fixed clock shift. -/
theorem coordinate_precision (D r : ℕ) (g : ℝ) (L eR : ℕ) :
    fixedCoordinateCoefficient D r g * (2 : ℝ) ^ (2 * L) *
      δ (4 * L + eR + coordinateShift D r g) ≤ δ L := by
  have hc := fixedCoordinateCoefficient_le_two_pow D r g
  have hp : (2 : ℝ) ^ (coordinateShift D r g + 2 * L + L) ≤
      2 ^ (4 * L + eR + coordinateShift D r g) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hm : fixedCoordinateCoefficient D r g * (2 : ℝ) ^ (2 * L) * 2 ^ L ≤
      2 ^ (4 * L + eR + coordinateShift D r g) := by
    calc
      _ ≤ (2 : ℝ) ^ coordinateShift D r g * (2 : ℝ) ^ (2 * L) * 2 ^ L := by
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hc
          (by positivity : (0 : ℝ) ≤ 2 ^ (2 * L) * 2 ^ L)
      _ = (2 : ℝ) ^ (coordinateShift D r g + 2 * L + L) := by rw [pow_add, pow_add]
      _ ≤ _ := hp
  unfold δ
  rw [mul_one_div]
  exact (div_le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ (4 * L + eR + coordinateShift D r g))
    (by positivity : (0 : ℝ) < 2 ^ L)).mpr (by simpa only [one_mul] using hm)

/-- The complete coordinate-error coefficient with the actual raw-input
norm bound is absorbed by the physical coordinate precision clock. -/
theorem coordinate_total_precision (D r : ℕ) (g : ℝ) (L eR : ℕ) (hg : 0 ≤ g) :
    coordinateErrorCoefficient D r g ((D : ℝ) ^ 2 * (2 : ℝ) ^ (2 * L + 4)) *
      δ (4 * L + eR + coordinateShift D r g) ≤ δ L := by
  exact (mul_le_mul_of_nonneg_right (coordinate_coefficient_absorption D r g L hg)
    (delta_nonneg _)).trans (coordinate_precision D r g L eR)

end
end AdditiveDichotomyRebuild.NativeWordCoordinateComputation
