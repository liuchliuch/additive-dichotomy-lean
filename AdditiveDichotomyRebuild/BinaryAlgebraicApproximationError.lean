import AdditiveDichotomyRebuild.Reconstruction.AlgebraicComplexCoordinates
import AdditiveDichotomyRebuild.ComputationalBitModel

/-! The actual bisection midpoint error and dyadic rounding error add to
the requested precision. The fixed interval-width offset is selected
internally from the code's rational interval. -/
namespace AdditiveDichotomyRebuild.BinaryAlgebraicApproximation

open ComputationalBitModel
open AdditiveDichotomyReconstruction.AlgebraicComplexCoordinates

theorem exists_widthOffset (c : RealCode) :
    ∃ k : ℕ, (c.interval.2 : ℝ) - (c.interval.1 : ℝ) ≤ (2 : ℝ) ^ k := by
  obtain ⟨k,hk⟩ := exists_nat_gt ((c.interval.2 : ℝ) - (c.interval.1 : ℝ))
  refine ⟨k,hk.le.trans ?_⟩
  have hp : k < 2 ^ k := Nat.lt_two_pow_self
  exact_mod_cast hp.le

/-- A fixed preprocessing constant belonging to the designated real code. -/
noncomputable def widthOffset (c : RealCode) : ℕ := (exists_widthOffset c).choose

theorem widthOffset_bound (c : RealCode) :
    (c.interval.2 : ℝ) - (c.interval.1 : ℝ) ≤ (2 : ℝ) ^ widthOffset c :=
  (exists_widthOffset c).choose_spec

theorem approx_error_with_offset (c : RealCode) (x : ℝ) (hv : c.ValidFor x)
    (k : ℕ) (hk : (c.interval.2 : ℝ) - (c.interval.1 : ℝ) ≤ (2 : ℝ) ^ k)
    (m : ℕ) :
    |(c.approx (m+k) : ℝ) - x| ≤ 1 / (2 : ℝ) ^ (m+1) := by
  apply (c.error x hv (m+k)).trans
  calc
    ((c.interval.2 : ℝ) - (c.interval.1 : ℝ)) / (2 * 2 ^ (m+k)) ≤
        (2 : ℝ) ^ k / (2 * 2 ^ (m+k)) :=
      div_le_div_of_nonneg_right hk (by positivity)
    _ = 1 / (2 : ℝ) ^ (m+1) := by
      rw [pow_add,pow_succ]
      field_simp

/-- The actual dyadic output and the actual rational midpoint each receive
half the final error budget. -/
theorem dyadic_approximation_error (c : RealCode) (x : ℝ) (hv : c.ValidFor x)
    (k : ℕ) (hk : (c.interval.2 : ℝ) - (c.interval.1 : ℝ) ≤ (2 : ℝ) ^ k)
    (m : ℕ) (dy : ComputationalBitModel.Dyadic)
    (hround : |dy.value - (c.approx (m+k) : ℝ)| ≤ 1 / (2 : ℝ) ^ (m+1)) :
    |dy.value - x| ≤ (2 : ℝ) ^ (-(m : ℤ)) := by
  have hmid := approx_error_with_offset c x hv k hk m
  calc
    |dy.value-x| = |(dy.value-(c.approx (m+k) : ℝ)) + ((c.approx (m+k) : ℝ)-x)| := by
      congr 1
      ring
    _ ≤ |dy.value-(c.approx (m+k) : ℝ)| + |(c.approx (m+k) : ℝ)-x| := abs_add_le _ _
    _ ≤ 1 / (2 : ℝ) ^ (m+1) + 1 / (2 : ℝ) ^ (m+1) := add_le_add hround hmid
    _ = (2 : ℝ) ^ (-(m : ℤ)) := by
      rw [zpow_neg,zpow_natCast,pow_succ]
      field_simp
      norm_num

theorem dyadic_approximation_error_widthOffset (c : RealCode) (x : ℝ)
    (hv : c.ValidFor x) (m : ℕ) (dy : ComputationalBitModel.Dyadic)
    (hround : |dy.value - (c.approx (m + widthOffset c) : ℝ)| ≤
      1 / (2 : ℝ) ^ (m+1)) :
    |dy.value-x| ≤ (2 : ℝ) ^ (-(m : ℤ)) :=
  dyadic_approximation_error c x hv (widthOffset c) (widthOffset_bound c) m dy hround

end AdditiveDichotomyRebuild.BinaryAlgebraicApproximation
