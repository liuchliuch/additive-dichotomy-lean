import AdditiveDichotomyRebuild.Reconstruction.AlgebraicSlopeCertificate
import Mathlib

namespace AdditiveDichotomyRebuild.AlgebraicFixedRootCodePolynomial
noncomputable section
open AdditiveDichotomyReconstruction.AlgebraicHorner
open AdditiveDichotomyReconstruction.AlgebraicSlopeCertificate
set_option maxHeartbeats 800000
local notation "certSlope" => AdditiveDichotomyReconstruction.AlgebraicSlopeCertificate.slope

/-- The executable coefficient-list polynomial agrees with the ordinary rational polynomial. -/
theorem polynomial_eq_map (p : List ℚ) :
    polynomial p = (Polynomial.ofCoeffList p).map (algebraMap ℚ ℝ) := by
  induction p with
  | nil => simp [polynomial]
  | cons a as ih => simp [polynomial, Polynomial.ofCoeffList_cons, ih]

theorem polynomial_coeffList (p : Polynomial ℚ) :
    polynomial p.coeffList.reverse = p.map (algebraMap ℚ ℝ) := by
  rw [polynomial_eq_map, Polynomial.ofCoeffList_reverse_coeffList]

/-- The diagonal of the divided-difference program is the true derivative. -/
theorem slope_diag_eq_derivative (p : List ℚ) (x : ℝ) :
    certSlope p x x = (polynomial p).derivative.eval x := by
  induction p with
  | nil => simp [AdditiveDichotomyReconstruction.AlgebraicSlopeCertificate.slope, polynomial]
  | cons a as ih =>
      simp [AdditiveDichotomyReconstruction.AlgebraicSlopeCertificate.slope,
        polynomial, Polynomial.derivative_mul, ih, eval_polynomial]

/-- Characteristic zero makes the minimal polynomial root simple. -/
theorem algebraic_simple_polynomial (x : ℝ) (hx : IsAlgebraic ℚ x) :
    ∃ p : Polynomial ℚ, (p.map (algebraMap ℚ ℝ)).eval x = 0 ∧
      (p.map (algebraMap ℚ ℝ)).derivative.eval x ≠ 0 := by
  refine ⟨minpoly ℚ x, ?_, ?_⟩
  · simpa only [Polynomial.eval_map, Polynomial.aeval_def] using minpoly.aeval ℚ x
  · have hs := (minpoly.irreducible hx.isIntegral).separable
    have hd := hs.aeval_derivative_ne_zero (minpoly.aeval ℚ x)
    simpa only [Polynomial.derivative_map, Polynomial.eval_map, Polynomial.aeval_def] using hd

/-- Internally orient the rational polynomial so that the designated algebraic
root has positive derivative; its finite coefficient list is the program input. -/
theorem exists_positive_slope_polynomial (x : ℝ) (hx : IsAlgebraic ℚ x) :
    ∃ p : List ℚ, evalR p x = 0 ∧ 0 < certSlope p x x := by
  obtain ⟨q,hq,hd⟩ := algebraic_simple_polynomial x hx
  rcases lt_or_gt_of_ne hd with hneg | hpos
  · refine ⟨(-q).coeffList.reverse, ?_, ?_⟩
    · rw [← eval_polynomial, polynomial_coeffList]
      simpa using congrArg Neg.neg hq
    · rw [slope_diag_eq_derivative, polynomial_coeffList]
      simpa using neg_pos.mpr hneg
  · refine ⟨q.coeffList.reverse, ?_, ?_⟩
    · rw [← eval_polynomial, polynomial_coeffList]
      exact hq
    · rw [slope_diag_eq_derivative, polynomial_coeffList]
      exact hpos

end
end AdditiveDichotomyRebuild.AlgebraicFixedRootCodePolynomial
