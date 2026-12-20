import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic

/-! Trace constraints for the commutant of a signed projective-point action. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open scoped Matrix

/-- An idempotent in the span of the identity and a nonzero matrix with zero diagonal
has trace equal to the full or half degree if the second matrix squares to a scalar. -/
theorem signed_projection_trace_cases {X : Type*} [Fintype X] [DecidableEq X]
    (A P : Matrix X X ℂ) (c u v : ℂ)
    (hdiag : ∀ x, A x x = 0) (hoff : ∃ x y, A x y ≠ 0)
    (hA : A * A = c • 1)
    (hP : P = u • 1 + v • A) (hPP : P * P = P) (htr0 : P.trace ≠ 0) :
    P.trace = (Fintype.card X : ℂ) ∨ 2 * P.trace = (Fintype.card X : ℂ) := by
  have hsquare : P * P =
      (u ^ 2 + v ^ 2 * c) • (1 : Matrix X X ℂ) + (2 * u * v) • A := by
    rw [hP]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, hA, smul_smul]
    module
  have hcoef : (u ^ 2 + v ^ 2 * c - u) • (1 : Matrix X X ℂ) +
      (2 * u * v - v) • A = 0 := by
    rw [hsquare, hP] at hPP
    linear_combination (norm := module) hPP
  obtain ⟨x, y, hxy⟩ := hoff
  have hne : x ≠ y := by
    intro h
    subst y
    exact hxy (hdiag x)
  have hv : 2 * u * v - v = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_right hxy
    simpa [Matrix.one_apply, hne] using congrArg (fun M : Matrix X X ℂ => M x y) hcoef
  have hu : u ^ 2 + v ^ 2 * c - u = 0 := by
    simpa [hdiag x] using congrArg (fun M : Matrix X X ℂ => M x x) hcoef
  have htrace : P.trace = u * (Fintype.card X : ℂ) := by
    have ht : A.trace = 0 := by simp [Matrix.trace, hdiag]
    rw [hP, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one, ht,
      smul_zero, add_zero, smul_eq_mul]
  by_cases hv0 : v = 0
  · have hu' : u * (u - 1) = 0 := by
      rw [hv0] at hu
      linear_combination hu
    rcases mul_eq_zero.mp hu' with hu0 | hu1
    · exact False.elim (htr0 (by simpa [hu0] using htrace))
    · left
      simpa [sub_eq_zero.mp hu1] using htrace
  · have hu2 : 2 * u = 1 := by
      apply sub_eq_zero.mp
      exact (mul_eq_zero.mp (show (2 * u - 1) * v = 0 by linear_combination hv)).resolve_right hv0
    right
    rw [htrace, ← mul_assoc, hu2, one_mul]

end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
