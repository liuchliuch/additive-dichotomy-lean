import AdditiveDichotomyRebuild.NativeAlgebraicMonomialPolynomialSystem
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-! # Descent of binary quadratic systems over the real algebraic numbers

The coefficient field is the relative algebraic closure of `ℚ` in `ℝ`.
Every algebraic real over this field belongs to it.  A common real root
of a family of univariate polynomials can therefore be specialized to a
root in that field: an algebraic parameter already belongs to the field,
whereas evaluation at a transcendental parameter is injective.  The
projective version gives descent for any family of binary homogeneous
quadratics, without a real-closed-field transfer principle.
-/

namespace AdditiveDichotomyRebuild.NativeAlgebraicMonomialDescentBinary

open Polynomial
open NativeAlgebraicMonomialPolynomialSystem

noncomputable section

variable {K L I : Type*} [Field K] [Field L] [Algebra K L]

/-- The relative algebraic closure has no further algebraic elements
inside the ambient real field. -/
theorem realAlgebraic_range_of_isAlgebraic {x : ℝ}
    (hx : IsAlgebraic RealAlgebraic x) :
    ∃ a : RealAlgebraic, algebraMap RealAlgebraic ℝ a = x := by
  have hm : x ∈ algebraicClosure RealAlgebraic ℝ := mem_algebraicClosure_iff.mpr hx
  rw [algebraicClosure.algebraicClosure_eq_bot] at hm
  exact IntermediateField.mem_bot.mp hm

/-- At a transcendental argument, vanishing means that the polynomial
itself is zero. -/
theorem polynomial_eq_zero_of_transcendental {t : L} (ht : Transcendental K t)
    {p : K[X]} (hp : aeval t p = 0) : p = 0 := by
  apply (transcendental_iff_injective.mp ht)
  simpa using hp

/-- Common univariate roots descend whenever the coefficient field is
relatively algebraically closed in the ambient field. -/
theorem univariate_common_root_of_relatively_closed
    (hclosed : ∀ x : L, IsAlgebraic K x → ∃ a : K, algebraMap K L a = x)
    (P : I → K[X]) {t : L} (ht : ∀ i, aeval t (P i) = 0) :
    ∃ s : K, ∀ i, (P i).eval s = 0 := by
  classical
  by_cases ha : IsAlgebraic K t
  · obtain ⟨s, rfl⟩ := hclosed t ha
    refine ⟨s, fun i ↦ ?_⟩
    apply (algebraMap K L).injective
    simpa only [map_zero, aeval_algebraMap_apply_eq_algebraMap_eval] using ht i
  · refine ⟨0, fun i ↦ ?_⟩
    rw [polynomial_eq_zero_of_transcendental ha (ht i)]
    exact eval_zero

/-- Actual descent over the real algebraic numbers; no solution-transfer
hypothesis is supplied by the caller. -/
theorem realAlgebraic_univariate_common_root
    (P : I → RealAlgebraic[X]) {t : ℝ} (ht : ∀ i, aeval t (P i) = 0) :
    ∃ s : RealAlgebraic, ∀ i, (P i).eval s = 0 :=
  univariate_common_root_of_relatively_closed
    (fun _ ↦ realAlgebraic_range_of_isAlgebraic) P ht

/-- The affine chart of a binary homogeneous quadratic. -/
def binaryPolynomial (a b c : K) : K[X] :=
  C a * X ^ 2 + C b * X + C c

@[simp]
theorem binaryPolynomial_eval (a b c s : K) :
    (binaryPolynomial a b c).eval s = a * s ^ 2 + b * s + c := by
  simp [binaryPolynomial]

@[simp]
theorem binaryPolynomial_aeval (a b c : K) (t : L) :
    aeval t (binaryPolynomial a b c) =
      algebraMap K L a * t ^ 2 + algebraMap K L b * t + algebraMap K L c := by
  simp [binaryPolynomial]

/-- A common nonzero ambient point of binary homogeneous quadratics
descends to a nonzero point over a relatively algebraically closed field. -/
theorem binary_common_zero_of_relatively_closed
    (hclosed : ∀ x : L, IsAlgebraic K x → ∃ a : K, algebraMap K L a = x)
    (a b c : I → K) {x y : L} (hne : x ≠ 0 ∨ y ≠ 0)
    (hzero : ∀ i, algebraMap K L (a i) * x ^ 2 +
      algebraMap K L (b i) * x * y + algebraMap K L (c i) * y ^ 2 = 0) :
    ∃ u v : K, (u ≠ 0 ∨ v ≠ 0) ∧
      ∀ i, a i * u ^ 2 + b i * u * v + c i * v ^ 2 = 0 := by
  classical
  by_cases hy : y = 0
  · have hx : x ≠ 0 := hne.resolve_right (not_not.mpr hy)
    refine ⟨1, 0, Or.inl one_ne_zero, fun i ↦ ?_⟩
    have hi : algebraMap K L (a i) = 0 := by
      have hh := hzero i
      simp only [hy, mul_zero, zero_pow (by decide : 2 ≠ 0), add_zero] at hh
      exact (mul_eq_zero.mp hh).resolve_right (pow_ne_zero 2 hx)
    have hai : a i = 0 := (algebraMap K L).injective (by simpa using hi)
    simp [hai]
  · have hroot : ∀ i, aeval (x / y) (binaryPolynomial (a i) (b i) (c i)) = 0 := by
      intro i
      rw [binaryPolynomial_aeval]
      field_simp
      linear_combination hzero i
    obtain ⟨s, hs⟩ := univariate_common_root_of_relatively_closed hclosed
      (fun i ↦ binaryPolynomial (a i) (b i) (c i)) hroot
    refine ⟨s, 1, Or.inr one_ne_zero, fun i ↦ ?_⟩
    simpa using hs i

/-- Every family of binary homogeneous quadratics over the actual real
algebraic numbers descends from a nonzero real point. -/
theorem realAlgebraic_binary_common_zero (a b c : I → RealAlgebraic)
    {x y : ℝ} (hne : x ≠ 0 ∨ y ≠ 0)
    (hzero : ∀ i, (a i : ℝ) * x ^ 2 +
      (b i : ℝ) * x * y + (c i : ℝ) * y ^ 2 = 0) :
    ∃ u v : RealAlgebraic, (u ≠ 0 ∨ v ≠ 0) ∧
      ∀ i, a i * u ^ 2 + b i * u * v + c i * v ^ 2 = 0 :=
  binary_common_zero_of_relatively_closed
    (fun _ ↦ realAlgebraic_range_of_isAlgebraic) a b c hne hzero

end

end AdditiveDichotomyRebuild.NativeAlgebraicMonomialDescentBinary
