import AdditiveDichotomyRebuild.NativeAlgebraicMonomialDescentBinary

/-! # Common quadratic equations on a rationally parametrized conic

A ternary quadratic with a regular rational point has the normal form
`x * (a*y + b*z) + c*y² + d*y*z + e*z²`.  Projection from that point
parametrizes the conic by three explicit polynomials.  If a common real
zero of any family of quadratic equations lies in this chart, then it
descends to a nonzero real algebraic zero.  For a transcendental chart
parameter all substituted polynomials vanish identically; the values
zero and one supply a parameter avoiding the single exceptional value.
-/

namespace AdditiveDichotomyRebuild.NativeAlgebraicMonomialDescentConic

open Polynomial
open NativeAlgebraicMonomialPolynomialSystem
open NativeAlgebraicMonomialDescentBinary
open scoped BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 800000

variable {K L I : Type*} [Field K] [Field L] [Algebra K L]

/-- An arbitrary (not necessarily symmetric) coefficient matrix for a
homogeneous ternary quadratic. -/
def quadraticValue (A : Fin 3 → Fin 3 → K) (v : Fin 3 → L) : L :=
  ∑ i, ∑ j, algebraMap K L (A i j) * v i * v j

theorem quadraticValue_scale (A : Fin 3 → Fin 3 → K) (v : Fin 3 → L) (r : L) :
    quadraticValue A (fun i ↦ r * v i) = r ^ 2 * quadraticValue A v := by
  simp only [quadraticValue, Fin.sum_univ_succ]
  ring

theorem quadraticValue_algebraMap (A : Fin 3 → Fin 3 → K) (v : Fin 3 → K) :
    quadraticValue A (fun i ↦ algebraMap K L (v i)) =
      algebraMap K L (quadraticValue A v) := by
  simp [quadraticValue, map_sum, map_mul]

/-- Substitution of three polynomials into an arbitrary homogeneous
quadratic remains a polynomial over the coefficient field. -/
def quadraticAlong (A : Fin 3 → Fin 3 → K) (p : Fin 3 → K[X]) : K[X] :=
  ∑ i, ∑ j, C (A i j) * p i * p j

theorem quadraticAlong_aeval (A : Fin 3 → Fin 3 → K) (p : Fin 3 → K[X]) (t : L) :
    aeval t (quadraticAlong A p) = quadraticValue A (fun i ↦ aeval t (p i)) := by
  simp [quadraticAlong, quadraticValue]

theorem quadraticAlong_eval (A : Fin 3 → Fin 3 → K) (p : Fin 3 → K[X]) (t : K) :
    (quadraticAlong A p).eval t = quadraticValue A (fun i ↦ (p i).eval t) := by
  simp [quadraticAlong, quadraticValue, eval_finsetSum]

/-- The standard parametrization of a conic with regular point `(1,0,0)`. -/
def conicPoint {R : Type*} [CommRing R] (a b c d e t : R) : Fin 3 → R :=
  ![-(c + d * t + e * t ^ 2), a + b * t, t * (a + b * t)]

/-- The conic parametrization, before evaluation. -/
def conicPolynomialPoint (a b c d e : K) : Fin 3 → K[X] :=
  conicPoint (C a) (C b) (C c) (C d) (C e) X

theorem conicPolynomialPoint_aeval (a b c d e : K) (t : L) (i : Fin 3) :
    aeval t (conicPolynomialPoint a b c d e i) =
      conicPoint (algebraMap K L a) (algebraMap K L b)
        (algebraMap K L c) (algebraMap K L d) (algebraMap K L e) t i := by
  fin_cases i <;> simp [conicPolynomialPoint, conicPoint]

theorem conicPolynomialPoint_eval (a b c d e t : K) (i : Fin 3) :
    (conicPolynomialPoint a b c d e i).eval t = conicPoint a b c d e t i := by
  fin_cases i <;> simp [conicPolynomialPoint, conicPoint]

/-- Every parametrized point satisfies the conic equation. -/
theorem conicPoint_equation {R : Type*} [CommRing R] (a b c d e t : R) :
    let p := conicPoint a b c d e t
    p 0 * (a * p 1 + b * p 2) + c * p 1 ^ 2 + d * p 1 * p 2 + e * p 2 ^ 2 = 0 := by
  simp [conicPoint]
  ring

/-- The two parameters zero and one suffice to avoid the exceptional
point of the conic parametrization. -/
theorem exists_nonzero_conicPoint (a b c d e : K) (hab : a ≠ 0 ∨ b ≠ 0) :
    ∃ t : K, conicPoint a b c d e t 1 ≠ 0 := by
  by_cases ha : a = 0
  · refine ⟨1, ?_⟩
    simpa [conicPoint, ha] using hab.resolve_left (not_not.mpr ha)
  · exact ⟨0, by simpa [conicPoint] using ha⟩

/-- In the affine chart `y ≠ 0`, the parametrization is a scalar multiple
of the original point.  The statement is an explicit rational identity. -/
theorem conicPoint_eq_scale (a b c d e : K) {v : Fin 3 → L}
    (hy : v 1 ≠ 0)
    (hq : v 0 * (algebraMap K L a * v 1 + algebraMap K L b * v 2) +
      algebraMap K L c * v 1 ^ 2 + algebraMap K L d * v 1 * v 2 +
      algebraMap K L e * v 2 ^ 2 = 0) :
    conicPoint (algebraMap K L a) (algebraMap K L b)
      (algebraMap K L c) (algebraMap K L d) (algebraMap K L e) (v 2 / v 1) =
        fun i ↦ ((algebraMap K L a + algebraMap K L b * (v 2 / v 1)) / v 1) * v i := by
  funext i
  fin_cases i
  · change -(algebraMap K L c + algebraMap K L d * (v 2 / v 1) +
        algebraMap K L e * (v 2 / v 1) ^ 2) =
      ((algebraMap K L a + algebraMap K L b * (v 2 / v 1)) / v 1) * v 0
    field_simp
    linear_combination -hq
  · change algebraMap K L a + algebraMap K L b * (v 2 / v 1) =
      ((algebraMap K L a + algebraMap K L b * (v 2 / v 1)) / v 1) * v 1
    field_simp
  · change (v 2 / v 1) * (algebraMap K L a + algebraMap K L b * (v 2 / v 1)) =
      ((algebraMap K L a + algebraMap K L b * (v 2 / v 1)) / v 1) * v 2
    field_simp

/-- If a transcendental chart parameter gives a common quadratic zero,
then every member of the family vanishes along the whole parametrization. -/
theorem quadraticAlong_eq_zero_of_common_conic_point
    (Q : I → Fin 3 → Fin 3 → K) (a b c d e : K) {v : Fin 3 → L}
    (hy : v 1 ≠ 0) (ht : Transcendental K (v 2 / v 1))
    (hq : v 0 * (algebraMap K L a * v 1 + algebraMap K L b * v 2) +
      algebraMap K L c * v 1 ^ 2 + algebraMap K L d * v 1 * v 2 +
      algebraMap K L e * v 2 ^ 2 = 0)
    (hQ : ∀ i, quadraticValue (Q i) v = 0) :
    ∀ i, quadraticAlong (Q i) (conicPolynomialPoint a b c d e) = 0 := by
  intro i
  apply polynomial_eq_zero_of_transcendental ht
  rw [quadraticAlong_aeval]
  simp_rw [conicPolynomialPoint_aeval]
  rw [conicPoint_eq_scale a b c d e hy hq, quadraticValue_scale, hQ, mul_zero]

/-- A common zero on a rational conic descends to the coefficient field
when the chart parameter is transcendental. -/
theorem common_conic_zero_of_transcendental
    (Q : I → Fin 3 → Fin 3 → K) (a b c d e : K) (hab : a ≠ 0 ∨ b ≠ 0)
    {v : Fin 3 → L} (hy : v 1 ≠ 0) (ht : Transcendental K (v 2 / v 1))
    (hq : v 0 * (algebraMap K L a * v 1 + algebraMap K L b * v 2) +
      algebraMap K L c * v 1 ^ 2 + algebraMap K L d * v 1 * v 2 +
      algebraMap K L e * v 2 ^ 2 = 0)
    (hQ : ∀ i, quadraticValue (Q i) v = 0) :
    ∃ p : Fin 3 → K, p ≠ 0 ∧ ∀ i, quadraticValue (Q i) p = 0 := by
  obtain ⟨t, htne⟩ := exists_nonzero_conicPoint a b c d e hab
  refine ⟨conicPoint a b c d e t, ?_, fun i ↦ ?_⟩
  · intro hp
    exact htne (congrFun hp 1)
  · have hi := quadraticAlong_eq_zero_of_common_conic_point Q a b c d e hy ht hq hQ i
    have he := congrArg (fun p : K[X] ↦ p.eval t) hi
    rw [quadraticAlong_eval] at he
    simpa only [conicPolynomialPoint_eval, eval_zero] using he

/-- The same descent for an algebraic chart parameter uses actual
relative algebraic closure, while keeping its nonzero denominator. -/
theorem common_conic_zero_of_relatively_closed
    (hclosed : ∀ x : L, IsAlgebraic K x → ∃ a : K, algebraMap K L a = x)
    (Q : I → Fin 3 → Fin 3 → K) (a b c d e : K) (hab : a ≠ 0 ∨ b ≠ 0)
    {v : Fin 3 → L} (hy : v 1 ≠ 0)
    (hden : algebraMap K L a * v 1 + algebraMap K L b * v 2 ≠ 0)
    (hq : v 0 * (algebraMap K L a * v 1 + algebraMap K L b * v 2) +
      algebraMap K L c * v 1 ^ 2 + algebraMap K L d * v 1 * v 2 +
      algebraMap K L e * v 2 ^ 2 = 0)
    (hQ : ∀ i, quadraticValue (Q i) v = 0) :
    ∃ p : Fin 3 → K, p ≠ 0 ∧ ∀ i, quadraticValue (Q i) p = 0 := by
  classical
  by_cases ht : IsAlgebraic K (v 2 / v 1)
  · obtain ⟨t, hte⟩ := hclosed _ ht
    refine ⟨conicPoint a b c d e t, ?_, fun i ↦ ?_⟩
    · intro hp
      have hz := congrFun hp 1
      have hzero : algebraMap K L a + algebraMap K L b * (v 2 / v 1) = 0 := by
        have hz' := congrArg (algebraMap K L) hz
        simpa [conicPoint, map_add, map_mul, hte] using hz'
      apply hden
      field_simp at hzero
      linear_combination hzero
    · apply (algebraMap K L).injective
      rw [map_zero, ← quadraticValue_algebraMap]
      have he : (fun j ↦ algebraMap K L (conicPoint a b c d e t j)) =
          conicPoint (algebraMap K L a) (algebraMap K L b)
            (algebraMap K L c) (algebraMap K L d) (algebraMap K L e) (v 2 / v 1) := by
        funext j
        fin_cases j <;> simp [conicPoint, map_add, map_mul, map_neg, map_pow, hte]
      rw [he, conicPoint_eq_scale a b c d e hy hq, quadraticValue_scale, hQ, mul_zero]
  · exact common_conic_zero_of_transcendental Q a b c d e hab hy ht hq hQ

/-- Source field specialization: all common quadratic equations on this
regular conic chart have a nonzero real algebraic solution. -/
theorem realAlgebraic_common_conic_zero
    (Q : I → Fin 3 → Fin 3 → RealAlgebraic) (a b c d e : RealAlgebraic)
    (hab : a ≠ 0 ∨ b ≠ 0) {v : Fin 3 → ℝ} (hy : v 1 ≠ 0)
    (hden : (a : ℝ) * v 1 + (b : ℝ) * v 2 ≠ 0)
    (hq : v 0 * ((a : ℝ) * v 1 + (b : ℝ) * v 2) +
      (c : ℝ) * v 1 ^ 2 + (d : ℝ) * v 1 * v 2 + (e : ℝ) * v 2 ^ 2 = 0)
    (hQ : ∀ i, quadraticValue (Q i) v = 0) :
    ∃ p : Fin 3 → RealAlgebraic, p ≠ 0 ∧ ∀ i, quadraticValue (Q i) p = 0 :=
  common_conic_zero_of_relatively_closed
    (fun _ ↦ realAlgebraic_range_of_isAlgebraic) Q a b c d e hab hy hden hq hQ

end

end AdditiveDichotomyRebuild.NativeAlgebraicMonomialDescentConic
