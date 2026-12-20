import AdditiveDichotomyRebuild.NativeAlgebraicMonomialDescentConic
import Mathlib.Algebra.Polynomial.Roots

/-! # Descent along polynomial curves and projection from an isotropic point

The common zeros of any family of polynomial equations descend along a
polynomial curve over the real algebraic numbers, with a displayed
nonvanishing coordinate preserved.  The application constructs the
curve by projecting a conic from a regular isotropic algebraic point.
-/

namespace AdditiveDichotomyRebuild.NativeAlgebraicMonomialDescentCurve

open Polynomial
open NativeAlgebraicMonomialPolynomialSystem
open NativeAlgebraicMonomialDescentBinary
open NativeAlgebraicMonomialDescentConic
open scoped BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000

variable {K L I : Type*} [Field K] [Field L] [Algebra K L]

theorem exists_polynomial_eval_ne_zero [Infinite K] {p : K[X]} (hp : p ≠ 0) :
    ∃ t : K, p.eval t ≠ 0 := by
  by_contra hh
  apply hp
  apply Polynomial.funext
  simp only [not_exists, not_not] at hh
  simpa using hh

/-- Relative algebraic closure specializes common equations while
preserving a polynomial inequation. -/
theorem univariate_common_root_avoiding_zero [Infinite K]
    (hclosed : ∀ x : L, IsAlgebraic K x → ∃ a : K, algebraMap K L a = x)
    (P : I → K[X]) (f : K[X]) {t : L}
    (ht : ∀ i, aeval t (P i) = 0) (hf : aeval t f ≠ 0) :
    ∃ s : K, (∀ i, (P i).eval s = 0) ∧ f.eval s ≠ 0 := by
  by_cases ha : IsAlgebraic K t
  · obtain ⟨s, rfl⟩ := hclosed t ha
    refine ⟨s, fun i ↦ ?_, ?_⟩
    · apply (algebraMap K L).injective
      simpa only [map_zero, aeval_algebraMap_apply_eq_algebraMap_eval] using ht i
    · intro hh
      apply hf
      rw [aeval_algebraMap_apply_eq_algebraMap_eval, hh, map_zero]
  · have hfn : f ≠ 0 := by
      intro hh
      apply hf
      simp [hh]
    obtain ⟨s, hs⟩ := exists_polynomial_eval_ne_zero hfn
    refine ⟨s, fun i ↦ ?_, hs⟩
    rw [polynomial_eq_zero_of_transcendental ha (ht i), eval_zero]

/-- A nonzero common quadratic zero obtained on an algebraic polynomial
curve descends to a nonzero point over the coefficient field. -/
theorem quadratic_common_zero_on_polynomial_curve [Infinite K]
    (hclosed : ∀ x : L, IsAlgebraic K x → ∃ a : K, algebraMap K L a = x)
    (Q : I → Fin 3 → Fin 3 → K) (p : Fin 3 → K[X]) {t : L}
    (hp : (fun j ↦ aeval t (p j)) ≠ 0)
    (hQ : ∀ i, quadraticValue (Q i) (fun j ↦ aeval t (p j)) = 0) :
    ∃ z : Fin 3 → K, z ≠ 0 ∧ ∀ i, quadraticValue (Q i) z = 0 := by
  have hex : ∃ j, aeval t (p j) ≠ 0 := by
    by_contra hh
    apply hp
    funext j
    simpa using (not_exists.mp hh j)
  obtain ⟨j, hj⟩ := hex
  obtain ⟨s, hs, hsn⟩ := univariate_common_root_avoiding_zero hclosed
    (fun i ↦ quadraticAlong (Q i) p) (p j)
    (fun i ↦ (quadraticAlong_aeval (Q i) p t).trans (hQ i)) hj
  refine ⟨fun j ↦ (p j).eval s, ?_, fun i ↦ ?_⟩
  · intro hz
    exact hsn (congrFun hz j)
  · exact (quadraticAlong_eval (Q i) p s).symm.trans (hs i)

/-- The polar form over an arbitrary ambient extension. -/
def polarValue (A : Fin 3 → Fin 3 → K) (v w : Fin 3 → L) : L :=
  ∑ i, ∑ j, algebraMap K L (A i j) * (v i * w j + w i * v j)

theorem polarValue_self (A : Fin 3 → Fin 3 → K) (v : Fin 3 → L) :
    polarValue A v v = 2 * quadraticValue A v := by
  simp only [polarValue, quadraticValue, Fin.sum_univ_succ]
  ring

theorem quadraticValue_linearCombination (A : Fin 3 → Fin 3 → K)
    (v w : Fin 3 → L) (x y : L) :
    quadraticValue A (fun j ↦ x * v j + y * w j) =
      x ^ 2 * quadraticValue A v + x * y * polarValue A v w +
        y ^ 2 * quadraticValue A w := by
  simp only [quadraticValue, polarValue, Fin.sum_univ_succ]
  ring

theorem polarValue_linearCombination (A : Fin 3 → Fin 3 → K)
    (p v w : Fin 3 → L) (x y : L) :
    polarValue A p (fun j ↦ x * v j + y * w j) =
      x * polarValue A p v + y * polarValue A p w := by
  simp only [polarValue, Fin.sum_univ_succ]
  ring

/-- The line in the coordinate plane from which the conic is projected. -/
def linePolynomial (u w : Fin 3 → K) (j : Fin 3) : K[X] :=
  C (u j) + X * C (w j)

def polarAlong (A : Fin 3 → Fin 3 → K) (p : Fin 3 → K)
    (s : Fin 3 → K[X]) : K[X] :=
  ∑ i, ∑ j, C (A i j) * (C (p i) * s j + s i * C (p j))

/-- Polynomial projection from an isotropic point. -/
def projectionPolynomial (A : Fin 3 → Fin 3 → K) (p u w : Fin 3 → K)
    (j : Fin 3) : K[X] :=
  quadraticAlong A (linePolynomial u w) * C (p j) -
    polarAlong A p (linePolynomial u w) * linePolynomial u w j

theorem projectionPolynomial_aeval (A : Fin 3 → Fin 3 → K)
    (p u w : Fin 3 → K) (t : L) (j : Fin 3) :
    let s := fun i ↦ algebraMap K L (u i) + t * algebraMap K L (w i)
    aeval t (projectionPolynomial A p u w j) =
      quadraticValue A s * algebraMap K L (p j) -
        polarValue A (fun i ↦ algebraMap K L (p i)) s * s j := by
  simp [projectionPolynomial, quadraticAlong_aeval, linePolynomial,
    polarAlong, polarValue]
  simp_rw [mul_comm t]

/-- Projection is a scalar multiple of the original isotropic point.
This identity performs the change of coordinates explicitly. -/
theorem projection_eq_scale (A : Fin 3 → Fin 3 → K)
    (p u w : Fin 3 → K) {v : Fin 3 → L} (x y z : L) (hy : y ≠ 0)
    (hp : quadraticValue A p = 0)
    (hrep : v = fun j ↦ x * algebraMap K L (p j) +
      y * algebraMap K L (u j) + z * algebraMap K L (w j))
    (hv : quadraticValue A v = 0) :
    let s := fun j ↦ algebraMap K L (u j) + (z / y) * algebraMap K L (w j)
    (fun j ↦ aeval (z / y) (projectionPolynomial A p u w j)) =
      fun j ↦ (-polarValue A (fun i ↦ algebraMap K L (p i)) s / y) * v j := by
  let pL : Fin 3 → L := fun j ↦ algebraMap K L (p j)
  let s : Fin 3 → L := fun j ↦ algebraMap K L (u j) + (z / y) * algebraMap K L (w j)
  have hrep' : v = fun j ↦ x * pL j + y * s j := by
    rw [hrep]
    funext j
    dsimp [pL, s]
    field_simp
    ring
  have hpL : quadraticValue A pL = 0 := by
    rw [quadraticValue_algebraMap, hp, map_zero]
  have hzero : x * polarValue A pL s + y * quadraticValue A s = 0 := by
    have hv' := hv
    rw [hrep', quadraticValue_linearCombination, hpL, mul_zero, zero_add] at hv'
    have hh : y * (x * polarValue A pL s + y * quadraticValue A s) = 0 := by
      linear_combination hv'
    exact (mul_eq_zero.mp hh).resolve_left hy
  funext j
  rw [projectionPolynomial_aeval]
  change quadraticValue A s * pL j - polarValue A pL s * s j =
    (-polarValue A pL s / y) * v j
  rw [hrep']
  field_simp
  linear_combination hzero * pL j

/-- The projected common zero is nonzero whenever the original point is
regular in the direction of the algebraic projection center. -/
theorem common_zero_by_projection [Infinite K]
    (hclosed : ∀ x : L, IsAlgebraic K x → ∃ a : K, algebraMap K L a = x)
    (Q : I → Fin 3 → Fin 3 → K) (A : Fin 3 → Fin 3 → K)
    (p u w : Fin 3 → K) {v : Fin 3 → L} (hvn : v ≠ 0)
    (x y z : L) (hy : y ≠ 0) (hp : quadraticValue A p = 0)
    (hrep : v = fun j ↦ x * algebraMap K L (p j) +
      y * algebraMap K L (u j) + z * algebraMap K L (w j))
    (hv : quadraticValue A v = 0)
    (hreg : polarValue A (fun j ↦ algebraMap K L (p j)) v ≠ 0)
    (hQ : ∀ i, quadraticValue (Q i) v = 0) :
    ∃ z : Fin 3 → K, z ≠ 0 ∧ ∀ i, quadraticValue (Q i) z = 0 := by
  let pL : Fin 3 → L := fun j ↦ algebraMap K L (p j)
  let s : Fin 3 → L := fun j ↦ algebraMap K L (u j) + (z / y) * algebraMap K L (w j)
  have hrep' : v = fun j ↦ x * pL j + y * s j := by
    rw [hrep]
    funext j
    dsimp [pL, s]
    field_simp
    ring
  have hpL : quadraticValue A pL = 0 := by
    rw [quadraticValue_algebraMap, hp, map_zero]
  have hB : polarValue A pL s ≠ 0 := by
    intro hh
    apply hreg
    change polarValue A pL v = 0
    rw [hrep', polarValue_linearCombination, polarValue_self, hpL, hh]
    ring
  have hr : -polarValue A pL s / y ≠ 0 := div_ne_zero (neg_ne_zero.mpr hB) hy
  have hproj := projection_eq_scale A p u w x y z hy hp hrep hv
  apply quadratic_common_zero_on_polynomial_curve hclosed Q (projectionPolynomial A p u w)
  · rw [hproj]
    intro hh
    apply hvn
    funext j
    exact (mul_eq_zero.mp (congrFun hh j)).resolve_left hr
  · intro i
    rw [hproj, quadraticValue_scale, hQ, mul_zero]

end

end AdditiveDichotomyRebuild.NativeAlgebraicMonomialDescentCurve
