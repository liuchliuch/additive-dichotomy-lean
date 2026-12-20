import AdditiveDichotomyRebuild.NativeAlgebraicMonomialDescentCurve
import AdditiveDichotomyRebuild.NativeAlgebraicQuadraticRegularPoint

/-! # The linearly independent coordinate branch of quadratic descent

Linear independence over the coefficient field makes every nonzero
algebraic linear functional nonzero at the real point.  In particular,
it supplies the two nonzero denominators needed for projection from any
regular algebraic isotropic point.  The change of coordinates below is
explicit, using the isotropic vector and two coordinate vectors.
-/

namespace AdditiveDichotomyRebuild.NativeAlgebraicMonomialDescentIndependent

open NativeAlgebraicMonomialPolynomialSystem
open NativeAlgebraicMonomialDescentBinary
open NativeAlgebraicMonomialDescentConic
open NativeAlgebraicMonomialDescentCurve
open scoped BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1200000

variable {K L I : Type*} [Field K] [Field L] [Algebra K L]

theorem linearIndependent_combination_ne_zero {v : Fin 3 → L}
    (hli : LinearIndependent K v) {r : Fin 3 → K} (hr : r ≠ 0) :
    ∑ j, algebraMap K L (r j) * v j ≠ 0 := by
  intro hz
  apply hr
  funext j
  exact Fintype.linearIndependent_iff.mp hli r (by simpa [Algebra.smul_def] using hz) j

def polarCoefficients (A : Fin 3 → Fin 3 → K) (p : Fin 3 → K) (j : Fin 3) : K :=
  (∑ i, A i j * p i) + ∑ i, A j i * p i

theorem polarValue_coefficients (A : Fin 3 → Fin 3 → K) (p : Fin 3 → K)
    (v : Fin 3 → L) :
    polarValue A (fun i ↦ algebraMap K L (p i)) v =
      ∑ j, algebraMap K L (polarCoefficients A p j) * v j := by
  simp [polarValue, polarCoefficients, Fin.sum_univ_succ]
  ring

theorem linearIndependent_polar_ne_zero (A : Fin 3 → Fin 3 → K)
    (p w : Fin 3 → K) (hw : polarValue A p w ≠ 0)
    {v : Fin 3 → L} (hli : LinearIndependent K v) :
    polarValue A (fun i ↦ algebraMap K L (p i)) v ≠ 0 := by
  rw [polarValue_coefficients]
  apply linearIndependent_combination_ne_zero hli
  intro hz
  apply hw
  have hh := polarValue_coefficients A p w
  simpa [hz] using hh

theorem linearIndependent_coordinate_difference_ne_zero
    {v : Fin 3 → L} (hli : LinearIndependent K v) (p : Fin 3 → K)
    {i k : Fin 3} (hik : i ≠ k) (hk : p k ≠ 0) :
    v i - (v k / algebraMap K L (p k)) * algebraMap K L (p i) ≠ 0 := by
  intro hh
  let r : Fin 3 → K := Pi.single i (p k) - Pi.single k (p i)
  have hr : r ≠ 0 := by
    intro hz
    have hi := congrFun hz i
    apply hk
    simpa [r, hik] using hi
  apply linearIndependent_combination_ne_zero hli hr
  have hsingle (l : Fin 3) (a : K) :
      (∑ j : Fin 3, algebraMap K L ((Pi.single l a : Fin 3 → K) j) * v j) =
        algebraMap K L a * v l := by
    simp [Pi.single_apply, apply_ite]
  dsimp only [r]
  simp only [Pi.sub_apply, map_sub, sub_mul, Finset.sum_sub_distrib]
  rw [hsingle, hsingle]
  have hmk : algebraMap K L (p k) ≠ 0 := by simpa using hk
  field_simp at hh
  linear_combination hh

/-- Explicit projection coordinates at a regular algebraic isotropic
point give descent of the whole common quadratic family. -/
theorem common_zero_of_regular_algebraic_point [Infinite K]
    (hclosed : ∀ x : L, IsAlgebraic K x → ∃ a : K, algebraMap K L a = x)
    (Q : I → Fin 3 → Fin 3 → K) (A : Fin 3 → Fin 3 → K)
    (p w : Fin 3 → K) (hp : quadraticValue A p = 0) (hw : polarValue A p w ≠ 0)
    {v : Fin 3 → L} (hli : LinearIndependent K v)
    (hv : quadraticValue A v = 0) (hQ : ∀ i, quadraticValue (Q i) v = 0) :
    ∃ z : Fin 3 → K, z ≠ 0 ∧ ∀ i, quadraticValue (Q i) z = 0 := by
  have hvn : v ≠ 0 := by
    intro hz
    exact hli.ne_zero 0 (congrFun hz 0)
  have hpne : p ≠ 0 := by
    intro hz
    apply hw
    simp [hz, polarValue]
  obtain ⟨k, hk⟩ : ∃ k, p k ≠ 0 := by
    by_contra hh
    apply hpne
    funext k
    simpa using (not_exists.mp hh k)
  have hreg := linearIndependent_polar_ne_zero A p w hw hli
  fin_cases k
  · have hm : algebraMap K L (p 0) ≠ 0 := by simpa using hk
    refine common_zero_by_projection hclosed Q A p (Pi.single 1 1) (Pi.single 2 1) hvn
      (v 0 / algebraMap K L (p 0))
      (v 1 - (v 0 / algebraMap K L (p 0)) * algebraMap K L (p 1))
      (v 2 - (v 0 / algebraMap K L (p 0)) * algebraMap K L (p 2))
      (linearIndependent_coordinate_difference_ne_zero hli p (by decide) hk)
      hp ?_ hv hreg hQ
    funext j
    fin_cases j <;> simp
    field_simp
  · have hm : algebraMap K L (p 1) ≠ 0 := by simpa using hk
    refine common_zero_by_projection hclosed Q A p (Pi.single 0 1) (Pi.single 2 1) hvn
      (v 1 / algebraMap K L (p 1))
      (v 0 - (v 1 / algebraMap K L (p 1)) * algebraMap K L (p 0))
      (v 2 - (v 1 / algebraMap K L (p 1)) * algebraMap K L (p 2))
      (linearIndependent_coordinate_difference_ne_zero hli p (by decide) hk)
      hp ?_ hv hreg hQ
    funext j
    fin_cases j <;> simp
    field_simp
  · have hm : algebraMap K L (p 2) ≠ 0 := by simpa using hk
    refine common_zero_by_projection hclosed Q A p (Pi.single 0 1) (Pi.single 1 1) hvn
      (v 2 / algebraMap K L (p 2))
      (v 0 - (v 2 / algebraMap K L (p 2)) * algebraMap K L (p 0))
      (v 1 - (v 2 / algebraMap K L (p 2)) * algebraMap K L (p 1))
      (linearIndependent_coordinate_difference_ne_zero hli p (by decide) hk)
      hp ?_ hv hreg hQ
    funext j
    fin_cases j <;> simp
    field_simp

/-- Actual real algebraic specialization after the regular-point theorem. -/
theorem realAlgebraic_common_zero_of_real_regular_point
    (Q : I → Fin 3 → Fin 3 → RealAlgebraic) (A : Fin 3 → Fin 3 → RealAlgebraic)
    {v : Fin 3 → ℝ} (hli : LinearIndependent RealAlgebraic v)
    (hv : quadraticValue A v = 0) (w : Fin 3 → ℝ) (hw : polarValue A v w ≠ 0)
    (hQ : ∀ i, quadraticValue (Q i) v = 0) :
    ∃ z : Fin 3 → RealAlgebraic, z ≠ 0 ∧ ∀ i, quadraticValue (Q i) z = 0 := by
  obtain ⟨p, q, hp, hq⟩ := NativeAlgebraicQuadraticRegularPoint.regular_algebraic_zero A v w hv hw
  apply common_zero_of_regular_algebraic_point
    (fun _ ↦ realAlgebraic_range_of_isAlgebraic) Q A p q ?_ ?_ hli hv hQ
  · simpa [quadraticValue, NativeAlgebraicQuadraticRegularPoint.value] using hp
  · simpa [polarValue, NativeAlgebraicQuadraticRegularPoint.polar] using hq

end

end AdditiveDichotomyRebuild.NativeAlgebraicMonomialDescentIndependent
