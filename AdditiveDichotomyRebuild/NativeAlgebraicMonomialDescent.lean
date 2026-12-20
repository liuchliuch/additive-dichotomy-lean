import AdditiveDichotomyRebuild.NativeAlgebraicMonomialDescentDependent
import AdditiveDichotomyRebuild.NativeAlgebraicMonomialDescentIndependent

/-! # Nonzero real-algebraic points of ternary homogeneous quadratic systems

Any family of ternary homogeneous quadratics with real algebraic
coefficients and a common nonzero real point has a common nonzero real
algebraic point.  Linearly dependent coordinates reduce to binary
quadratics.  For independent coordinates, a nontrivial member of the
family is regular at the point, has a regular algebraic isotropic point,
and supplies a polynomial conic parametrization.  The specialization
argument preserves a nonzero coordinate.  No general real-closed-field
transfer theorem or additional descent axiom is used.
-/

namespace AdditiveDichotomyRebuild.NativeAlgebraicMonomialDescent

open NativeAlgebraicMonomialPolynomialSystem
open NativeAlgebraicMonomialDescentConic
open NativeAlgebraicMonomialDescentCurve
open NativeAlgebraicMonomialDescentDependent
open NativeAlgebraicMonomialDescentIndependent
open scoped BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000

variable {K L I : Type*} [Field K] [Field L] [Algebra K L]

theorem symmetric_sum_eq_twice_value (A : Fin 3 → Fin 3 → K) (u : Fin 3 → K) :
    (∑ i, ∑ j, (A i j + A j i) * u i * u j) = 2 * quadraticValue A u := by
  simp [quadraticValue, Fin.sum_univ_succ]
  ring

theorem polarValue_coordinate_direction (A : Fin 3 → Fin 3 → K)
    (v : Fin 3 → L) (k : Fin 3) :
    polarValue A v (fun j ↦ algebraMap K L ((Pi.single k 1 : Fin 3 → K) j)) =
      ∑ i, algebraMap K L (A i k + A k i) * v i := by
  fin_cases k <;> simp [polarValue, Fin.sum_univ_succ, map_add] <;> ring

/-- With independent coordinates, every nonzero homogeneous quadratic
has a regular direction at the point. -/
theorem exists_regular_direction_of_nonzero_quadratic [CharZero K]
    (A : Fin 3 → Fin 3 → K) {v : Fin 3 → L} (hli : LinearIndependent K v)
    (u : Fin 3 → K) (hu : quadraticValue A u ≠ 0) :
    ∃ w : Fin 3 → L, polarValue A v w ≠ 0 := by
  have hex : ∃ k : Fin 3, (fun i ↦ A i k + A k i) ≠ 0 := by
    by_contra hh
    have hz : ∀ k : Fin 3, (fun i ↦ A i k + A k i) = 0 := by
      simpa only [not_exists, not_not] using hh
    have hsum : (∑ i, ∑ j, (A i j + A j i) * u i * u j) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      apply Finset.sum_eq_zero
      intro j hj
      have hij := congrFun (hz j) i
      simp only [Pi.zero_apply] at hij
      rw [hij, zero_mul, zero_mul]
    have ht : (2 : K) * quadraticValue A u = 0 :=
      (symmetric_sum_eq_twice_value A u).symm.trans hsum
    exact hu ((mul_eq_zero.mp ht).resolve_left (by norm_num))
  obtain ⟨k, hk⟩ := hex
  refine ⟨fun j ↦ algebraMap K L ((Pi.single k 1 : Fin 3 → K) j), ?_⟩
  rw [polarValue_coordinate_direction]
  exact linearIndependent_combination_ne_zero hli hk

/-- A family of homogeneous ternary quadratics over the actual field of
real algebraic numbers descends from any common nonzero real point. -/
theorem realAlgebraic_ternary_common_zero
    (Q : I → Fin 3 → Fin 3 → RealAlgebraic) {v : Fin 3 → ℝ}
    (hv : v ≠ 0) (hQ : ∀ i, quadraticValue (Q i) v = 0) :
    ∃ z : Fin 3 → RealAlgebraic, z ≠ 0 ∧ ∀ i, quadraticValue (Q i) z = 0 := by
  by_cases hli : LinearIndependent RealAlgebraic v
  · by_cases htrivial : ∀ i (u : Fin 3 → RealAlgebraic), quadraticValue (Q i) u = 0
    · refine ⟨Pi.single 0 1, ?_, fun i ↦ htrivial i _⟩
      intro hh
      have hh' := congrFun hh 0
      simp at hh'
    · push Not at htrivial
      obtain ⟨i, u, hu⟩ := htrivial
      obtain ⟨w, hw⟩ := exists_regular_direction_of_nonzero_quadratic (Q i) hli u hu
      exact realAlgebraic_common_zero_of_real_regular_point Q (Q i) hli (hQ i) w hw hQ
  · exact realAlgebraic_ternary_common_zero_of_not_linearIndependent Q hv hli hQ

end

end AdditiveDichotomyRebuild.NativeAlgebraicMonomialDescent
