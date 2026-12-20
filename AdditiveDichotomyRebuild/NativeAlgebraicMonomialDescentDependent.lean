import AdditiveDichotomyRebuild.NativeAlgebraicMonomialDescentConic

/-! # Descent when the three real coordinates are algebraically dependent

Here dependence means linear dependence over the real algebraic numbers.
An explicit nonzero linear relation expresses the point on a plane with
an algebraic basis.  Restricting the whole quadratic family to that plane
gives binary homogeneous quadratics, to which binary descent applies.
The two free coordinates ensure that the descended point is nonzero.
-/

namespace AdditiveDichotomyRebuild.NativeAlgebraicMonomialDescentDependent

open NativeAlgebraicMonomialPolynomialSystem
open NativeAlgebraicMonomialDescentBinary
open NativeAlgebraicMonomialDescentConic
open scoped BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000

variable {K L I : Type*} [Field K] [Field L] [Algebra K L]

/-- The mixed coefficient of the restriction to a two-dimensional plane. -/
def quadraticPolar (A : Fin 3 → Fin 3 → K) (u v : Fin 3 → K) : K :=
  ∑ i, ∑ j, A i j * (u i * v j + v i * u j)

theorem quadraticValue_plane (A : Fin 3 → Fin 3 → K) (u v : Fin 3 → K) (x y : L) :
    quadraticValue A (fun i ↦ algebraMap K L (u i) * x + algebraMap K L (v i) * y) =
      algebraMap K L (quadraticValue A u) * x ^ 2 +
      algebraMap K L (quadraticPolar A u v) * x * y +
      algebraMap K L (quadraticValue A v) * y ^ 2 := by
  simp [quadraticValue, quadraticPolar, Fin.sum_univ_succ,
    map_add, map_mul]
  ring

/-- Descent along an algebraic plane with two displayed free coordinates. -/
theorem ternary_common_zero_on_plane
    (hclosed : ∀ x : L, IsAlgebraic K x → ∃ a : K, algebraMap K L a = x)
    (Q : I → Fin 3 → Fin 3 → K) (u w : Fin 3 → K)
    (ku kw : Fin 3) (hu : u ku = 1 ∧ w ku = 0) (hw : u kw = 0 ∧ w kw = 1)
    {v : Fin 3 → L} (hv : v ≠ 0) (x y : L)
    (hrep : v = fun i ↦ algebraMap K L (u i) * x + algebraMap K L (w i) * y)
    (hQ : ∀ i, quadraticValue (Q i) v = 0) :
    ∃ p : Fin 3 → K, p ≠ 0 ∧ ∀ i, quadraticValue (Q i) p = 0 := by
  have hxy : x ≠ 0 ∨ y ≠ 0 := by
    by_contra hh
    simp only [not_or, not_not] at hh
    apply hv
    funext i
    simp [hrep, hh.1, hh.2]
  have hbinary : ∀ i, algebraMap K L (quadraticValue (Q i) u) * x ^ 2 +
      algebraMap K L (quadraticPolar (Q i) u w) * x * y +
      algebraMap K L (quadraticValue (Q i) w) * y ^ 2 = 0 := by
    intro i
    rw [← quadraticValue_plane, ← hrep]
    exact hQ i
  obtain ⟨s, t, hst, he⟩ := binary_common_zero_of_relatively_closed hclosed
    (fun i ↦ quadraticValue (Q i) u) (fun i ↦ quadraticPolar (Q i) u w)
    (fun i ↦ quadraticValue (Q i) w) hxy hbinary
  refine ⟨fun i ↦ u i * s + w i * t, ?_, fun i ↦ ?_⟩
  · intro hp
    have hs : s = 0 := by simpa [hu] using congrFun hp ku
    have ht : t = 0 := by simpa [hw] using congrFun hp kw
    exact hst.elim (fun h ↦ h hs) (fun h ↦ h ht)
  · simpa only [Algebra.algebraMap_self, RingHom.id_apply] using
      (quadraticValue_plane (Q i) u w s t).trans (he i)

/-- A displayed nonzero algebraic linear relation suffices for descent
of an arbitrary family of ternary homogeneous quadratic equations. -/
theorem ternary_common_zero_of_relation
    (hclosed : ∀ x : L, IsAlgebraic K x → ∃ a : K, algebraMap K L a = x)
    (Q : I → Fin 3 → Fin 3 → K) {v : Fin 3 → L} (hv : v ≠ 0)
    (r : Fin 3 → K) (hr : r ≠ 0)
    (hrel : ∑ i, algebraMap K L (r i) * v i = 0)
    (hQ : ∀ i, quadraticValue (Q i) v = 0) :
    ∃ p : Fin 3 → K, p ≠ 0 ∧ ∀ i, quadraticValue (Q i) p = 0 := by
  have hrel' : algebraMap K L (r 0) * v 0 + algebraMap K L (r 1) * v 1 +
      algebraMap K L (r 2) * v 2 = 0 := by
    simpa [Fin.sum_univ_succ, add_assoc] using hrel
  by_cases hr0 : r 0 = 0
  · by_cases hr1 : r 1 = 0
    · have hr2 : r 2 ≠ 0 := by
        intro hh
        apply hr
        funext i
        fin_cases i <;> simp [hr0, hr1, hh]
      have hm2 : algebraMap K L (r 2) ≠ 0 := by simpa using hr2
      refine ternary_common_zero_on_plane hclosed Q
        ![1, 0, -(r 0 / r 2)] ![0, 1, -(r 1 / r 2)] 0 1
        (by simp) (by simp) hv (v 0) (v 1) ?_ hQ
      funext i
      fin_cases i
      · simp
      · simp
      · change v 2 = algebraMap K L (-(r 0 / r 2)) * v 0 +
          algebraMap K L (-(r 1 / r 2)) * v 1
        simp only [map_neg, map_div₀]
        field_simp
        linear_combination hrel'
    · have hm1 : algebraMap K L (r 1) ≠ 0 := by simpa using hr1
      refine ternary_common_zero_on_plane hclosed Q
        ![1, -(r 0 / r 1), 0] ![0, -(r 2 / r 1), 1] 0 2
        (by simp) (by simp) hv (v 0) (v 2) ?_ hQ
      funext i
      fin_cases i
      · simp
      · change v 1 = algebraMap K L (-(r 0 / r 1)) * v 0 +
          algebraMap K L (-(r 2 / r 1)) * v 2
        simp only [map_neg, map_div₀]
        field_simp
        linear_combination hrel'
      · simp
  · have hm0 : algebraMap K L (r 0) ≠ 0 := by simpa using hr0
    refine ternary_common_zero_on_plane hclosed Q
      ![-(r 1 / r 0), 1, 0] ![-(r 2 / r 0), 0, 1] 1 2
      (by simp) (by simp) hv (v 1) (v 2) ?_ hQ
    funext i
    fin_cases i
    · change v 0 = algebraMap K L (-(r 1 / r 0)) * v 1 +
        algebraMap K L (-(r 2 / r 0)) * v 2
      simp only [map_neg, map_div₀]
      field_simp
      linear_combination hrel'
    · simp
    · simp

/-- Full linearly dependent coordinate branch, over an arbitrary
relatively algebraically closed coefficient field. -/
theorem ternary_common_zero_of_not_linearIndependent
    (hclosed : ∀ x : L, IsAlgebraic K x → ∃ a : K, algebraMap K L a = x)
    (Q : I → Fin 3 → Fin 3 → K) {v : Fin 3 → L} (hv : v ≠ 0)
    (hli : ¬LinearIndependent K v) (hQ : ∀ i, quadraticValue (Q i) v = 0) :
    ∃ p : Fin 3 → K, p ≠ 0 ∧ ∀ i, quadraticValue (Q i) p = 0 := by
  obtain ⟨r, hrel, k, hk⟩ := Fintype.not_linearIndependent_iff.mp hli
  refine ternary_common_zero_of_relation hclosed Q hv r ?_ ?_ hQ
  · intro hr
    exact hk (congrFun hr k)
  · simpa only [Algebra.smul_def] using hrel

/-- Actual descent for all common monomial-axis quadratics in the branch
where the three real coordinates are linearly dependent over the real
algebraic numbers. -/
theorem realAlgebraic_ternary_common_zero_of_not_linearIndependent
    (Q : I → Fin 3 → Fin 3 → RealAlgebraic) {v : Fin 3 → ℝ} (hv : v ≠ 0)
    (hli : ¬LinearIndependent RealAlgebraic v) (hQ : ∀ i, quadraticValue (Q i) v = 0) :
    ∃ p : Fin 3 → RealAlgebraic, p ≠ 0 ∧ ∀ i, quadraticValue (Q i) p = 0 :=
  ternary_common_zero_of_not_linearIndependent
    (fun _ ↦ realAlgebraic_range_of_isAlgebraic) Q hv hli hQ

end

end AdditiveDichotomyRebuild.NativeAlgebraicMonomialDescentDependent
