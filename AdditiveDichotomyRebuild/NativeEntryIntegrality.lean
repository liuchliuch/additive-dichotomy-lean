import AdditiveDichotomyRebuild.WeightTraceIsolation
import AdditiveDichotomyRebuild.FiniteOrderScalarArithmetic

/-!
# Algebraic integrality of vacuum-normalized gate entries

If a complex matrix has a positive power equal to the identity, each
root of its characteristic polynomial is a root of unity. The trace,
as the sum of these roots with multiplicity, is integral over `ℤ`.
This argument also applies to the empty index type.

For a number-conserving library with finite projective groups at all
widths, vacuum normalization gives finite linear width groups. A wire
permutation realizes each same-weight entry as a trace on a weight
space. Entries between different weights vanish. Each normalized entry
therefore satisfies a monic polynomial over `ℤ`.
-/

namespace AdditiveDichotomyRebuild.NativeEntryIntegrality

open GateSemantics ProjectiveTower NumberConservingTower WeightTraceIsolation

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ## Actual finite-order operators have integral traces -/

/-- Finite sums retain multiplicity. In particular the empty sum is zero,
so a zero-dimensional representation needs no nontriviality assumption. -/
theorem isIntegral_multiset_sum (s : Multiset ℂ) :
    (∀ z ∈ s, IsIntegral ℤ z) → IsIntegral ℤ s.sum := by
  refine Multiset.induction_on s ?_ ?_
  · intro _
    simpa using (isIntegral_zero : IsIntegral ℤ (0 : ℂ))
  · intro z t ih h
    rw [Multiset.sum_cons]
    exact (h z (by simp)).add (ih (fun w hw => h w (by simp [hw])))

section Endomorphism

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- A root of the actual characteristic polynomial supplies a nonzero
eigenvector. Applying the actual power relation to that vector forces the
root to have finite multiplicative order. No root-of-unity premise occurs. -/
theorem charpoly_root_pow_eq_one {T : Module.End ℂ V} {m : ℕ}
    (hT : T ^ m = 1) {z : ℂ} (hz : (LinearMap.charpoly T).IsRoot z) :
    z ^ m = 1 := by
  have heig : T.HasEigenvalue z :=
    (Module.End.hasEigenvalue_iff_isRoot_charpoly T z).mpr hz
  obtain ⟨v, hv⟩ := heig.exists_hasEigenvector
  have hvne : v ≠ 0 := (Module.End.hasEigenvector_iff.mp hv).2
  exact FiniteOrderScalarArithmetic.pow_eq_one_of_end_pow_eq_one_of_eigenvector
    hT hvne hv.apply_eq_smul

/-- The monic integral polynomial is literally `X ^ m - 1` over `ℤ`.
Positivity excludes the vacuous exponent zero. -/
theorem charpoly_root_isIntegral {T : Module.End ℂ V} {m : ℕ}
    (hm : 0 < m) (hT : T ^ m = 1) {z : ℂ}
    (hz : (LinearMap.charpoly T).IsRoot z) : IsIntegral ℤ z := by
  exact FiniteOrderScalarArithmetic.isIntegral_of_pow_eq_one hm
    (charpoly_root_pow_eq_one hT hz)

/-- The fundamental theorem of algebra and the characteristic-polynomial
trace identity give a sum of integral roots WITH algebraic multiplicity.
No diagonalization and no chosen eigenbasis are needed. -/
theorem isIntegral_end_trace_of_pow_eq_one {T : Module.End ℂ V} {m : ℕ}
    (hm : 0 < m) (hT : T ^ m = 1) :
    IsIntegral ℤ (LinearMap.trace ℂ V T) := by
  rw [Module.End.trace_eq_sum_roots_charpoly_of_splits
    (f := T) (IsAlgClosed.splits (LinearMap.charpoly T))]
  apply isIntegral_multiset_sum
  intro z hz
  exact charpoly_root_isIntegral hm hT (Polynomial.isRoot_of_mem_roots hz)

end Endomorphism

/-- Matrix-to-endomorphism conversion preserves both the power and the
trace. The matrix is not replaced by an assumed character or abstract model. -/
theorem isIntegral_matrix_trace_of_pow_eq_one {ι : Type*}
    [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ} {m : ℕ}
    (hm : 0 < m) (hA : A ^ m = 1) : IsIntegral ℤ (Matrix.trace A) := by
  have hT : (Matrix.toLin' A) ^ m = 1 := by
    rw [← Matrix.toLin'_pow, hA]
    exact Matrix.toLin'_one
  simpa only [Matrix.trace_toLin'_eq] using
    (isIntegral_end_trace_of_pow_eq_one hm hT)

/-- Existential finite order has the same conclusion. The positive
exponent must come from the actual matrix, not only its projective class. -/
theorem isIntegral_matrix_trace_of_exists_pos_pow_eq_one {ι : Type*}
    [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}
    (hA : ∃ m : ℕ, 0 < m ∧ A ^ m = 1) : IsIntegral ℤ (Matrix.trace A) := by
  obtain ⟨m, hm, hpow⟩ := hA
  exact isIntegral_matrix_trace_of_pow_eq_one hm hpow

/-- An explicit check of the empty-sector case: the trace is zero even
without a finite-order hypothesis. -/
theorem isIntegral_matrix_trace_of_isEmpty {ι : Type*}
    [Fintype ι] [IsEmpty ι] (A : Matrix ι ι ℂ) :
    IsIntegral ℤ (Matrix.trace A) := by
  rw [Matrix.trace_eq_zero_of_isEmpty]
  exact isIntegral_zero

/-! ## Traces of the literal normalized weight-sector representation -/

/-- Ordinary finiteness and the sector power relation are derived from
number conservation and projective finiteness at this actual width. -/
theorem normalized_sector_trace_isIntegral {G : GateLibrary}
    (h : LibraryConservesNumber G) (n s : ℕ)
    (hfinite : Finite (projectiveWidthGroup G n))
    (u : AmbientGroup n) (hu : u ∈ widthGroup (vacuumNormalizedLibrary G h) n) :
    IsIntegral ℤ (Matrix.trace (sectorRestriction s (u : QubitMatrix n))) := by
  classical
  exact isIntegral_matrix_trace_of_exists_pos_pow_eq_one
    (normalized_sectorRestriction_exists_pos_pow_eq_one h n s hfinite u hu)

/-! ## Every normalized native matrix entry is integral over ℤ -/

/-- Equal-weight native entries are the exact traces furnished by the
explicit subdivided-wire construction. Its finite-order hypothesis has
already been proved from the actual width group and sector representation. -/
theorem normalized_native_entry_isIntegral_of_same_weight {G : GateLibrary}
    (h : LibraryConservesNumber G) (hfinite : AllWidthsProjectivelyFinite G)
    (a : Fin G.size) {s : ℕ} (x y : Bits (G.arity a))
    (hx : weight x = s) (hy : weight y = s) :
    IsIntegral ℤ ((vacuumNormalizedLibrary G h).matrix a y x) := by
  classical
  obtain ⟨m, hm, hpow, htrace⟩ :=
    normalized_entry_is_finite_order_trace h hfinite a x y hx hy
  rw [← htrace]
  exact isIntegral_matrix_trace_of_pow_eq_one hm hpow

/-- First arithmetic conclusion of `tensor:conservation-number`, with
exactly the source's conservation and all-width projective-finiteness
hypotheses. Zero entries, the vacuum, arity zero, and empty libraries are
included. In particular this is NOT an integrality claim for the unnormalized
entries, whose removed vacuum phases need not be algebraic integers. -/
theorem normalized_native_entry_isIntegral {G : GateLibrary}
    (h : LibraryConservesNumber G) (hfinite : AllWidthsProjectivelyFinite G)
    (a : Fin G.size) (y x : Bits (G.arity a)) :
    IsIntegral ℤ ((vacuumNormalizedLibrary G h).matrix a y x) := by
  by_cases hxy : weight x = weight y
  · exact normalized_native_entry_isIntegral_of_same_weight
      h hfinite a x y rfl hxy.symm
  · have hzero : (vacuumNormalizedLibrary G h).matrix a y x = 0 :=
      library_preservesWeight (vacuumNormalizedLibrary_conservesNumber h) a y x
        (Ne.symm hxy)
    rw [hzero]
    exact isIntegral_zero

/-- The explicit monic integer-polynomial witness promised by integrality.
This packaging makes the distinction from a polynomial over `ℚ` visible. -/
theorem normalized_native_entry_has_monic_int_polynomial {G : GateLibrary}
    (h : LibraryConservesNumber G) (hfinite : AllWidthsProjectivelyFinite G)
    (a : Fin G.size) (y x : Bits (G.arity a)) :
    ∃ p : Polynomial ℤ, p.Monic ∧
      p.eval₂ (algebraMap ℤ ℂ) ((vacuumNormalizedLibrary G h).matrix a y x) = 0 := by
  exact normalized_native_entry_isIntegral h hfinite a y x

end

end AdditiveDichotomyRebuild.NativeEntryIntegrality
