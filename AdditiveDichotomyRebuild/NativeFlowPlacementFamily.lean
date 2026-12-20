import AdditiveDichotomyRebuild.NativeFlowPlacementFamilyTransport
import AdditiveDichotomyRebuild.AbelianPlacementFamily
import AdditiveDichotomyRebuild.SkewHermitianLieDecomposition

/-! The complete native Hermitian flow family is closed under literal
placement and native conjugation. Projective infinitude outside the common
monomial class forces a nonzero perfect derived ideal of actual matrices. -/
namespace AdditiveDichotomyRebuild.NativeFlowPlacementFamily

open GateSemantics ProjectiveTower NativeCompactFlowWitness
open NativeInversePlacement AbelianPlacementFamily
open scoped Matrix.Norms.L2Operator
attribute [local instance] LieRing.ofAssociativeRing
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- All traceless Hermitian Hamiltonians whose entire real flow belongs to
the scalar-saturated closure of original native words at this width. -/
def flowFamily (G : GateLibrary) (n : ℕ) : Set (QubitMatrix n) :=
  {A | A.conjTranspose = A ∧ Matrix.trace A = 0 ∧
    ∀ t : ℝ, NormedSpace.exp (t • (Complex.I • A)) ∈ scalarSaturatedNativeMatrixMonoid G n}

theorem flowFamily_hermitian {G : GateLibrary} {n : ℕ} {A : QubitMatrix n}
    (hA : A ∈ flowFamily G n) : A.conjTranspose = A := hA.1

theorem flowFamily_trace {G : GateLibrary} {n : ℕ} {A : QubitMatrix n}
    (hA : A ∈ flowFamily G n) : Matrix.trace A = 0 := hA.2.1

theorem flowFamily_place {G : GateLibrary} {k n : ℕ} (p : Placement k n)
    {A : QubitMatrix k} (hA : A ∈ flowFamily G k) : place p A ∈ flowFamily G n := by
  refine ⟨?_, ?_, ?_⟩
  · rw [place_conjTranspose, hA.1]
  · rw [trace_place, hA.2.1, mul_zero]
  · intro t
    have h := place_mem_matrixMonoid p (hA.2.2 t)
    rwa [place_exp, place_real_smul, place_smul] at h

theorem flowFamily_native_conjugate {G : GateLibrary} {n : ℕ}
    (a : GateApplication G n) {A : QubitMatrix n} (hA : A ∈ flowFamily G n) :
    a.matrix * A * a.matrix.conjTranspose ∈ flowFamily G n := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hA.1,
      Matrix.mul_assoc]
  · rw [Matrix.trace_mul_cycle, a.isUnitary.1, one_mul, hA.2.1]
  · intro t
    have he : Complex.I • (a.matrix * A * a.matrix.conjTranspose) =
        a.matrix * (Complex.I • A) * a.matrix.conjTranspose := by
      simp only [mul_smul_comm, smul_mul_assoc]
    rw [he, exp_native_conjugate]
    exact native_conjugate_mem_matrixMonoid a (hA.2.2 t)

theorem flowFamily_skew_mem {G : GateLibrary} {n : ℕ} {A : QubitMatrix n}
    (hA : A ∈ flowFamily G n) : Complex.I • A ∈ nativeFlowLieAlgebra G n := by
  apply (mem_nativeFlowLieAlgebra G n _).mpr
  refine ⟨?_, hA.2.2⟩
  simp only [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_I,
    hA.1, neg_smul]

theorem hermitian_of_native_skew {G : GateLibrary} {n : ℕ} {X : QubitMatrix n}
    (hX : X ∈ nativeFlowLieAlgebra G n) (ht : Matrix.trace X = 0) :
    (-Complex.I) • X ∈ flowFamily G n := by
  obtain ⟨hs, hf⟩ := (mem_nativeFlowLieAlgebra G n X).mp hX
  refine ⟨?_, ?_, ?_⟩
  · simp only [Matrix.conjTranspose_smul, hs, star_neg, Complex.star_def,
      Complex.conj_I, neg_neg]
    module
  · simp only [Matrix.trace_smul, ht, smul_zero]
  · intro t
    have he : Complex.I • ((-Complex.I) • X) = X := by
      rw [smul_smul]
      norm_num [Complex.I_mul_I]
    rw [he]
    exact hf t

/-- The nonzero member is constructed from projective infinitude, using
the compact logarithm subsequence and integer-power limit internally. -/
theorem exists_nonzero_flowFamily (G : GateLibrary) (n : ℕ)
    (hinf : ¬ Finite (projectiveWidthGroup G n)) :
    ∃ A : QubitMatrix n, A ∈ flowFamily G n ∧ A ≠ 0 := by
  obtain ⟨X, hX, ht, _, hne⟩ := exists_traceless_native_lie_generator G n hinf
  refine ⟨(-Complex.I) • X, hermitian_of_native_skew hX ht, ?_⟩
  exact smul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hne

/-- No placement, conjugation, or nonzero-flow oracle remains in this
endpoint: all of them come from the actual original native closure. -/
theorem exists_noncommuting_native_flows (G : GateLibrary)
    (hM : ¬ SatisfiesMonomialCondition G)
    (hinf : ∃ n, ¬ Finite (projectiveWidthGroup G n)) :
    ∃ (n : ℕ) (A B : QubitMatrix n),
      A ∈ flowFamily G n ∧ B ∈ flowFamily G n ∧ A * B ≠ B * A := by
  obtain ⟨n, hn⟩ := hinf
  obtain ⟨A, hA, hne⟩ := exists_nonzero_flowFamily G n hn
  apply exists_noncommuting_pair_of_nonmonomial G (flowFamily G)
    (fun _ _ h => h.1)
    (fun _ _ p _ h => flowFamily_place p h)
    (fun _ a _ h => flowFamily_native_conjugate a h)
    _ hM
  exact ⟨n, A, hA, nonzero_traceless_not_scalar A hA.2.1 hne⟩

theorem skew_noncommuting_of_hermitian_noncommuting {n : ℕ} {A B : QubitMatrix n}
    (hne : A * B ≠ B * A) :
    (Complex.I • A) * (Complex.I • B) ≠ (Complex.I • B) * (Complex.I • A) := by
  intro he
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, Complex.I_mul_I, neg_one_smul] at he
  exact hne (neg_injective he)

/-- At some actual width, the native matrix-flow Lie algebra has a nonzero
derived ideal. Its perfectness is the Hilbert--Schmidt matrix theorem. -/
theorem exists_nonzero_perfect_native_derived (G : GateLibrary)
    (hM : ¬ SatisfiesMonomialCondition G)
    (hinf : ∃ n, ¬ Finite (projectiveWidthGroup G n)) :
    ∃ n, PositiveInvariantLieDecomposition.derived (nativeFlowLieAlgebra G n) ≠ ⊥ ∧
      LieAlgebra.derivedSeries ℝ
        (PositiveInvariantLieDecomposition.derived (nativeFlowLieAlgebra G n)) 1 = ⊤ := by
  obtain ⟨n,A,B,hA,hB,hne⟩ := exists_noncommuting_native_flows G hM hinf
  refine ⟨n, SkewHermitianLieDecomposition.derived_ne_bot_of_matrix_noncommuting
    (nativeFlowLieAlgebra G n) (flowFamily_skew_mem hA) (flowFamily_skew_mem hB)
    (skew_noncommuting_of_hermitian_noncommuting hne), ?_⟩
  exact SkewHermitianLieDecomposition.derived_perfect (nativeFlowLieAlgebra G n)
    (fun X hX => ((mem_nativeFlowLieAlgebra G n X).mp hX).1)

end
end AdditiveDichotomyRebuild.NativeFlowPlacementFamily
