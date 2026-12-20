import AdditiveDichotomyRebuild.NativeFlowPlacementFamily
import AdditiveDichotomyRebuild.DerivedMatrixTraceless

/-!
# A nonscalar Hermitian flow in a nonzero perfect native derived ideal

Suppose the library is outside the common monomial class and its projective
group is infinite at some width. The placement, conjugation, continuous-flow
and perfectness results give a Hermitian witness in the compact closure.
The statement concerns existence, with efficient specification and
compilation treated separately.
-/
namespace AdditiveDichotomyRebuild.NativeDerivedControlWitness

open GateSemantics ProjectiveTower PositiveInvariantLieDecomposition
  NativeCompactFlowWitness DerivedMatrixTraceless
open scoped Matrix.Norms.L2Operator
attribute [local instance] LieRing.ofAssociativeRing
noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem exists_nonscalar_hermitian_derived_flow (G : GateLibrary)
    (hM : ¬ SatisfiesMonomialCondition G)
    (hinf : ∃ n, ¬ Finite (projectiveWidthGroup G n)) :
    ∃ (n : ℕ) (X : derived (nativeFlowLieAlgebra G n)) (A : QubitMatrix n),
      A = (-Complex.I) • X.val.val ∧ A.conjTranspose = A ∧
      Matrix.trace A = 0 ∧ A ≠ 0 ∧
      (¬ ∃ c : ℂ, A = c • (1 : QubitMatrix n)) ∧
      Complex.I • A = X.val.val ∧
      (∀ t : ℝ, NormedSpace.exp (t • (Complex.I • A)) ∈
        scalarSaturatedNativeMatrixMonoid G n) ∧
      LieAlgebra.derivedSeries ℝ (derived (nativeFlowLieAlgebra G n)) 1 = ⊤ := by
  obtain ⟨n, hnonzero, hperfect⟩ :=
    NativeFlowPlacementFamily.exists_nonzero_perfect_native_derived G hM hinf
  have hskew : ∀ X ∈ nativeFlowLieAlgebra G n, X.conjTranspose = -X := by
    intro X hX
    exact ((mem_nativeFlowLieAlgebra G n X).mp hX).1
  obtain ⟨X, A, hA, hHerm, htrace, hne, hscalar, hcancel⟩ :=
    exists_hermitian_derived (nativeFlowLieAlgebra G n) hskew hnonzero
  refine ⟨n,X,A,hA,hHerm,htrace,hne,hscalar,hcancel,?_,hperfect⟩
  intro t
  rw [hcancel]
  exact ((mem_nativeFlowLieAlgebra G n X.val.val).mp X.val.property).2 t

end
end AdditiveDichotomyRebuild.NativeDerivedControlWitness
