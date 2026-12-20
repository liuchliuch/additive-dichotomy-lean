import AdditiveDichotomyRebuild.NativeCompactFlowWitness
import AdditiveDichotomyRebuild.ClosedMatrixFlowLieCoordinates

/-! The nonzero actual Lie generator obtained from original projective
infinitude and the proven closed matrix-flow Lie algebra construction. -/
namespace AdditiveDichotomyRebuild.NativeCompactFlowWitness
open GateSemantics ProjectiveTower ClosedMatrixFlowLie
open scoped Matrix.Norms.L2Operator
attribute [local instance] LieRing.ofAssociativeRing
noncomputable section

/-- The Lie algebra consists of actual skew matrices whose whole exponential
flow lies in the actual scalar-saturated native matrix closure. -/
def nativeFlowLieAlgebra (G : GateLibrary) (n : ℕ) : LieSubalgebra ℝ (QubitMatrix n) :=
  matrixFlowLieSubalgebra (scalarSaturatedNativeMatrixMonoid G n)
    (scalarSaturatedNativeMatrixMonoid_closed G n)

@[simp] theorem mem_nativeFlowLieAlgebra (G : GateLibrary) (n : ℕ) (X : QubitMatrix n) :
    X ∈ nativeFlowLieAlgebra G n ↔ X.conjTranspose = -X ∧
      ∀ t : ℝ, NormedSpace.exp (t • X) ∈ scalarSaturatedNativeMatrixMonoid G n :=
  mem_matrixFlowLieSubalgebra _ _ _

/-- The witness is noncentral: it has trace zero and operator norm one. -/
theorem exists_traceless_native_lie_generator (G : GateLibrary) (n : ℕ)
    (hinf : ¬ Finite (projectiveWidthGroup G n)) :
    ∃ X : QubitMatrix n, X ∈ nativeFlowLieAlgebra G n ∧
      Matrix.trace X = 0 ∧ ‖X‖ = 1 ∧ X ≠ 0 := by
  obtain ⟨X, hs, ht, hn, hf⟩ := exists_native_matrix_flow G n hinf
  refine ⟨X, (mem_nativeFlowLieAlgebra G n X).mpr ⟨hs, hf⟩, ht, hn, ?_⟩
  intro hz
  simp [hz] at hn

theorem nativeFlowLieAlgebra_ne_bot (G : GateLibrary) (n : ℕ)
    (hinf : ¬ Finite (projectiveWidthGroup G n)) : nativeFlowLieAlgebra G n ≠ ⊥ := by
  obtain ⟨X, hX, _, _, hne⟩ := exists_traceless_native_lie_generator G n hinf
  intro hbot
  rw [hbot, LieSubalgebra.mem_bot] at hX
  exact hne hX

end
end AdditiveDichotomyRebuild.NativeCompactFlowWitness
