import AdditiveDichotomyRebuild.NativeScalarSaturationLie

/-! Saturated Lie brackets have actual unsaturated native flows. -/
namespace AdditiveDichotomyRebuild.NativeScalarSaturationLie
open GateSemantics ProjectiveTower NativeCompactFlowWitness
open ClosedMatrixIdentityComponent ClosedMatrixFlowLie NativeLocalMatrixLog
open GroupCommutatorBounds Filter Set Topology
open scoped Matrix.Norms.L2Operator
attribute [local instance] LieRing.ofAssociativeRing
noncomputable section
set_option backward.isDefEq.respectTransparency false
local instance (n : ℕ) : NormedAlgebra ℚ (QubitMatrix n) := .restrictScalars ℚ ℂ _

/-- The actual Lie algebra of the pure native matrix closure. -/
def actualNativeFlowLieAlgebra (G : GateLibrary) (n : ℕ) : LieSubalgebra ℝ (QubitMatrix n) :=
  matrixFlowLieSubalgebra (nativeMatrixMonoid G n) (nativeMatrixMonoid_closed G n)

@[simp] theorem mem_actualNativeFlowLieAlgebra (G : GateLibrary) (n : ℕ) (X : QubitMatrix n) :
    X ∈ actualNativeFlowLieAlgebra G n ↔ X.conjTranspose = -X ∧
      ∀ t : ℝ, NormedSpace.exp (t • X) ∈ nativeMatrixMonoid G n :=
  mem_matrixFlowLieSubalgebra _ _ _

theorem nativeMatrixMonoid_le_saturated (G : GateLibrary) (n : ℕ) :
    nativeMatrixMonoid G n ≤ scalarSaturatedNativeMatrixMonoid G n := by
  apply Submonoid.topologicalClosure_minimal
  · rintro A ⟨u, hu, rfl⟩
    apply ((scalarSaturatedNativeGroup G n).toSubmonoid.map
      (Units.coeHom (QubitMatrix n))).le_topologicalClosure
    exact ⟨u, (show nativeWidthGroup G n ≤ scalarSaturatedNativeGroup G n from le_sup_right) hu, rfl⟩
  · exact scalarSaturatedNativeMatrixMonoid_closed G n

theorem actualNativeFlowLieAlgebra_le_saturated (G : GateLibrary) (n : ℕ) :
    actualNativeFlowLieAlgebra G n ≤ nativeFlowLieAlgebra G n := by
  intro X hX
  obtain ⟨hs, hf⟩ := (mem_actualNativeFlowLieAlgebra G n X).mp hX
  exact (mem_nativeFlowLieAlgebra G n X).mpr
    ⟨hs, fun t => nativeMatrixMonoid_le_saturated G n (hf t)⟩

theorem matrix_exp_star_of_skew {n : ℕ} {X : QubitMatrix n}
    (hX : X.conjTranspose = -X) (s : ℝ) :
    (NormedSpace.exp (s • X)).conjTranspose = NormedSpace.exp (-(s • X)) := by
  change star (NormedSpace.exp (s • X)) = _
  rw [NormedSpace.star_exp]
  congr 1
  simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul, star_trivial, hX, smul_neg]

theorem saturated_flow_commutator_mem_native {G : GateLibrary} {n : ℕ}
    {X Y : QubitMatrix n} (hX : X ∈ nativeFlowLieAlgebra G n)
    (hY : Y ∈ nativeFlowLieAlgebra G n) (s : ℝ) :
    NormedSpace.exp (s • X) * NormedSpace.exp (s • Y) *
      NormedSpace.exp (-(s • X)) * NormedSpace.exp (-(s • Y)) ∈ nativeMatrixMonoid G n := by
  obtain ⟨hXs, hXf⟩ := (mem_nativeFlowLieAlgebra G n X).mp hX
  obtain ⟨hYs, hYf⟩ := (mem_nativeFlowLieAlgebra G n Y).mp hY
  have hu {A : QubitMatrix n} (hA : A.conjTranspose = -A) :
      NormedSpace.exp (s • A) ∈ unitary (QubitMatrix n) := by
    apply NormedSpace.exp_mem_unitary_of_mem_skewAdjoint
    rw [skewAdjoint.mem_iff]
    simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
      star_trivial, hA, smul_neg]
  have h := saturated_commutator_mem_native (hXf s) (hYf s) (hu hXs) (hu hYs)
  rwa [matrix_exp_star_of_skew hXs, matrix_exp_star_of_skew hYs] at h

theorem saturated_operator_commutatorStep_mem_native {G : GateLibrary} {n : ℕ}
    {X Y : QubitMatrix n} (hX : X ∈ nativeFlowLieAlgebra G n)
    (hY : Y ∈ nativeFlowLieAlgebra G n) (s : ℝ) :
    commutatorStep (matrixOperator X) (matrixOperator Y) s ∈
      operatorCarrier (nativeMatrixMonoid G n) := by
  have h := saturated_flow_commutator_mem_native hX hY s
  have he : matrixOperator (NormedSpace.exp (s • X) * NormedSpace.exp (s • Y) *
      NormedSpace.exp (-(s • X)) * NormedSpace.exp (-(s • Y))) =
      commutatorStep (matrixOperator X) (matrixOperator Y) s := by
    simp only [matrixOperator_mul, matrixOperator_exp, matrixOperator_real_smul,
      map_neg, commutatorStep, groupCommutator]
  rw [← he]
  change (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm
    ((Matrix.toEuclideanCLM (𝕜 := ℂ)) _) ∈ nativeMatrixMonoid G n
  simpa only [StarAlgEquiv.symm_apply_apply] using h

/-- Although the two input flows live in the scalar-saturated closure, their
Lie bracket has its entire flow in the original native closure. -/
theorem saturated_bracket_mem_actual_native {G : GateLibrary} {n : ℕ}
    {X Y : QubitMatrix n} (hX : X ∈ nativeFlowLieAlgebra G n)
    (hY : Y ∈ nativeFlowLieAlgebra G n) :
    X * Y - Y * X ∈ actualNativeFlowLieAlgebra G n := by
  have hopX := (operator_generator_iff (scalarSaturatedNativeMatrixMonoid G n) X).mpr
    ((mem_nativeFlowLieAlgebra G n X).mp hX)
  have hopY := (operator_generator_iff (scalarSaturatedNativeMatrixMonoid G n) Y).mpr
    ((mem_nativeFlowLieAlgebra G n Y).mp hY)
  apply (mem_actualNativeFlowLieAlgebra G n _).mpr
  apply (operator_generator_iff (nativeMatrixMonoid G n) _).mp
  simp only [map_sub, matrixOperator_mul]
  refine ⟨bracket_skewAdjoint _ _ hopX.1 hopY.1, ?_⟩
  intro t
  apply (operatorCarrier_closed (nativeMatrixMonoid G n)
    (nativeMatrixMonoid_closed G n)).mem_of_tendsto
    (bracketWord_tendsto _ _ hopX.1 hopY.1 t)
  apply Eventually.of_forall
  intro r
  apply (operatorCarrier (nativeMatrixMonoid G n)).pow_mem
  unfold signedCommutatorStep
  split
  · exact saturated_operator_commutatorStep_mem_native hX hY _
  · exact saturated_operator_commutatorStep_mem_native hY hX _

end
end AdditiveDichotomyRebuild.NativeScalarSaturationLie
