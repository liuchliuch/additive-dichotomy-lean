import AdditiveDichotomyRebuild.ClosedMatrixCommutatorClosure

/-! Every bracket in the original actual flow Lie algebra has its entire
flow in the closed commutator subgroup. The limiting commutator words are
built from actual identity-component exponentials. -/
namespace AdditiveDichotomyRebuild.ClosedMatrixCommutatorClosure

open ClosedMatrixFlowLie NativeLocalMatrixLog GroupCommutatorBounds
open PositiveInvariantLieDecomposition Filter
open scoped Matrix Matrix.Norms.L2Operator Topology
attribute [local instance] LieRing.ofAssociativeRing
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ
local instance : NormedAlgebra ℚ Mat := .restrictScalars ℚ ℂ _

theorem exp_conjTranspose_of_skew {X : Mat} (hX : Xᴴ = -X) :
    (NormedSpace.exp X)ᴴ = NormedSpace.exp (-X) := by
  change star (NormedSpace.exp X) = _
  rw [NormedSpace.star_exp]
  exact congrArg NormedSpace.exp hX

theorem matrix_commutatorStep_mem (H : Submonoid Mat) (hclosed : IsClosed (H : Set Mat))
    {X Y : Mat} (hX : X ∈ matrixFlowLieSubalgebra H hclosed)
    (hY : Y ∈ matrixFlowLieSubalgebra H hclosed) (s : ℝ) :
    NormedSpace.exp (s • X) * NormedSpace.exp (s • Y) *
      NormedSpace.exp (-(s • X)) * NormedSpace.exp (-(s • Y)) ∈ commutatorClosure H := by
  have hsX := (matrixFlowLieSubalgebra H hclosed).smul_mem s hX
  have hsY := (matrixFlowLieSubalgebra H hclosed).smul_mem s hY
  have hm := commutator_mem H (exp_mem_identityMatrices H hclosed hsX)
    (exp_mem_identityMatrices H hclosed hsY)
  rwa [exp_conjTranspose_of_skew ((mem_matrixFlowLieSubalgebra H hclosed _).mp hsX).1,
    exp_conjTranspose_of_skew ((mem_matrixFlowLieSubalgebra H hclosed _).mp hsY).1] at hm

theorem matrixOperator_commutatorStep (X Y : Mat) (s : ℝ) :
    matrixOperator (NormedSpace.exp (s • X) * NormedSpace.exp (s • Y) *
      NormedSpace.exp (-(s • X)) * NormedSpace.exp (-(s • Y))) =
        commutatorStep (matrixOperator X) (matrixOperator Y) s := by
  have hn (Z : Mat) : matrixOperator (-Z) = -matrixOperator Z :=
    map_neg (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι)) Z
  change (Matrix.toEuclideanCLM (𝕜 := ℂ)) _ = _
  simp only [map_mul]
  change matrixOperator (NormedSpace.exp (s • X)) * matrixOperator (NormedSpace.exp (s • Y)) *
    matrixOperator (NormedSpace.exp (-(s • X))) * matrixOperator (NormedSpace.exp (-(s • Y))) = _
  simp only [matrixOperator_exp, hn, matrixOperator_real_smul, commutatorStep, groupCommutator]

theorem operator_commutatorStep_mem (H : Submonoid Mat) (hclosed : IsClosed (H : Set Mat))
    {X Y : Mat} (hX : X ∈ matrixFlowLieSubalgebra H hclosed)
    (hY : Y ∈ matrixFlowLieSubalgebra H hclosed) (s : ℝ) :
    commutatorStep (matrixOperator X) (matrixOperator Y) s ∈ operatorCarrier (commutatorClosure H) := by
  rw [← matrixOperator_commutatorStep]
  change (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm
    ((Matrix.toEuclideanCLM (𝕜 := ℂ)) _) ∈ commutatorClosure H
  rw [StarAlgEquiv.symm_apply_apply]
  exact matrix_commutatorStep_mem H hclosed hX hY s

/-- The actual limit of finite commutator words gives the whole bracket
flow in J, without assuming either factor flow itself belongs to J. -/
theorem bracket_mem_flowLie_commutatorClosure (H : Submonoid Mat)
    (hclosed : IsClosed (H : Set Mat)) {X Y : Mat}
    (hX : X ∈ matrixFlowLieSubalgebra H hclosed)
    (hY : Y ∈ matrixFlowLieSubalgebra H hclosed) :
    X * Y - Y * X ∈ matrixFlowLieSubalgebra (commutatorClosure H) (commutatorClosure_closed H) := by
  have hx := (operator_generator_iff H X).mpr ((mem_matrixFlowLieSubalgebra H hclosed X).mp hX)
  have hy := (operator_generator_iff H Y).mpr ((mem_matrixFlowLieSubalgebra H hclosed Y).mp hY)
  have ho : IsFlowGenerator (operatorCarrier (commutatorClosure H))
      (matrixOperator X * matrixOperator Y - matrixOperator Y * matrixOperator X) := by
    refine ⟨bracket_skewAdjoint _ _ hx.1 hy.1, ?_⟩
    intro t
    apply (operatorCarrier_closed _ (commutatorClosure_closed H)).mem_of_tendsto
      (bracketWord_tendsto _ _ hx.1 hy.1 t)
    apply Eventually.of_forall
    intro r
    apply (operatorCarrier (commutatorClosure H)).pow_mem
    unfold signedCommutatorStep
    split
    · exact operator_commutatorStep_mem H hclosed hX hY _
    · exact operator_commutatorStep_mem H hclosed hY hX _
  have he : matrixOperator (X * Y - Y * X) =
      matrixOperator X * matrixOperator Y - matrixOperator Y * matrixOperator X := by
    simp only [matrixOperator,map_sub,map_mul]
  rw [← he] at ho
  exact (mem_matrixFlowLieSubalgebra _ _ _).mpr ((operator_generator_iff _ _).mp ho)

/-- The original derived ideal maps into the actual flow Lie algebra of
the closed commutator subgroup. -/
theorem derived_mem_flowLie_commutatorClosure (H : Submonoid Mat)
    (hclosed : IsClosed (H : Set Mat))
    {X : matrixFlowLieSubalgebra H hclosed}
    (hX : X ∈ derived (matrixFlowLieSubalgebra H hclosed)) :
    (X : Mat) ∈ matrixFlowLieSubalgebra (commutatorClosure H) (commutatorClosure_closed H) := by
  have hle : (derived (matrixFlowLieSubalgebra H hclosed)).toSubmodule ≤
      (matrixFlowLieSubalgebra (commutatorClosure H) (commutatorClosure_closed H)).toSubmodule.comap
        (matrixFlowLieSubalgebra H hclosed).toSubmodule.subtype := by
    rw [derived_span]
    apply Submodule.span_le.mpr
    rintro Z ⟨⟨U,V⟩,rfl⟩
    exact bracket_mem_flowLie_commutatorClosure H hclosed U.property V.property
  exact hle hX

end
end AdditiveDichotomyRebuild.ClosedMatrixCommutatorClosure
