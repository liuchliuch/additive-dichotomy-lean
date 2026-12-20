import AdditiveDichotomyRebuild.ClosedMatrixDerivedTraceSpectrum
import AdditiveDichotomyRebuild.ClosedMatrixCommutatorClosure
import AdditiveDichotomyRebuild.ClosedMatrixExponentialGeneration

/-! Actual block determinant characters annihilate the closed identity-component
commutator group. The projections used for a central direction are obtained from
its actual spectral theorem. -/
namespace AdditiveDichotomyRebuild.ClosedMatrixDerivedTrace

noncomputable section
open ClosedMatrixFlowLie ClosedMatrixCommutatorClosure ClosedMatrixExponentialGeneration
open scoped Matrix Matrix.Norms.L2Operator
attribute [local instance] LieRing.ofAssociativeRing
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ

theorem commutatorClosure_le_blockDetKernel (H : Submonoid Mat)
    (hunitary : (H : Set Mat) ⊆ unitary Mat)
    (P : Mat) (hP : P * P = P) (hPs : Pᴴ = P)
    (hc : ∀ U ∈ identityMatrices H, Commute U P) :
    commutatorClosure H ≤ blockDetKernel P hP := by
  apply closure_minimal _ (blockDetKernel_closed P hP)
  apply Submonoid.closure_le.mpr
  rintro W ⟨U, hU, V, hV, rfl⟩
  refine ⟨?_, blockLift_commutator_det P U V hP hPs
    (hunitary (identityMatrices_le H hU)) (hunitary (identityMatrices_le H hV))
    (hc U hU) (hc V hV)⟩
  exact (((hc U hU).mul_left (hc V hV)).mul_left
    (commute_star_of_selfAdjoint P U hPs (hc U hU))).mul_left
    (commute_star_of_selfAdjoint P V hPs (hc V hV))

/-- Each identity-component element preserves each canonical weight space of
an arbitrary central Lie direction. -/
theorem identityMatrices_commute_center_projection (H : Submonoid Mat)
    (hclosed : IsClosed (H : Set Mat)) (hunitary : (H : Set Mat) ⊆ unitary Mat)
    (hstar : ∀ U ∈ H, Uᴴ ∈ H)
    (Z : LieAlgebra.center ℝ (matrixFlowLieSubalgebra H hclosed))
    (c : ℝ) : ∀ U ∈ identityMatrices H,
      Commute U (eigenProjection (imaginary_smul_isHermitian Z.val.val
        ((mem_matrixFlowLieSubalgebra H hclosed Z.val.val).mp Z.val.property).1) c) := by
  rintro U ⟨u, hu, rfl⟩
  apply commute_eigenProjection
  have hc : Commute (u : Mat) Z.val.val :=
    identityComponent_commutes_center H hclosed hunitary hstar Z u hu
  exact hc.smul_right Complex.I

/-- Every actual commutator-closure element has determinant one on every
internally constructed weight block of every central Lie direction. -/
theorem commutatorClosure_center_block_det (H : Submonoid Mat)
    (hclosed : IsClosed (H : Set Mat)) (hunitary : (H : Set Mat) ⊆ unitary Mat)
    (hstar : ∀ U ∈ H, Uᴴ ∈ H)
    (Z : LieAlgebra.center ℝ (matrixFlowLieSubalgebra H hclosed))
    (c : ℝ) (U : Mat) (hU : U ∈ commutatorClosure H) :
    Matrix.det (blockLift (eigenProjection (imaginary_smul_isHermitian Z.val.val
      ((mem_matrixFlowLieSubalgebra H hclosed Z.val.val).mp Z.val.property).1) c) U) = 1 := by
  have hm := commutatorClosure_le_blockDetKernel H hunitary _
    (eigenProjection_idempotent _ c) (eigenProjection_selfAdjoint _ c)
    (identityMatrices_commute_center_projection H hclosed hunitary hstar Z c) hU
  exact hm.2

end
end AdditiveDichotomyRebuild.ClosedMatrixDerivedTrace
