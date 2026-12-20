import AdditiveDichotomyRebuild.ClosedMatrixDerivedTraceKernel
import AdditiveDichotomyRebuild.ClosedMatrixDerivedTraceOrthogonal
import AdditiveDichotomyRebuild.ClosedMatrixCommutatorClosureLie
import AdditiveDichotomyRebuild.MatrixDeterminantDerivative

/-! The flow Lie algebra of the actual closed identity-component commutator
subgroup is exactly the original derived Lie algebra. All weight blocks are
constructed internally from actual central matrices. -/
namespace AdditiveDichotomyRebuild.ClosedMatrixDerivedTrace

noncomputable section
open ClosedMatrixFlowLie ClosedMatrixCommutatorClosure MatrixDeterminantDerivative
  PositiveInvariantLieDecomposition SkewHermitianLieDecomposition
open scoped Matrix Matrix.Norms.L2Operator
attribute [local instance] LieRing.ofAssociativeRing
set_option backward.isDefEq.respectTransparency false
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ

/-- A determinant-one constraint along an actual compressed exponential flow
forces the literal block trace of its generator to vanish. -/
theorem blockTrace_eq_zero_of_det_flow (P X : Mat)
    (hdet : ∀ t : ℝ, Matrix.det (blockLift P (NormedSpace.exp (t • X))) = 1) :
    Matrix.trace (P * X) = 0 := by
  exact trace_eq_zero_of_det_eq_one (by simp [blockLift])
    (hasDerivAt_blockLift_exp P X) hdet

/-- Reverse inclusion, proved from actual determinant characters of internally
selected central weight blocks. No block system, trace annihilation, or derived
membership is supplied as a hypothesis. -/
theorem flowLie_commutatorClosure_mem_derived (H : Submonoid Mat)
    (hclosed : IsClosed (H : Set Mat)) (hunitary : (H : Set Mat) ⊆ unitary Mat)
    (hstar : ∀ U ∈ H, Uᴴ ∈ H)
    (X : matrixFlowLieSubalgebra H hclosed)
    (hX : (X : Mat) ∈ matrixFlowLieSubalgebra (commutatorClosure H) (commutatorClosure_closed H)) :
    X ∈ derived (matrixFlowLieSubalgebra H hclosed) := by
  apply mem_derived_of_center_orthogonal (matrixFlowLieSubalgebra H hclosed)
    (fun Y hY => ((mem_matrixFlowLieSubalgebra H hclosed Y).mp hY).1) X
  intro Z
  have hZ : Z.val.valᴴ = -Z.val.val :=
    ((mem_matrixFlowLieSubalgebra H hclosed Z.val.val).mp Z.val.property).1
  apply hsForm_zero_of_weight_traces Z.val.val X.val hZ
  intro c _
  apply blockTrace_eq_zero_of_det_flow
  intro t
  exact commutatorClosure_center_block_det H hclosed hunitary hstar Z c _
    (((mem_matrixFlowLieSubalgebra (commutatorClosure H) (commutatorClosure_closed H) _).mp hX).2 t)

/-- Equality as a membership equivalence in the original actual flow Lie algebra. -/
theorem mem_flowLie_commutatorClosure_iff (H : Submonoid Mat)
    (hclosed : IsClosed (H : Set Mat)) (hunitary : (H : Set Mat) ⊆ unitary Mat)
    (hstar : ∀ U ∈ H, Uᴴ ∈ H)
    (X : matrixFlowLieSubalgebra H hclosed) :
    (X : Mat) ∈ matrixFlowLieSubalgebra (commutatorClosure H) (commutatorClosure_closed H) ↔
      X ∈ derived (matrixFlowLieSubalgebra H hclosed) :=
  ⟨flowLie_commutatorClosure_mem_derived H hclosed hunitary hstar X,
    derived_mem_flowLie_commutatorClosure H hclosed⟩

/-- The actual derived ideal as a submodule of the original matrix space. -/
def derivedMatrices (L : LieSubalgebra ℝ Mat) : Submodule ℝ Mat :=
  (derived L).toSubmodule.map L.toSubmodule.subtype

/-- Full equality in original finite matrix coordinates. -/
theorem flowLie_commutatorClosure_eq_derivedMatrices (H : Submonoid Mat)
    (hclosed : IsClosed (H : Set Mat)) (hunitary : (H : Set Mat) ⊆ unitary Mat)
    (hstar : ∀ U ∈ H, Uᴴ ∈ H) :
    (matrixFlowLieSubalgebra (commutatorClosure H) (commutatorClosure_closed H)).toSubmodule =
      derivedMatrices (matrixFlowLieSubalgebra H hclosed) := by
  ext X
  constructor
  · intro hX
    have hd := (mem_matrixFlowLieSubalgebra (commutatorClosure H) (commutatorClosure_closed H) X).mp hX
    have hXL : X ∈ matrixFlowLieSubalgebra H hclosed :=
      (mem_matrixFlowLieSubalgebra H hclosed X).mpr
        ⟨hd.1, fun t => commutatorClosure_le H hclosed hstar (hd.2 t)⟩
    exact ⟨⟨X, hXL⟩, flowLie_commutatorClosure_mem_derived H hclosed hunitary hstar ⟨X, hXL⟩ hX, rfl⟩
  · rintro ⟨X, hX, rfl⟩
    exact derived_mem_flowLie_commutatorClosure H hclosed hX

end
end AdditiveDichotomyRebuild.ClosedMatrixDerivedTrace
