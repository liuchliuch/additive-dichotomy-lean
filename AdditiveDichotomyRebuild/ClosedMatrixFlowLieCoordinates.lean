import AdditiveDichotomyRebuild.ClosedMatrixFlowLie
import AdditiveDichotomyRebuild.NativeLocalMatrixLogCoordinates

/-! The flow Lie algebra of actual finite complex matrices, transported through
the exact matrix/Hilbert-operator equivalence and characterized without transport
premises. The norm topology is the Hilbert operator norm topology. -/
namespace AdditiveDichotomyRebuild.ClosedMatrixFlowLie

noncomputable section
open NativeLocalMatrixLog
open scoped Matrix Matrix.Norms.L2Operator
attribute [local instance] LieRing.ofAssociativeRing
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev MatrixOp := EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι

/-- The same exact matrix/operator equivalence as a real Lie homomorphism. -/
def matrixOperatorLieHom : Matrix ι ι ℂ →ₗ⁅ℝ⁆ MatrixOp (ι := ι) :=
  ((Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι)).toAlgEquiv.toAlgHom.restrictScalars ℝ).toLieHom

/-- Operator matrices whose actual coordinate matrix belongs to `H`. -/
def operatorCarrier (H : Submonoid (Matrix ι ι ℂ)) : Submonoid (MatrixOp (ι := ι)) :=
  H.comap (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι)).symm.toMonoidHom

theorem operatorCarrier_closed (H : Submonoid (Matrix ι ι ℂ))
    (hclosed : IsClosed (H : Set (Matrix ι ι ℂ))) :
    IsClosed (operatorCarrier H : Set (MatrixOp (ι := ι))) :=
  hclosed.preimage (StarAlgEquiv.isometry
    (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι)).symm).continuous

@[simp] theorem matrixOperator_real_smul (t : ℝ) (X : Matrix ι ι ℂ) :
    matrixOperator (t • X) = t • matrixOperator X :=
  (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι)).toAlgEquiv.toAlgHom.map_smul_of_tower t X

theorem operator_generator_iff (H : Submonoid (Matrix ι ι ℂ)) (X : Matrix ι ι ℂ) :
    IsFlowGenerator (operatorCarrier H) (matrixOperator X) ↔
      Xᴴ = -X ∧ ∀ t : ℝ, NormedSpace.exp (t • X) ∈ H := by
  unfold IsFlowGenerator
  have hstar : matrixOperator X ∈ skewAdjoint (MatrixOp (ι := ι)) ↔ Xᴴ = -X := by
    rw [skewAdjoint.mem_iff, ← matrixOperator_star]
    change (Matrix.toEuclideanCLM (𝕜 := ℂ)) Xᴴ =
      -(Matrix.toEuclideanCLM (𝕜 := ℂ)) X ↔ _
    rw [← map_neg]
    exact (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι)).injective.eq_iff
  rw [hstar]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro t
  change (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm
    (NormedSpace.exp (t • matrixOperator X)) ∈ H ↔ _
  rw [← matrixOperator_real_smul, ← matrixOperator_exp]
  simp only [matrixOperator, StarAlgEquiv.symm_apply_apply]

/-- The requested finite-dimensional real Lie subalgebra. -/
def matrixFlowLieSubalgebra (H : Submonoid (Matrix ι ι ℂ))
    (hclosed : IsClosed (H : Set (Matrix ι ι ℂ))) : LieSubalgebra ℝ (Matrix ι ι ℂ) :=
  (operatorFlowLieSubalgebra (operatorCarrier H) (operatorCarrier_closed H hclosed)).comap
    matrixOperatorLieHom

/-- The carrier is exactly the skew-Hermitian matrices whose whole real
one-parameter subgroup is in `H`; all addition/bracket closure is internal. -/
@[simp] theorem mem_matrixFlowLieSubalgebra (H : Submonoid (Matrix ι ι ℂ))
    (hclosed : IsClosed (H : Set (Matrix ι ι ℂ))) (X : Matrix ι ι ℂ) :
    X ∈ matrixFlowLieSubalgebra H hclosed ↔
      Xᴴ = -X ∧ ∀ t : ℝ, NormedSpace.exp (t • X) ∈ H :=
  operator_generator_iff H X

theorem matrix_generator_add (H : Submonoid (Matrix ι ι ℂ))
    (hclosed : IsClosed (H : Set (Matrix ι ι ℂ)))
    {X Y : Matrix ι ι ℂ}
    (hX : Xᴴ = -X ∧ ∀ t : ℝ, NormedSpace.exp (t • X) ∈ H)
    (hY : Yᴴ = -Y ∧ ∀ t : ℝ, NormedSpace.exp (t • Y) ∈ H) :
    (X + Y)ᴴ = -(X + Y) ∧ ∀ t : ℝ, NormedSpace.exp (t • (X + Y)) ∈ H :=
  (mem_matrixFlowLieSubalgebra H hclosed _).mp
    ((matrixFlowLieSubalgebra H hclosed).add_mem
      ((mem_matrixFlowLieSubalgebra H hclosed _).mpr hX)
      ((mem_matrixFlowLieSubalgebra H hclosed _).mpr hY))

theorem matrix_generator_bracket (H : Submonoid (Matrix ι ι ℂ))
    (hclosed : IsClosed (H : Set (Matrix ι ι ℂ)))
    {X Y : Matrix ι ι ℂ}
    (hX : Xᴴ = -X ∧ ∀ t : ℝ, NormedSpace.exp (t • X) ∈ H)
    (hY : Yᴴ = -Y ∧ ∀ t : ℝ, NormedSpace.exp (t • Y) ∈ H) :
    (X * Y - Y * X)ᴴ = -(X * Y - Y * X) ∧
      ∀ t : ℝ, NormedSpace.exp (t • (X * Y - Y * X)) ∈ H :=
  (mem_matrixFlowLieSubalgebra H hclosed _).mp
    ((matrixFlowLieSubalgebra H hclosed).lie_mem
      ((mem_matrixFlowLieSubalgebra H hclosed _).mpr hX)
      ((mem_matrixFlowLieSubalgebra H hclosed _).mpr hY))

theorem matrix_generator_smul (H : Submonoid (Matrix ι ι ℂ))
    (hclosed : IsClosed (H : Set (Matrix ι ι ℂ)))
    {X : Matrix ι ι ℂ}
    (hX : Xᴴ = -X ∧ ∀ t : ℝ, NormedSpace.exp (t • X) ∈ H) (c : ℝ) :
    (c • X)ᴴ = -(c • X) ∧ ∀ t : ℝ, NormedSpace.exp (t • (c • X)) ∈ H :=
  (mem_matrixFlowLieSubalgebra H hclosed _).mp
    ((matrixFlowLieSubalgebra H hclosed).smul_mem c
      ((mem_matrixFlowLieSubalgebra H hclosed _).mpr hX))

/-- In finite matrix dimension the resulting Lie algebra is itself norm closed. -/
theorem matrixFlowLieSubalgebra_closed (H : Submonoid (Matrix ι ι ℂ))
    (hclosed : IsClosed (H : Set (Matrix ι ι ℂ))) :
    IsClosed (matrixFlowLieSubalgebra H hclosed : Set (Matrix ι ι ℂ)) :=
  (matrixFlowLieSubalgebra H hclosed).toSubmodule.closed_of_finiteDimensional

end
end AdditiveDichotomyRebuild.ClosedMatrixFlowLie
