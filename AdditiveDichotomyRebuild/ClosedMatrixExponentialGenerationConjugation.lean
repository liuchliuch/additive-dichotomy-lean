import AdditiveDichotomyRebuild.ClosedMatrixExponentialGeneration
import AdditiveDichotomyRebuild.ClosedMatrixCommutatorClosure

namespace AdditiveDichotomyRebuild.ClosedMatrixExponentialGeneration
open ClosedMatrixFlowLie ClosedMatrixCommutatorClosure
open scoped Topology Matrix Matrix.Norms.L2Operator
attribute [local instance] LieRing.ofAssociativeRing
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ
local instance : NormedAlgebra ℚ Mat := .restrictScalars ℚ ℂ _

/-- Equality with the shared actual identity-component matrix monoid. -/
theorem exponentialClosure_eq_identityMatrices (H : Submonoid Mat)
    (hclosed : IsClosed (H : Set Mat)) (hunitary : (H : Set Mat) ⊆ unitary Mat)
    (hstar : ∀ U ∈ H, Uᴴ ∈ H) :
    exponentialClosure H hclosed = identityMatrices H := by
  ext U
  exact mem_exponentialClosure_iff H hclosed hunitary hstar U

theorem exp_conjugate_unitary (U X : Mat) (hU : U ∈ unitary Mat) :
    NormedSpace.exp (U * X * Uᴴ) = U * NormedSpace.exp X * Uᴴ := by
  let u : Matˣ := ⟨U, Uᴴ, Unitary.mul_star_self_of_mem hU, Unitary.star_mul_self_of_mem hU⟩
  exact NormedSpace.exp_units_conj u X

/-- Actual matrix conjugation by an element of the group preserves every
one-parameter flow and hence its actual flow Lie algebra. -/
theorem flowLie_conjugate_mem (H : Submonoid Mat)
    (hclosed : IsClosed (H : Set Mat)) (hunitary : (H : Set Mat) ⊆ unitary Mat)
    (hstar : ∀ U ∈ H, Uᴴ ∈ H) {U X : Mat} (hU : U ∈ H)
    (hX : X ∈ matrixFlowLieSubalgebra H hclosed) :
    U * X * Uᴴ ∈ matrixFlowLieSubalgebra H hclosed := by
  have hx := (mem_matrixFlowLieSubalgebra H hclosed X).mp hX
  apply (mem_matrixFlowLieSubalgebra H hclosed _).mpr
  constructor
  · simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hx.1, mul_neg, neg_mul, mul_assoc]
  · intro t
    have he : NormedSpace.exp (t • (U * X * Uᴴ)) = U * NormedSpace.exp (t • X) * Uᴴ := by
      calc
        _ = NormedSpace.exp (U * (t • X) * Uᴴ) := by
          congr 1
          simp only [smul_mul_assoc, mul_smul_comm]
        _ = _ := exp_conjugate_unitary U (t • X) (hunitary hU)
    rw [he]
    exact H.mul_mem (H.mul_mem hU (hx.2 t)) (hstar U hU)

theorem flowLie_conjugate_mem_iff (H : Submonoid Mat)
    (hclosed : IsClosed (H : Set Mat)) (hunitary : (H : Set Mat) ⊆ unitary Mat)
    (hstar : ∀ U ∈ H, Uᴴ ∈ H) {U X : Mat} (hU : U ∈ H) :
    U * X * Uᴴ ∈ matrixFlowLieSubalgebra H hclosed ↔
      X ∈ matrixFlowLieSubalgebra H hclosed := by
  constructor
  · intro hx
    have h := flowLie_conjugate_mem H hclosed hunitary hstar (hstar U hU) hx
    have hleft : Uᴴ * U = 1 := Unitary.star_mul_self_of_mem (hunitary hU)
    rw [Matrix.conjTranspose_conjTranspose] at h
    have hid : Uᴴ * (U * X * Uᴴ) * U = X := by
      calc
        _ = (Uᴴ * U) * X * (Uᴴ * U) := by noncomm_ring
        _ = X := by rw [hleft, one_mul, mul_one]
    rwa [hid] at h
  · exact flowLie_conjugate_mem H hclosed hunitary hstar hU

omit [DecidableEq ι] in
/-- Literal conjugation preserves the closure of an invariant set, by the
continuity of actual matrix multiplication and adjoints. -/
theorem conjugation_mem_closure {S : Set Mat} (U : Mat)
    (hS : ∀ X ∈ S, U * X * Uᴴ ∈ S) {X : Mat} (hX : X ∈ closure S) :
    U * X * Uᴴ ∈ closure S := by
  exact map_mem_closure (f := fun Y : Mat => U * Y * Uᴴ)
    ((continuous_const.mul continuous_id).mul continuous_const) hX hS

/-- The identity component fixes the center of its actual flow Lie algebra
under literal unitary matrix conjugation. -/
theorem identityComponent_conjugate_center (H : Submonoid Mat)
    (hclosed : IsClosed (H : Set Mat)) (hunitary : (H : Set Mat) ⊆ unitary Mat)
    (hstar : ∀ U ∈ H, Uᴴ ∈ H)
    (Z : LieAlgebra.center ℝ (matrixFlowLieSubalgebra H hclosed))
    (u : H) (hu : u ∈ connectedComponent (1 : H)) :
    (u : Mat) * Z.val.val * (u : Mat)ᴴ = Z.val.val := by
  rw [identityComponent_commutes_center H hclosed hunitary hstar Z u hu, mul_assoc]
  have huu : (u : Mat) * (u : Mat)ᴴ = 1 := Unitary.mul_star_self_of_mem (hunitary u.property)
  rw [huu, mul_one]

end
end AdditiveDichotomyRebuild.ClosedMatrixExponentialGeneration
