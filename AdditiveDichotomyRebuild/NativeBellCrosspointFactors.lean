import AdditiveDichotomyRebuild.FiniteSingularTensorCover
import AdditiveDichotomyRebuild.NativeBellCharacterBridge

/-!
# Native Bell crosspoints have actual native Bell factors

The singular cover records a Bell-to-Bell matrix using two unitary form
matrices. Here their native projector equations are derived from the
native crosspoint equation by taking the two Gram matrices. This supplies
the actual NativeBellForm indices required by the multiplicity source
family, without assuming the factors have a common character.
-/
namespace AdditiveDichotomyRebuild.NativeBellCrosspointFactors

open GateSemantics ReplicaTensorEquations TensorSolutionFlows TwoReplicaUnitaryRigidity
open InvertibleUnarySolutions SingularTensorCover FiniteSingularTensorCover
open BellResidualProjectiveJacobian NativeBellCharacterBridge
open BellProjectorTangentCore BellFormTransport BellPauliVectorization
open scoped Matrix.Norms.Elementwise

noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- The explicit nonzero normalization between unnormalized and unit
Bell crosspoints. Keeping the scalar explicit also covers width zero. -/
def bellNormalization : ℂ := rootTwo⁻¹ * star (rootTwo⁻¹)

theorem bellNormalization_ne_zero : bellNormalization ≠ 0 :=
  mul_ne_zero (inv_ne_zero rootTwo_ne_zero)
    (star_ne_zero.mpr (inv_ne_zero rootTwo_ne_zero))

theorem formCrosspoint_eq_smul_bellCross (B C : GateSemantics.UnaryMatrix) :
    formCrosspoint B C = bellNormalization • QubitLegFlattenings.bellCross B C := by
  ext y x
  simp only [formCrosspoint, BellProjectorTangentCore.outer, formVector,
    Pi.smul_apply, smul_eq_mul, BellPauliVectorization.vec, star_mul,
    Matrix.smul_apply, QubitLegFlattenings.bellCross, bellNormalization]
  ring

theorem formCrosspoint_mul_adjoint (B C : GateSemantics.UnaryMatrix)
    (hC : IsUnitary C) :
    formCrosspoint B C * (formCrosspoint B C).conjTranspose = formProjector B := by
  rw [formCrosspoint, outer_adjoint, mul_outer, outer_mulVec,
    formVector_normalized C hC.1, one_smul]
  rfl

theorem formCrosspoint_adjoint_mul (B C : GateSemantics.UnaryMatrix)
    (hB : IsUnitary B) :
    (formCrosspoint B C).conjTranspose * formCrosspoint B C = formProjector C := by
  rw [formCrosspoint, outer_adjoint, mul_outer, outer_mulVec,
    formVector_normalized B hB.1, one_smul]
  rfl

/-- Both native projector equations follow from the single actual native
crosspoint equation and its adjoint. -/
theorem native_formProjector_factors {G : GateLibrary}
    (B C : GateSemantics.UnaryMatrix) (hB : IsUnitary B) (hC : IsUnitary C)
    (hN : NativeTensorEquations G 2 (encodePairMatrix (formCrosspoint B C))) :
    NativeTensorEquations G 2 (encodePairMatrix (formProjector B)) ∧
      NativeTensorEquations G 2 (encodePairMatrix (formProjector C)) := by
  have hout := native_mul hN (native_adjoint hN)
  have hin := native_mul (native_adjoint hN) hN
  rw [← encodePairMatrix_adjoint, ← encodePairMatrix_mul,
    formCrosspoint_mul_adjoint B C hC] at hout
  rw [← encodePairMatrix_adjoint, ← encodePairMatrix_mul,
    formCrosspoint_adjoint_mul B C hB] at hin
  exact ⟨hout, hin⟩

/-- A native Bell-to-Bell matrix is a nonzero scalar times the literal
mixed crosspoint of two native Bell forms. Their projector membership is
a conclusion, and no equal-character hypothesis occurs. -/
theorem native_bellToBell_factors {G : GateLibrary} {A : LocalMatrix 2}
    (hA : BellToBell (decodePairMatrix A)) (hN : NativeTensorEquations G 2 A) :
    ∃ B C : NativeBellForm G, ∃ c : ℂ, c ≠ 0 ∧
      A = c • localBellCrosspoint B C := by
  obtain ⟨c, hc, B, C, hB, hC, he⟩ := bellToBell_encoded_form hA
  have hbase : NativeTensorEquations G 2
      (encodePairMatrix (QubitLegFlattenings.bellCross B C)) := by
    rw [he] at hN
    have h := nativeTensorEquations_smul hN c⁻¹
    simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul] using h
  have hnormalized : NativeTensorEquations G 2
      (encodePairMatrix (formCrosspoint B C)) := by
    rw [formCrosspoint_eq_smul_bellCross, encodePairMatrix_smul]
    exact nativeTensorEquations_smul hbase bellNormalization
  obtain ⟨hleft, hright⟩ := native_formProjector_factors B C hB hC hnormalized
  let b : NativeBellForm G :=
    ⟨⟨B, hB⟩, (nativeTensorEquations_pairSite_iff G (formProjector B)).mp hleft⟩
  let d : NativeBellForm G :=
    ⟨⟨C, hC⟩, (nativeTensorEquations_pairSite_iff G (formProjector C)).mp hright⟩
  refine ⟨b, d, c * bellNormalization⁻¹,
    mul_ne_zero hc (inv_ne_zero bellNormalization_ne_zero), ?_⟩
  have hcross : localBellCrosspoint b d =
      bellNormalization • encodePairMatrix (QubitLegFlattenings.bellCross B C) := by
    change encodePairMatrix (formCrosspoint B C) = _
    rw [formCrosspoint_eq_smul_bellCross, encodePairMatrix_smul]
  rw [hcross, smul_smul, mul_assoc, inv_mul_cancel₀ bellNormalization_ne_zero, mul_one]
  exact he

end
end AdditiveDichotomyRebuild.NativeBellCrosspointFactors
