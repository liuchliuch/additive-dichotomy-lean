import AdditiveDichotomyRebuild.NativeFullCommutantRayCounts
import AdditiveDichotomyRebuild.NativeBellCharacterBridge
import AdditiveDichotomyRebuild.FiniteSingularTensorCover

/-! Native Bell crosspoints have native form factors. Exact unary symmetries
act transitively on the resulting projective forms when one exists. -/

namespace AdditiveDichotomyRebuild.NativeFullCommutantRayCounts

open GateSemantics ReplicaTensorEquations TwoReplicaUnitaryRigidity QubitLegFlattenings
open SingularTensorCover SingularTensorProjectors FiniteSingularTensorCover
open NativeBellCharacterBridge BellNativeFormEquation BellFormTransport
open UnarySymmetryGroups UnaryCharacterExactification NativeTwoReplicaHFactors
open InvertibleTensorLinearization TensorSolutionFlows
open Matrix
open scoped Matrix BigOperators

noncomputable section
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

theorem native_pair_mul {G : GateLibrary} {A B : TwoReplicaUnitaryRigidity.PairMatrix}
    (hA : NativeTensorEquations G 2 (encodePairMatrix A))
    (hB : NativeTensorEquations G 2 (encodePairMatrix B)) :
    NativeTensorEquations G 2 (encodePairMatrix (A * B)) := by
  intro g
  rw [encodePairMatrix_mul, homogeneous_mul, ← mul_assoc, hA g, mul_assoc, hB g, ← mul_assoc]

private theorem native_pair_smul {G : GateLibrary} {A : TwoReplicaUnitaryRigidity.PairMatrix}
    (hA : NativeTensorEquations G 2 (encodePairMatrix A)) (c : ℂ) :
    NativeTensorEquations G 2 (encodePairMatrix (c • A)) :=
  nativeTensorEquations_smul hA c

private theorem bellCross_mul_middle {B C D : UnaryMatrix} (hC : IsUnitary C) :
    bellCross B C * bellCross C D = (2 : ℂ) • bellCross B D := by
  ext y x
  simp only [Matrix.mul_apply, bellCross, Matrix.smul_apply, smul_eq_mul]
  have hnorm : (∑ j : GateSemantics.Bit × GateSemantics.Bit, star (C j.1 j.2) * C j.1 j.2) = 2 := by
    rw [Fintype.sum_prod_type]
    exact unitary_entry_norm_sum hC.2
  calc
    _ = (∑ j : GateSemantics.Bit × GateSemantics.Bit, star (C j.1 j.2) * C j.1 j.2) *
        (B y.1 y.2 * star (D x.1 x.2)) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    _ = _ := by rw [hnorm]

private theorem formProjector_eq_scaled_cross (B : UnaryMatrix) :
    formProjector B =
      (BellPauliVectorization.rootTwo⁻¹ * star BellPauliVectorization.rootTwo⁻¹) • bellCross B B := by
  ext y x
  simp only [formProjector, BellProjectorTangentCore.outer, formVector,
    BellPauliVectorization.vec, Pi.smul_apply, smul_eq_mul, star_mul', Matrix.smul_apply, bellCross]
  ring

/-- A native diagonal Bell crosspoint gives the actual normalized form. -/
def nativeFormOfDiagonal {G : GateLibrary} (B : UnaryFrame)
    (hN : NativeTensorEquations G 2 (encodePairMatrix (bellCross B.matrix B.matrix))) :
    NativeBellForm G where
  frame := B
  projector_commutes g := by
    have hP : NativeTensorEquations G 2 (encodePairMatrix (formProjector B.matrix)) := by
      rw [formProjector_eq_scaled_cross]
      exact native_pair_smul hN _
    have h := congrArg (fun M => regroup M)
      ((nativeTensorEquations_pair_iff G (formProjector B.matrix)).mp hP g)
    rw [regroup_mul, regroup_mul] at h
    exact h

/-- The output form of any native Bell crosspoint is native. -/
def nativeFormOfCrossLeft {G : GateLibrary} (B C : UnaryFrame)
    (hN : NativeTensorEquations G 2 (encodePairMatrix (bellCross B.matrix C.matrix))) :
    NativeBellForm G :=
  nativeFormOfDiagonal B (by
    have hM := native_pair_mul hN (TwoReplicaChannelCovariance.nativeTensorEquations_adjoint hN)
    rw [bellCross_adjoint, bellCross_mul_middle C.unitary] at hM
    have h := native_pair_smul hM (2 : ℂ)⁻¹
    simpa only [smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul] using h)

/-- The input form of any native Bell crosspoint is native. -/
def nativeFormOfCrossRight {G : GateLibrary} (B C : UnaryFrame)
    (hN : NativeTensorEquations G 2 (encodePairMatrix (bellCross B.matrix C.matrix))) :
    NativeBellForm G :=
  nativeFormOfCrossLeft C B (by simpa only [bellCross_adjoint] using
    TwoReplicaChannelCovariance.nativeTensorEquations_adjoint hN)

theorem nativeForm_nonempty_of_bellNativeRays_nonempty {G : GateLibrary}
    (h : (bellNativeRays G).Nonempty) : Nonempty (NativeBellForm G) := by
  obtain ⟨L, hL⟩ := h
  obtain ⟨p, hp⟩ := (range_bellParameterRay G).symm ▸ hL
  exact ⟨nativeFormOfCrossLeft ⟨p.val.1, p.property.1⟩ ⟨p.val.2, p.property.2.1⟩
    (bellRepresentative_native G p)⟩

private theorem exact_firstLift_native {G : GateLibrary} (A : UnaryFrame)
    (hA : ExactUnarySymmetry G A) :
    NativeTensorEquations G 2 (encodePairMatrix (firstLift A.matrix)) := by
  let I : UnaryFrame := ⟨1, isUnitary_one⟩
  apply (native_product_iff_reciprocal_characters A I).mpr
  intro g
  refine ⟨1, one_ne_zero, hA g, ?_⟩
  simp [NativeCharacter, I, UnaryCharacterExactification.conjugate, (G.unitary g).2]

private theorem firstLift_mul_bellCross (A B C : UnaryMatrix) :
    firstLift A * bellCross B C = bellCross (A * B) C := by
  ext y x
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, firstLift,
    TwoReplicaUnitaryRigidity.pairTensor, bellCross, Matrix.one_apply]
  simp only [mul_ite, mul_one, mul_zero]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_eq_single y.2]
  · simp [mul_assoc]
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

theorem native_diagonal_of_form {G : GateLibrary} (B : NativeBellForm G) :
    NativeTensorEquations G 2 (encodePairMatrix (bellCross B.frame.matrix B.frame.matrix)) := by
  have hP : NativeTensorEquations G 2 (encodePairMatrix (formProjector B.frame.matrix)) := by
    apply (nativeTensorEquations_pair_iff G _).mpr
    intro g
    have hreg : Function.Injective (regroup (n := G.arity g)) := by
      intro A C h
      ext y x
      simpa only [regroup, Equiv.apply_symm_apply] using
        congrArg (fun M => M ((siteSplit _).symm y) ((siteSplit _).symm x)) h
    apply hreg
    rw [regroup_mul, regroup_mul]
    exact B.projector_commutes g
  rw [formProjector_eq_scaled_cross] at hP
  let c := BellPauliVectorization.rootTwo⁻¹ * star BellPauliVectorization.rootTwo⁻¹
  have hc : c ≠ 0 := mul_ne_zero (inv_ne_zero BellPauliVectorization.rootTwo_ne_zero)
    (star_ne_zero.mpr (inv_ne_zero BellPauliVectorization.rootTwo_ne_zero))
  change NativeTensorEquations G 2 (encodePairMatrix (c • bellCross B.frame.matrix B.frame.matrix)) at hP
  have h := native_pair_smul hP c⁻¹
  simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul] using h

/-- Multiplication by an actual exact unary symmetry stays in the native
Bell form family. -/
def exactMulNativeForm {G : GateLibrary} (A : UnaryFrame) (hA : ExactUnarySymmetry G A)
    (B : NativeBellForm G) : NativeBellForm G :=
  let AB : UnaryFrame := ⟨A.matrix * B.frame.matrix, A.unitary.mul B.frame.unitary⟩
  nativeFormOfCrossLeft AB B.frame (by
    have h := native_pair_mul (exact_firstLift_native A hA) (native_diagonal_of_form B)
    rw [firstLift_mul_bellCross] at h
    exact h)

end

end AdditiveDichotomyRebuild.NativeFullCommutantRayCounts
