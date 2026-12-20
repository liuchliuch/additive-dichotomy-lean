import AdditiveDichotomyRebuild.NativeEffectiveRealifiedCompiler
import AdditiveDichotomyRebuild.EncodedInvariantFlow
import AdditiveDichotomyRebuild.NativeEndpointLeakage

/-! The full physical target acts exactly as the specified realified gate
on the six-rail code. It is unitary on the ambient physical space. -/
namespace AdditiveDichotomyRebuild.NativeEffectiveRealifiedCompiler

open GateSemantics WeakCompressionBounds
open EncodedNativeLieControls EncodedInvariantCore EncodedInvariantFlow
open NativeLocalMatrixLog NativeRealifiedAcceptance
open Realification RealifiedGateRotations PauliRealSkewCore NativeEndpointLeakage
open scoped Matrix.Norms.L2Operator

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {G : GateLibrary}

private def logicalMap : Matrix (Fin 8) (Fin 8) ℝ →ₐ[ℝ] QubitMatrix 3 :=
  Complex.ofRealAm.mapMatrix.comp (Matrix.reindexAlgEquiv ℝ ℝ gateIndex.symm).toAlgHom

private theorem logicalMap_apply (A : Matrix (Fin 8) (Fin 8) ℝ) (y x : Bits 3) :
    logicalMap A y x = (A (gateIndex y) (gateIndex x) : ℂ) := rfl

private theorem logicalMap_step (s : RationalPlaneStep) :
    logicalMap s.matrix = NormedSpace.exp (angleTime s • complexify (logicalPlane s)) := by
  let : NormedAlgebra ℚ (Matrix (Fin 8) (Fin 8) ℝ) := .restrictScalars ℚ ℝ _
  let : NormedAlgebra ℚ (QubitMatrix 3) := .restrictScalars ℚ ℂ _
  rw [RationalPlaneStep.matrix,
    NormedSpace.map_exp logicalMap logicalMap.toLinearMap.continuous_of_finiteDimensional]
  congr 1
  exact logicalMap.toLinearMap.map_smul (angleTime s) _

private theorem logicalMap_gateProgram (g : Fin 3) :
    logicalMap (evaluateMatrices ((gateProgram g).map RationalPlaneStep.matrix)) = realGate g := by
  have h : evaluateMatrices ((gateProgram g).map RationalPlaneStep.matrix) = realGateData g := by
    fin_cases g
    · exact h_program_certificate
    · exact t_program_certificate
    · exact cnot_program_certificate
  rw [h]
  ext y x
  rw [logicalMap_apply]
  exact (realGate_reference g y x).symm

private theorem real_smul_matrixOperator {n : ℕ} (t : ℝ) (P : QubitMatrix n) :
    matrixOperator (t • P) = t • matrixOperator P :=
  (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Bits n)).toAlgEquiv.toAlgHom.map_smul_of_tower t P

private theorem represents_of_intertwines {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] {e : I ↪ J} {P : Matrix J J ℂ} {A : Matrix I I ℂ}
    (h : (matrixOperator P).comp (encodingIsometry e).toContinuousLinearMap =
      (encodingIsometry e).toContinuousLinearMap.comp (matrixOperator A)) :
    Represents e P A := by
  unfold Represents
  apply Matrix.mulVec_injective
  funext v
  have hv := congrArg (fun L : Hilbert I →L[ℂ] Hilbert J => (L (WithLp.toLp 2 v)).ofLp) h
  change (matrixOperator P (encodingIsometry e (WithLp.toLp 2 v))).ofLp =
    (encodingIsometry e (matrixOperator A (WithLp.toLp 2 v))).ofLp at hv
  simpa only [Matrix.ofLp_toEuclideanCLM,encodingIsometry_matrix,WithLp.ofLp_toLp,
    Matrix.mulVec_mulVec] using hv

def stepTargetMatrix (hD : HoppingGenerator G) (s : RationalPlaneStep) : QubitMatrix 6 :=
  NormedSpace.exp (angleTime s • stepMatrix hD s)

private theorem stepTarget_operator (hD : HoppingGenerator G) (s : RationalPlaneStep) :
    matrixOperator (stepTargetMatrix hD s) = stepTarget hD s := by
  rw [stepTargetMatrix,matrixOperator_exp,real_smul_matrixOperator,stepTarget,stepGenerator]

theorem stepTargetMatrix_represents (hD : HoppingGenerator G) (s : RationalPlaneStep) :
    Represents sixRailCode (stepTargetMatrix hD s) (logicalMap s.matrix) := by
  apply represents_of_intertwines
  rw [stepTarget_operator,logicalMap_step,matrixOperator_exp,real_smul_matrixOperator,
    stepTarget,stepGenerator]
  exact represented_flow (stepMatrix_represents hD s) (angleTime s)

def gateTargetMatrix (hD : HoppingGenerator G) (g : Fin 3) : QubitMatrix 6 :=
  evaluateMatrices ((gateProgram g).map (stepTargetMatrix hD))

private theorem programTarget_operator (hD : HoppingGenerator G) (ss : List RationalPlaneStep) :
    matrixOperator (evaluateMatrices (ss.map (stepTargetMatrix hD))) = programTarget hD ss := by
  induction ss with
  | nil => exact matrixOperator_one
  | cons s ss ih =>
    simp only [List.map_cons,evaluateMatrices,matrixOperator_mul,ih,stepTarget_operator,programTarget]

theorem gateTarget_operator (hD : HoppingGenerator G) (g : Fin 3) :
    matrixOperator (gateTargetMatrix hD g) = gateTarget hD g :=
  programTarget_operator hD _

private theorem programTargetMatrix_represents (hD : HoppingGenerator G)
    (ss : List RationalPlaneStep) :
    Represents sixRailCode (evaluateMatrices (ss.map (stepTargetMatrix hD)))
      (logicalMap (evaluateMatrices (ss.map RationalPlaneStep.matrix))) := by
  induction ss with
  | nil =>
    simpa only [List.map_nil,evaluateMatrices,map_one] using represents_one sixRailCode
  | cons s ss ih =>
    simpa only [List.map_cons,evaluateMatrices,map_mul] using ih.mul (stepTargetMatrix_represents hD s)

theorem gateTarget_represents (hD : HoppingGenerator G) (g : Fin 3) :
    Represents sixRailCode (gateTargetMatrix hD g) (realGate g) := by
  rw [← logicalMap_gateProgram g]
  exact programTargetMatrix_represents hD _

private theorem programTarget_unitary (hD : HoppingGenerator G) (ss : List RationalPlaneStep) :
    programTarget hD ss ∈ unitary (Operator (Bits 6)) := by
  induction ss with
  | nil => exact (unitary _).one_mem
  | cons s ss ih =>
    exact (unitary _).mul_mem ih
      (skew_flow_unitary (stepGenerator hD s) (effective_stepGenerator hD s).1 (angleTime s))

theorem gateTarget_unitary (hD : HoppingGenerator G) (g : Fin 3) :
    gateTarget hD g ∈ unitary (Operator (Bits 6)) :=
  programTarget_unitary hD _

theorem gateTarget_norm (hD : HoppingGenerator G) (g : Fin 3) :
    ‖gateTarget hD g‖ ≤ 1 := by
  unfold gateTarget
  generalize gateProgram g = ss
  induction ss with
  | nil => simp [programTarget]
  | cons s ss ih =>
    exact (norm_mul_le _ _).trans ((mul_le_mul ih (stepTarget_norm hD s)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))

end
end AdditiveDichotomyRebuild.NativeEffectiveRealifiedCompiler
