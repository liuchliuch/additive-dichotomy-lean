import AdditiveDichotomyRebuild.DerivedMatrixCommutatorCorrection
import AdditiveDichotomyRebuild.ClosedMatrixSubgroupLog
import AdditiveDichotomyRebuild.SignedWordPerfectCorrection

namespace AdditiveDichotomyRebuild.PerfectNativeWordApproximation
open GateSemantics PositiveWordSubstitution SignedWordCommutatorStability
  SignedWordPerfectCorrection PositiveInvariantLieDecomposition ClosedMatrixFlowLie
  DerivedMatrixCommutatorCorrection NativeLocalMatrixLog
open scoped BigOperators Matrix Matrix.Norms.L2Operator
noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] LieRing.ofAssociativeRing
attribute [local instance] DerivedMatrixCommutatorCorrection.matrixLieNormed
  DerivedMatrixCommutatorCorrection.matrixLieNormedSpace
  DerivedMatrixCommutatorCorrection.derivedNormed DerivedMatrixCommutatorCorrection.derivedNormedSpace
variable {G : GateLibrary} {n : ℕ}
local notation "Mat" => QubitMatrix n
local notation "Op" => WeakCompressionBounds.Operator (Bits n)

/-- Uniform approximation by original signed words which themselves evaluate
inside the specified subgroup. -/
def ApproxOn (G : GateLibrary) {n : ℕ} (H : Submonoid (QubitMatrix n)) (δ : ℝ) (N : ℕ) : Prop :=
  ∀ U ∈ H, ∃ w : SignedWord G n,
    evaluateSigned w ∈ H ∧ ‖evaluateSigned w - U‖ ≤ δ ∧ w.length ≤ N

theorem ApproxOn.mono {H : Submonoid Mat} {δ ε : ℝ} {N M : ℕ}
    (h : ApproxOn G H δ N) (he : δ ≤ ε) (hN : N ≤ M) : ApproxOn G H ε M := by
  intro U hU
  obtain ⟨w, hwH, hw, hwN⟩ := h U hU
  exact ⟨w, hwH, hw.trans he, hwN.trans hN⟩

theorem reverseConcat_mem (H : Submonoid Mat) (ws : List (SignedWord G n))
    (hws : ∀ w ∈ ws, evaluateSigned w ∈ H) : evaluateSigned (reverseConcat ws) ∈ H := by
  induction ws with
  | nil => exact H.one_mem
  | cons w ws ih =>
    rw [reverseConcat, evaluateSigned_append]
    exact H.mul_mem (hws w (by simp)) (ih (fun v hv => hws v (by simp [hv])))

theorem finiteCorrectionWord_mem (H : Submonoid Mat)
    (hstar : ∀ U ∈ H, Uᴴ ∈ H) {h : ℕ} (u v : Fin h → SignedWord G n)
    (hu : ∀ i, evaluateSigned (u i) ∈ H) (hv : ∀ i, evaluateSigned (v i) ∈ H) :
    evaluateSigned (finiteCorrectionWord u v) ∈ H := by
  apply reverseConcat_mem
  intro w hw
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw
  rw [commutatorWord_evaluate]
  exact H.mul_mem (H.mul_mem (H.mul_mem (hu i) (hv i)) (hstar _ (hu i))) (hstar _ (hv i))

theorem operator_word_error (w : SignedWord G n) (U : Mat) :
    ‖wordOperator w - operatorEquiv U‖ = ‖evaluateSigned w - U‖ := by
  rw [← operatorEquiv_norm (evaluateSigned w - U), map_sub]
  rfl

theorem flow_factor_mem (H : Submonoid Mat) (hclosed : IsClosed (H : Set Mat))
    (A B : derived (matrixFlowLieSubalgebra H hclosed)) (c : ℝ) :
    leftFactor (matrixFlowLieSubalgebra H hclosed) A c ∈ H ∧
    rightFactor (matrixFlowLieSubalgebra H hclosed) B c ∈ H := by
  constructor
  · have hg := (leftGenerator (matrixFlowLieSubalgebra H hclosed) A c).val.property
    have hf := (mem_matrixFlowLieSubalgebra H hclosed _).mp hg
    simpa only [one_smul, leftFactor, rightFactor, matrixOf] using! hf.2 1
  · have hg := (rightGenerator (matrixFlowLieSubalgebra H hclosed) B c).val.property
    have hf := (mem_matrixFlowLieSubalgebra H hclosed _).mp hg
    simpa only [one_smul, leftFactor, rightFactor, matrixOf] using! hf.2 1

theorem residual_norm (U W : Mat) (hW : W ∈ unitary Mat) :
    ‖U * Wᴴ - 1‖ = ‖U - W‖ := by
  have hww : W * Wᴴ = 1 := (Unitary.mem_iff.mp hW).2
  have hid : U * Wᴴ - 1 = (U - W) * Wᴴ := by
    rw [sub_mul, hww]
  rw [hid]
  exact CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem hW)

/-- One refinement step is derived from the actual local subgroup log, the
internally constructed perfect bracket coordinates, and actual signed words.
The only approximation premise is the preceding level of the recursion. -/
theorem exists_refinement_data (H : Submonoid Mat)
    (hclosed : IsClosed (H : Set Mat)) (hunitary : (H : Set Mat) ⊆ unitary Mat)
    (hstar : ∀ U ∈ H, Uᴴ ∈ H)
    (hperfect : derived (matrixFlowLieSubalgebra H hclosed) = ⊤) :
    ∃ (F : ℕ) (D r : ℝ), 0 ≤ D ∧ 0 < r ∧
      ∀ (δ : ℝ) (N : ℕ), 0 ≤ δ → δ ≤ r → ApproxOn G H δ N →
        ApproxOn G H (D * δ * Real.sqrt δ) (F * N) := by
  let L := matrixFlowLieSubalgebra H hclosed
  have hL (X : Mat) (hX : X ∈ L) : Xᴴ = -X :=
    ((mem_matrixFlowLieSubalgebra H hclosed X).mp hX).1
  obtain ⟨h, A, B, c, C, M, hC, hM, hrep, hc, ha, hb⟩ :=
    exists_fixed_bounded_coordinates L hL
  obtain ⟨ε, hε, hhalf, hlog⟩ :=
    ClosedMatrixSubgroupLog.exists_local_log_mem H hclosed hunitary hstar
  let r := min (ε / 2) (PerfectCommutatorCorrection.correctionRadius h (2 * C) M)
  let D := wordCorrectionConstant h (2 * C) M
  have hD : 0 ≤ D := by
    unfold D wordCorrectionConstant PerfectCommutatorCorrection.correctionConstant
      PerfectCommutatorCorrection.factorConstant PerfectCommutatorCorrection.termConstant
    positivity
  have hr : 0 < r := lt_min (half_pos hε)
    (PerfectCommutatorCorrection.correctionRadius_pos h (by positivity) hM.le)
  refine ⟨4 * h + 1, D, r, hD, hr, ?_⟩
  intro δ N hδ hδr happ U hU
  obtain ⟨w, hwH, hwerr, hwlen⟩ := happ U hU
  have hwunit := hunitary hwH
  let R : Mat := U * (evaluateSigned w)ᴴ
  have hRH : R ∈ H := H.mul_mem hU (hstar _ hwH)
  have hRnorm : ‖R - 1‖ ≤ δ := by
    change ‖U * (evaluateSigned w)ᴴ - 1‖ ≤ δ
    rw [residual_norm U _ hwunit, norm_sub_rev]
    exact hwerr
  have hδeps : δ < ε := (hδr.trans (min_le_left _ _)).trans_lt (half_lt_self hε)
  have hRsmall : ‖R - 1‖ < ε := hRnorm.trans_lt hδeps
  have hRhalf : ‖R - 1‖ ≤ 1 / 2 := hRsmall.le.trans hhalf
  have hXmem : matrixLog R ∈ L := hlog R hRH hRsmall
  let X : derived L := ⟨⟨matrixLog R, hXmem⟩, by rw [hperfect]; trivial⟩
  have hnormX : ‖matrixOf L X‖ ≤ (3 / 2) * δ := by
    let := isStarNormal_of_mem_unitary (hunitary hRH)
    exact (norm_principalLog_le R hRhalf).trans (mul_le_mul_of_nonneg_left hRnorm (by norm_num))
  have hcoeff (i : Fin h) : |c X i| ≤ (2 * C) * δ :=
    (hc X i).trans ((mul_le_mul_of_nonneg_left hnormX hC.le).trans (by nlinarith))
  have hsmall : δ ≤ PerfectCommutatorCorrection.correctionRadius h (2 * C) M :=
    hδr.trans (min_le_right _ _)
  have hfactor (i : Fin h) := flow_factor_mem H hclosed (A i) (B i) (c X i)
  choose u huH huerr hulen using fun i => happ (leftFactor L (A i) (c X i)) (hfactor i).1
  choose v hvH hverr hvlen using fun i => happ (rightFactor L (B i) (c X i)) (hfactor i).2
  let d := finiteCorrectionWord u v
  have hdH : evaluateSigned d ∈ H := finiteCorrectionWord_mem H hstar u v huH hvH
  have heu (i : Fin h) :
      ‖PerfectCommutatorCorrection.leftFactor (operatorEquiv (matrixOf L (A i))) (c X i) -
        wordOperator (u i)‖ ≤ δ := by
    rw [← operator_leftFactor, norm_sub_rev, operator_word_error]
    exact huerr i
  have hev (i : Fin h) :
      ‖PerfectCommutatorCorrection.rightFactor (operatorEquiv (matrixOf L (B i))) (c X i) -
        wordOperator (v i)‖ ≤ δ := by
    rw [← operator_rightFactor, norm_sub_rev, operator_word_error]
    exact hverr i
  have hdapprox := signed_perfect_correction
    (fun i => operatorEquiv (matrixOf L (A i)))
    (fun i => operatorEquiv (matrixOf L (B i)))
    (fun i => operator_skew L hL (A i)) (fun i => operator_skew L hL (B i))
    (by positivity : 0 ≤ 2 * C) hM.le ha hb
    (operatorEquiv (matrixOf L X)) (c X) (operator_coordinates L A B (c X) X (hrep X))
    hδ hcoeff hsmall u v heu hev
  have hexp : NormedSpace.exp (matrixOf L X) = R := by
    let := isStarNormal_of_mem_unitary (hunitary hRH)
    exact exp_principalLog R (hRhalf.trans_lt (by norm_num))
  have hres : NormedSpace.exp (operatorEquiv (matrixOf L X)) * wordOperator w = operatorEquiv U := by
    rw [← operatorEquiv_exp, hexp]
    change operatorEquiv R * operatorEquiv (evaluateSigned w) = operatorEquiv U
    rw [← map_mul]
    congr 1
    dsimp [R]
    have hww : (evaluateSigned w)ᴴ * evaluateSigned w = 1 := (Unitary.mem_iff.mp hwunit).1
    rw [mul_assoc, hww, mul_one]
  refine ⟨w ++ d, ?_, ?_, append_correction_length w u v N hwlen hulen hvlen⟩
  · rw [evaluateSigned_append]
    exact H.mul_mem hdH hwH
  · rw [← operator_word_error]
    rw [append_correction_error w d (operatorEquiv U) (operatorEquiv (matrixOf L X)) hres]
    exact hdapprox

end
end AdditiveDichotomyRebuild.PerfectNativeWordApproximation
