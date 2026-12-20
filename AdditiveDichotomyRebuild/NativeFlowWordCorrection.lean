import AdditiveDichotomyRebuild.NativeFlowWordBracketPreprocessing
import AdditiveDichotomyRebuild.PerfectNativeWordApproximationStep

/-! The source exponential factors use the literal logs and inverse-Gram
coordinates computed by the finite precision programs. -/
namespace AdditiveDichotomyRebuild.NativeFlowWordCorrection

open GateSemantics PositiveWordSubstitution NativeLocalMatrixLog ClosedMatrixFlowLie
  NativeWordBracketCoordinates NativeEffectiveWordBracketPreprocessing
  NativeFlowWordBracketPreprocessing SignedWordCommutatorStability SignedWordPerfectCorrection
  PerfectNativeWordApproximation
open DerivedMatrixCommutatorCorrection (operatorEquiv operatorEquiv_norm operatorEquiv_exp operatorEquiv_real_smul)
open scoped BigOperators Matrix Matrix.Norms.L2Operator

attribute [local instance] LieRing.ofAssociativeRing
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

variable {G : GateLibrary} {n : ℕ} {H : Submonoid (QubitMatrix n)}
  {hclosed : IsClosed (H : Set (QubitMatrix n))}
local notation "Mat" => QubitMatrix n
local notation "Prep" => FlowPreprocessing G n H hclosed

def leftLog (p : Prep) (i : Fin p.size) : Mat := matrixLog (evaluateSigned (p.left i))
def rightLog (p : Prep) (i : Fin p.size) : Mat := matrixLog (evaluateSigned (p.right i))

def coordinate (p : Prep) (X : Mat) : Fin p.size → ℝ :=
  gramCoordinate (fun i => wordLogBracket (p.left i) (p.right i)) X

def gramBound (p : Prep) : ℝ := gramCoordinateBound (fun i => wordLogBracket (p.left i) (p.right i))

theorem gramBound_pos (p : Prep) : 0 < gramBound p := gramCoordinateBound_pos _

theorem coordinate_error (p : Prep) (X Y : Mat) (i : Fin p.size) :
    |coordinate p X i - coordinate p Y i| ≤ gramBound p * ‖X - Y‖ := by
  let f := gramCoordinateLinear (fun i => wordLogBracket (p.left i) (p.right i)) i
  have he : coordinate p X i - coordinate p Y i = coordinate p (X - Y) i := by
    simpa only [f, gramCoordinateLinear_apply, coordinate] using (f.map_sub X Y).symm
  rw [he]
  exact gramCoordinate_bound _ _ _

def leftFactor (p : Prep) (X : Mat) (i : Fin p.size) : Mat :=
  NormedSpace.exp (Real.sqrt |coordinate p X i| • leftLog p i)

def rightFactor (p : Prep) (X : Mat) (i : Fin p.size) : Mat :=
  NormedSpace.exp (PerfectCommutatorCorrection.signedRoot (coordinate p X i) • rightLog p i)

theorem leftFactor_mem (p : Prep) (X : Mat) (i : Fin p.size) : leftFactor p X i ∈ H :=
  ((mem_matrixFlowLieSubalgebra H hclosed _).mp (p.left_log_mem i)).2 _

theorem rightFactor_mem (p : Prep) (X : Mat) (i : Fin p.size) : rightFactor p X i ∈ H :=
  ((mem_matrixFlowLieSubalgebra H hclosed _).mp (p.right_log_mem i)).2 _

theorem leftLog_norm (p : Prep) (i : Fin p.size) : ‖leftLog p i‖ ≤ 3 / 4 := by
  let := isStarNormal_of_mem_unitary (Unitary.mem_iff.mpr (evaluateSigned_isUnitary (p.left i)))
  have hnear := p.left_near i
  rw [operatorNorm_eq] at hnear
  exact (norm_principalLog_le _ hnear).trans (by linarith)

theorem rightLog_norm (p : Prep) (i : Fin p.size) : ‖rightLog p i‖ ≤ 3 / 4 := by
  let := isStarNormal_of_mem_unitary (Unitary.mem_iff.mpr (evaluateSigned_isUnitary (p.right i)))
  have hnear := p.right_near i
  rw [operatorNorm_eq] at hnear
  exact (norm_principalLog_le _ hnear).trans (by linarith)

private theorem operator_skew_of_flow (A : Mat) (hA : A ∈ matrixFlowLieSubalgebra H hclosed) :
    operatorEquiv A ∈ skewAdjoint (WeakCompressionBounds.Operator (Bits n)) := by
  apply skewAdjoint.mem_iff.mpr
  rw [← map_star, ← map_neg]
  exact congrArg operatorEquiv ((mem_matrixFlowLieSubalgebra H hclosed A).mp hA).1

theorem operator_leftFactor (p : Prep) (X : Mat) (i : Fin p.size) :
    operatorEquiv (leftFactor p X i) =
      PerfectCommutatorCorrection.leftFactor (operatorEquiv (leftLog p i)) (coordinate p X i) := by
  rw [leftFactor, operatorEquiv_exp, operatorEquiv_real_smul]
  rfl

theorem operator_rightFactor (p : Prep) (X : Mat) (i : Fin p.size) :
    operatorEquiv (rightFactor p X i) =
      PerfectCommutatorCorrection.rightFactor (operatorEquiv (rightLog p i)) (coordinate p X i) := by
  rw [rightFactor, operatorEquiv_exp, operatorEquiv_real_smul]
  rfl

theorem operator_coordinates (p : Prep) (X : Mat) (hX : X ∈ matrixFlowLieSubalgebra H hclosed) :
    operatorEquiv X = ∑ i, coordinate p X i • GroupCommutatorBounds.bracket
      (operatorEquiv (leftLog p i)) (operatorEquiv (rightLog p i)) := by
  conv_lhs => rw [← reconstruct p.toPreprocessing X hX, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change operatorEquiv (coordinate p X i • (leftLog p i * rightLog p i - rightLog p i * leftLog p i)) = _
  rw [operatorEquiv_real_smul, map_sub, map_mul, map_mul]
  rfl

def coordinateConstant (p : Prep) : ℝ := 2 * gramBound p

theorem coordinateConstant_pos (p : Prep) : 0 < coordinateConstant p :=
  mul_pos (by norm_num) (gramBound_pos p)

def constant (p : Prep) : ℝ := wordCorrectionConstant p.size (coordinateConstant p) (3 / 4)

theorem constant_nonneg (p : Prep) : 0 ≤ constant p := by
  have hc := (coordinateConstant_pos p).le
  unfold constant wordCorrectionConstant PerfectCommutatorCorrection.correctionConstant
    PerfectCommutatorCorrection.factorConstant PerfectCommutatorCorrection.termConstant
  positivity

def localRadius (hunitary : (H : Set Mat) ⊆ unitary Mat)
    (hstar : ∀ U ∈ H, Uᴴ ∈ H)
    (hclosed : IsClosed (H : Set Mat)) : ℝ :=
  Classical.choose (ClosedMatrixSubgroupLog.exists_local_log_mem H hclosed hunitary hstar)

theorem localRadius_spec (hunitary : (H : Set Mat) ⊆ unitary Mat)
    (hstar : ∀ U ∈ H, Uᴴ ∈ H)
    (hclosed : IsClosed (H : Set Mat)) :
    0 < localRadius hunitary hstar hclosed ∧ localRadius hunitary hstar hclosed ≤ 1 / 2 ∧
    ∀ U ∈ H, ‖U - 1‖ < localRadius hunitary hstar hclosed →
      matrixLog U ∈ matrixFlowLieSubalgebra H hclosed :=
  Classical.choose_spec (ClosedMatrixSubgroupLog.exists_local_log_mem H hclosed hunitary hstar)

/-- The coefficient cap keeps the two times in the range of the fixed-word
numerical exponential, with a margin for rounding. -/
def radius (hunitary : (H : Set Mat) ⊆ unitary Mat)
    (hstar : ∀ U ∈ H, Uᴴ ∈ H) (p : Prep) : ℝ :=
  min (localRadius hunitary hstar hclosed / 2)
    (min (PerfectCommutatorCorrection.correctionRadius p.size (coordinateConstant p) (3 / 4))
      (1 / (4 * (coordinateConstant p + 1))))

theorem radius_pos (hunitary : (H : Set Mat) ⊆ unitary Mat)
    (hstar : ∀ U ∈ H, Uᴴ ∈ H) (p : Prep) :
    0 < radius hunitary hstar p := by
  have hc := coordinateConstant_pos p
  exact lt_min (half_pos (localRadius_spec hunitary hstar hclosed).1)
    (lt_min (PerfectCommutatorCorrection.correctionRadius_pos _ hc.le (by norm_num)) (by positivity))

theorem radius_le_chart_half (hunitary : (H : Set Mat) ⊆ unitary Mat)
    (hstar : ∀ U ∈ H, Uᴴ ∈ H) (p : Prep) :
    radius hunitary hstar p ≤ localRadius hunitary hstar hclosed / 2 := min_le_left _ _

theorem radius_le_analytic (hunitary : (H : Set Mat) ⊆ unitary Mat)
    (hstar : ∀ U ∈ H, Uᴴ ∈ H) (p : Prep) :
    radius hunitary hstar p ≤
      PerfectCommutatorCorrection.correctionRadius p.size (coordinateConstant p) (3 / 4) :=
  (min_le_right _ _).trans (min_le_left _ _)

theorem radius_coefficient_cap (hunitary : (H : Set Mat) ⊆ unitary Mat)
    (hstar : ∀ U ∈ H, Uᴴ ∈ H)
    (p : Prep) {δ : ℝ} (hδ : 0 ≤ δ)
    (hδr : δ ≤ radius hunitary hstar p) : coordinateConstant p * δ ≤ 1 / 4 := by
  have hc := coordinateConstant_pos p
  have hbound : δ ≤ 1 / (4 * (coordinateConstant p + 1)) :=
    hδr.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hm := (le_div_iff₀ (by positivity : 0 < 4 * (coordinateConstant p + 1))).mp hbound
  nlinarith

def residual (U : Mat) (w : SignedWord G n) : Mat := U * (evaluateSigned w)ᴴ

theorem residual_mem (hstar : ∀ U ∈ H, Uᴴ ∈ H)
    (U : Mat) (w : SignedWord G n) (hU : U ∈ H) (hw : evaluateSigned w ∈ H) :
    residual U w ∈ H := H.mul_mem hU (hstar _ hw)

theorem residual_log_data (hunitary : (H : Set Mat) ⊆ unitary Mat)
    (hstar : ∀ U ∈ H, Uᴴ ∈ H)
    (p : Prep) (U : Mat) (w : SignedWord G n)
    (hU : U ∈ H) (hw : evaluateSigned w ∈ H) {δ : ℝ}
    (hδr : δ ≤ radius hunitary hstar p) (hwErr : ‖evaluateSigned w - U‖ ≤ δ) :
    ‖residual U w - 1‖ ≤ δ ∧ ‖residual U w - 1‖ ≤ 1 / 2 ∧
      matrixLog (residual U w) ∈ matrixFlowLieSubalgebra H hclosed ∧
      ‖matrixLog (residual U w)‖ ≤ (3 / 2) * δ ∧
      ∀ i, |coordinate p (matrixLog (residual U w)) i| ≤ coordinateConstant p * δ := by
  obtain ⟨hr0, hrHalf, hchart⟩ := localRadius_spec hunitary hstar hclosed
  have hR := residual_mem hstar U w hU hw
  have hclose : ‖residual U w - 1‖ ≤ δ := by
    rw [residual, residual_norm U _ (hunitary hw), norm_sub_rev]
    exact hwErr
  have hsmall := hclose.trans_lt
    ((hδr.trans (radius_le_chart_half hunitary hstar p)).trans_lt (half_lt_self hr0))
  have hhalf := hsmall.le.trans hrHalf
  let := isStarNormal_of_mem_unitary (hunitary hR)
  have hlognorm : ‖matrixLog (residual U w)‖ ≤ (3 / 2) * δ :=
    (norm_principalLog_le _ hhalf).trans (mul_le_mul_of_nonneg_left hclose (by norm_num))
  refine ⟨hclose, hhalf, hchart _ hR hsmall, hlognorm, ?_⟩
  intro i
  apply (gramCoordinate_bound _ _ _).trans
  have hp := (gramBound_pos p).le
  have hδ : 0 ≤ δ := (norm_nonneg _).trans hwErr
  change gramBound p * ‖matrixLog (residual U w)‖ ≤ coordinateConstant p * δ
  calc
    _ ≤ gramBound p * ((3 / 2) * δ) := mul_le_mul_of_nonneg_left hlognorm hp
    _ ≤ gramBound p * (2 * δ) := mul_le_mul_of_nonneg_left (by linarith) hp
    _ = _ := by unfold coordinateConstant; ring

theorem residual_coefficients_small (hunitary : (H : Set Mat) ⊆ unitary Mat)
    (hstar : ∀ U ∈ H, Uᴴ ∈ H) (p : Prep) (U : Mat) (w : SignedWord G n)
    (hU : U ∈ H) (hw : evaluateSigned w ∈ H) {δ : ℝ}
    (hδr : δ ≤ radius hunitary hstar p) (hwErr : ‖evaluateSigned w - U‖ ≤ δ)
    (i : Fin p.size) : |coordinate p (matrixLog (residual U w)) i| ≤ 1 / 4 := by
  have hδ : 0 ≤ δ := (norm_nonneg _).trans hwErr
  exact ((residual_log_data hunitary hstar p U w hU hw hδr hwErr).2.2.2.2 i).trans
    (radius_coefficient_cap hunitary hstar p hδ hδr)

theorem residual_times_small (hunitary : (H : Set Mat) ⊆ unitary Mat)
    (hstar : ∀ U ∈ H, Uᴴ ∈ H)
    (p : Prep) (U : Mat) (w : SignedWord G n)
    (hU : U ∈ H) (hw : evaluateSigned w ∈ H) {δ : ℝ}
    (hδr : δ ≤ radius hunitary hstar p) (hwErr : ‖evaluateSigned w - U‖ ≤ δ)
    (i : Fin p.size) :
    let c := coordinate p (matrixLog (residual U w)) i
    Real.sqrt |c| ≤ 1 / 2 ∧ |PerfectCommutatorCorrection.signedRoot c| ≤ 1 / 2 := by
  dsimp only
  have hc := residual_coefficients_small hunitary hstar p U w hU hw hδr hwErr i
  have hs : Real.sqrt |coordinate p (matrixLog (residual U w)) i| ≤ 1 / 2 := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · norm_num
    · convert hc using 1; norm_num
  exact ⟨hs, by simpa only [PerfectCommutatorCorrection.abs_signedRoot] using hs⟩

/-- One refinement works with the concrete output words of the preceding
recursion level, allowing its numerical margin in the same bound `δ`. -/
theorem refine_correct (hunitary : (H : Set Mat) ⊆ unitary Mat)
    (hstar : ∀ U ∈ H, Uᴴ ∈ H)
    (p : Prep) (U : Mat) (w : SignedWord G n)
    (hU : U ∈ H) (hw : evaluateSigned w ∈ H) {δ : ℝ} {N : ℕ}
    (hδr : δ ≤ radius hunitary hstar p) (hwErr : ‖evaluateSigned w - U‖ ≤ δ)
    (u v : Fin p.size → SignedWord G n)
    (hu : ∀ i, evaluateSigned (u i) ∈ H) (hv : ∀ i, evaluateSigned (v i) ∈ H)
    (heu : ∀ i, ‖evaluateSigned (u i) - leftFactor p (matrixLog (residual U w)) i‖ ≤ δ)
    (hev : ∀ i, ‖evaluateSigned (v i) - rightFactor p (matrixLog (residual U w)) i‖ ≤ δ)
    (hwl : w.length ≤ N) (hul : ∀ i, (u i).length ≤ N) (hvl : ∀ i, (v i).length ≤ N) :
    evaluateSigned (w ++ finiteCorrectionWord u v) ∈ H ∧
      ‖evaluateSigned (w ++ finiteCorrectionWord u v) - U‖ ≤ constant p * δ * Real.sqrt δ ∧
      (w ++ finiteCorrectionWord u v).length ≤ (4 * p.size + 1) * N := by
  let X := matrixLog (residual U w)
  have hδ : 0 ≤ δ := (norm_nonneg _).trans hwErr
  obtain ⟨_, hRhalf, hXmem, _, hc⟩ := residual_log_data hunitary hstar p U w hU hw hδr hwErr
  have heu' (i : Fin p.size) :
      ‖PerfectCommutatorCorrection.leftFactor (operatorEquiv (leftLog p i))
        (coordinate p X i) - wordOperator (u i)‖ ≤ δ := by
    rw [← operator_leftFactor, norm_sub_rev, operator_word_error]
    exact heu i
  have hev' (i : Fin p.size) :
      ‖PerfectCommutatorCorrection.rightFactor (operatorEquiv (rightLog p i))
        (coordinate p X i) - wordOperator (v i)‖ ≤ δ := by
    rw [← operator_rightFactor, norm_sub_rev, operator_word_error]
    exact hev i
  have hd := signed_perfect_correction
    (fun i => operatorEquiv (leftLog p i)) (fun i => operatorEquiv (rightLog p i))
    (fun i => operator_skew_of_flow _ (p.left_log_mem i))
    (fun i => operator_skew_of_flow _ (p.right_log_mem i)) (coordinateConstant_pos p).le (by norm_num)
    (fun i => (operatorEquiv_norm _).le.trans (leftLog_norm p i))
    (fun i => (operatorEquiv_norm _).le.trans (rightLog_norm p i))
    (operatorEquiv X) (coordinate p X) (operator_coordinates p X hXmem)
    hδ hc (hδr.trans (radius_le_analytic hunitary hstar p)) u v heu' hev'
  have hR := residual_mem hstar U w hU hw
  let := isStarNormal_of_mem_unitary (hunitary hR)
  have hexp : NormedSpace.exp X = residual U w := exp_principalLog _ (hRhalf.trans_lt (by norm_num))
  have hres : NormedSpace.exp (operatorEquiv X) * wordOperator w = operatorEquiv U := by
    rw [← operatorEquiv_exp, hexp]
    change operatorEquiv (residual U w) * operatorEquiv (evaluateSigned w) = operatorEquiv U
    rw [← map_mul]
    congr 1
    unfold residual
    rw [mul_assoc, (evaluateSigned_isUnitary w).1, mul_one]
  refine ⟨?_, ?_, append_correction_length w u v N hwl hul hvl⟩
  · rw [evaluateSigned_append]
    exact H.mul_mem (finiteCorrectionWord_mem H hstar u v hu hv) hw
  · rw [← operator_word_error, append_correction_error w _ (operatorEquiv U) (operatorEquiv X) hres]
    exact hd

end
end AdditiveDichotomyRebuild.NativeFlowWordCorrection
