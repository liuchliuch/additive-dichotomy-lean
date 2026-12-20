import AdditiveDichotomyRebuild.ClosedMatrixSubgroupLog

/-! Continuity and local inversion for actual principal matrix logarithms, used
for selecting a basis from logarithms of evaluated signed words. -/
namespace AdditiveDichotomyRebuild.ClosedMatrixWordLogBasis

noncomputable section
open Filter NativeLocalMatrixLog ClosedMatrixSubgroupProductChart
open scoped Topology Matrix Matrix.Norms.L2Operator
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local instance : NormedAlgebra ℚ (Matrix ι ι ℂ) := .restrictScalars ℚ ℂ _

/-- Continuity of the actual principal log on the unitary half-ball, obtained
from CFC with one fixed compact spectral disk. -/
theorem continuousOn_matrixLog_half :
    ContinuousOn (matrixLog : Matrix ι ι ℂ → Matrix ι ι ℂ)
      {U | U ∈ unitary (Matrix ι ι ℂ) ∧ ‖U - 1‖ < 1 / 2} := by
  have hspec : ∀ U ∈ {U : Matrix ι ι ℂ | U ∈ unitary (Matrix ι ι ℂ) ∧ ‖U - 1‖ < 1 / 2},
      spectrum ℂ U ⊆ Metric.closedBall (1 : ℂ) (1 / 2) := by
    intro U hU z hz
    let := isStarNormal_of_mem_unitary hU.1
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact (spectrum_sub_one_norm_le U hz).trans hU.2.le
  have hlog : ContinuousOn Complex.log (Metric.closedBall (1 : ℂ) (1 / 2)) := by
    apply continuousOn_id.clog
    intro z hz
    have hh : ‖z - 1‖ < 1 := (by simpa only [Metric.mem_closedBall, dist_eq_norm] using hz :
      ‖z - 1‖ ≤ 1 / 2).trans_lt (by norm_num)
    simpa only [add_sub_cancel, id_eq] using Complex.mem_slitPlane_of_norm_lt_one hh
  exact continuousOn_id.cfc' (isCompact_closedBall (1 : ℂ) (1 / 2)) Complex.log hspec
    (fun _ hU => isStarNormal_of_mem_unitary hU.1) hlog

/-- Uniform local inversion on small skew-Hermitian coordinates, with any
requested upper bound on the distance of the exponential from identity. -/
theorem exists_small_log_exp (ε : ℝ) (hε : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∀ X : Matrix ι ι ℂ, Xᴴ = -X → ‖X‖ < d →
      ‖NormedSpace.exp X - 1‖ < ε ∧ matrixLog (NormedSpace.exp X) = X := by
  obtain ⟨r, hr, hinj⟩ := exists_exp_injective_ball (ι := ι)
  have ht : ContinuousAt (NormedSpace.exp : Matrix ι ι ℂ → Matrix ι ι ℂ) 0 :=
    NormedSpace.exp_continuous.continuousAt
  obtain ⟨d, hd, hde⟩ := Metric.continuousAt_iff.mp ht
    (min ε (min (1 / 2) (r / 2))) (lt_min hε (lt_min (by norm_num) (half_pos hr)))
  refine ⟨min d r, lt_min hd hr, ?_⟩
  intro X hX hsmall
  have he : ‖NormedSpace.exp X - 1‖ < min ε (min (1 / 2) (r / 2)) := by
    simpa only [NormedSpace.exp_zero, dist_eq_norm, sub_zero] using
      hde (by simpa only [dist_zero_right] using hsmall.trans_le (min_le_left _ _))
  have hhalf : ‖NormedSpace.exp X - 1‖ < 1 / 2 :=
    he.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hrsmall : ‖NormedSpace.exp X - 1‖ < r / 2 :=
    he.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hu : NormedSpace.exp X ∈ unitary (Matrix ι ι ℂ) :=
    NormedSpace.exp_mem_unitary_of_mem_skewAdjoint hX
  let := isStarNormal_of_mem_unitary hu
  have hlog : ‖matrixLog (NormedSpace.exp X)‖ < r := by
    have hb := norm_principalLog_le (NormedSpace.exp X) hhalf.le
    change ‖matrixLog (NormedSpace.exp X)‖ ≤ (3 / 2) * ‖NormedSpace.exp X - 1‖ at hb
    linarith
  refine ⟨he.trans_le (min_le_left _ _), hinj ?_ ?_ ?_⟩
  · simpa only [Metric.mem_ball, dist_zero_right] using hlog
  · simpa only [Metric.mem_ball, dist_zero_right] using hsmall.trans_le (min_le_right _ _)
  · exact exp_principalLog (NormedSpace.exp X) (hhalf.trans (by norm_num))

end
end AdditiveDichotomyRebuild.ClosedMatrixWordLogBasis
