import AdditiveDichotomyRebuild.ClosedMatrixSubgroupLogIsolation
import AdditiveDichotomyRebuild.ClosedMatrixSubgroupProductChart

/-! The actual principal-log chart of a closed unitary matrix subgroup.
The subgroup is represented as a closed matrix submonoid consisting of unitaries
and closed under adjoints. Local logarithm membership is a conclusion. -/
namespace AdditiveDichotomyRebuild.ClosedMatrixSubgroupLog

noncomputable section
open ClosedMatrixFlowLie ClosedMatrixSubgroupProductChart NativeLocalMatrixLog
open scoped Matrix Matrix.Norms.L2Operator
attribute [local instance] LieRing.ofAssociativeRing
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local instance : NormedAlgebra ℚ (Matrix ι ι ℂ) := .restrictScalars ℚ ℂ _

/-- A closed unitary subgroup is, near identity, covered by exponentials of its
actual flow Lie algebra, with an arbitrarily small Lie coordinate. -/
theorem exists_small_flow_coordinates (H : Submonoid (Matrix ι ι ℂ))
    (hclosed : IsClosed (H : Set (Matrix ι ι ℂ)))
    (hunitary : (H : Set (Matrix ι ι ℂ)) ⊆ unitary (Matrix ι ι ℂ))
    (hstar : ∀ U ∈ H, Uᴴ ∈ H) (r : ℝ) (hr : 0 < r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ U ∈ H, ‖U - 1‖ < δ →
      ∃ X : Matrix ι ι ℂ, X ∈ matrixFlowLieSubalgebra H hclosed ∧ ‖X‖ < r ∧
        NormedSpace.exp X = U := by
  obtain ⟨N, hcomp⟩ := (matrixFlowLieSubalgebra H hclosed).toSubmodule.exists_isCompl
  obtain ⟨ε, hε, hisolated⟩ :=
    complement_exp_isolated H hclosed hunitary hstar N hcomp.disjoint
  obtain ⟨δ, hδ, hchart⟩ := exists_small_product_coordinates
    (matrixFlowLieSubalgebra H hclosed).toSubmodule N hcomp (lt_min hε hr)
  refine ⟨δ, hδ, ?_⟩
  intro U hU hsmall
  obtain ⟨X, Y, hX, hY, hprod⟩ := hchart U hsmall
  have hflow := (mem_matrixFlowLieSubalgebra H hclosed (X : Matrix ι ι ℂ)).mp X.property
  have hnegative : NormedSpace.exp (-(X : Matrix ι ι ℂ)) ∈ H := by
    simpa only [neg_one_smul] using hflow.2 (-1)
  have hcancel : NormedSpace.exp (-(X : Matrix ι ι ℂ)) * NormedSpace.exp (X : Matrix ι ι ℂ) = 1 := by
    rw [← NormedSpace.exp_add_of_commute (Commute.refl (X : Matrix ι ι ℂ)).neg_left]
    simp
  have heY : NormedSpace.exp (Y : Matrix ι ι ℂ) =
      NormedSpace.exp (-(X : Matrix ι ι ℂ)) * U := by
    rw [← hprod, ← mul_assoc, hcancel, one_mul]
  have hYzero : (Y : Matrix ι ι ℂ) = 0 := hisolated Y Y.property
    (hY.trans_le (min_le_left _ _)) (heY ▸ H.mul_mem hnegative hU)
  refine ⟨X, X.property, hX.trans_le (min_le_right _ _), ?_⟩
  simpa only [hYzero, NormedSpace.exp_zero, mul_one] using hprod

/-- Principal local logarithms of sufficiently small elements of an actual
closed unitary matrix subgroup belong to its actual flow Lie algebra.
The radius, complement isolation, inverse chart and log uniqueness are all
proved internally. The norm is the Hilbert operator norm. -/
theorem exists_local_log_mem (H : Submonoid (Matrix ι ι ℂ))
    (hclosed : IsClosed (H : Set (Matrix ι ι ℂ)))
    (hunitary : (H : Set (Matrix ι ι ℂ)) ⊆ unitary (Matrix ι ι ℂ))
    (hstar : ∀ U ∈ H, Uᴴ ∈ H) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧ ∀ U ∈ H, ‖U - 1‖ < ε →
      matrixLog U ∈ matrixFlowLieSubalgebra H hclosed := by
  obtain ⟨r, hr, hinj⟩ := exists_exp_injective_ball (ι := ι)
  obtain ⟨δ, hδ, hcoord⟩ := exists_small_flow_coordinates H hclosed hunitary hstar r hr
  refine ⟨min δ (min (1 / 2) (r / 2)), lt_min hδ (lt_min (by norm_num) (half_pos hr)),
    (min_le_right _ _).trans (min_le_left _ _), ?_⟩
  intro U hU hsmall
  have hδU : ‖U - 1‖ < δ := hsmall.trans_le (min_le_left _ _)
  have hhalf : ‖U - 1‖ < 1 / 2 :=
    hsmall.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hrU : ‖U - 1‖ < r / 2 :=
    hsmall.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨X, hXL, hX, hexp⟩ := hcoord U hU hδU
  let := isStarNormal_of_mem_unitary (hunitary hU)
  have hlognorm : ‖matrixLog U‖ < r := by
    have hn := norm_principalLog_le U hhalf.le
    change ‖matrixLog U‖ ≤ (3 / 2) * ‖U - 1‖ at hn
    linarith
  have hexplog : NormedSpace.exp (matrixLog U) = U :=
    exp_principalLog U (hhalf.trans (by norm_num))
  have heq : matrixLog U = X := hinj
    (by simpa only [Metric.mem_ball, dist_zero_right] using hlognorm)
    (by simpa only [Metric.mem_ball, dist_zero_right] using hX)
    (hexplog.trans hexp.symm)
  exact heq ▸ hXL

/-- The same closed subgroup chart, directly for Mathlib's actual log series. -/
theorem exists_local_normedSpace_log_flow (H : Submonoid (Matrix ι ι ℂ))
    (hclosed : IsClosed (H : Set (Matrix ι ι ℂ)))
    (hunitary : (H : Set (Matrix ι ι ℂ)) ⊆ unitary (Matrix ι ι ℂ))
    (hstar : ∀ U ∈ H, Uᴴ ∈ H) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ U ∈ H, ‖U - 1‖ < ε →
      (NormedSpace.log U)ᴴ = -NormedSpace.log U ∧
      ∀ t : ℝ, NormedSpace.exp (t • NormedSpace.log U) ∈ H := by
  obtain ⟨ε, hε, hhalf, hchart⟩ := exists_local_log_mem H hclosed hunitary hstar
  refine ⟨ε, hε, ?_⟩
  intro U hU hsmall
  have hm := (mem_matrixFlowLieSubalgebra H hclosed _).mp (hchart U hU hsmall)
  let := isStarNormal_of_mem_unitary (hunitary hU)
  have he : matrixLog U = NormedSpace.log U :=
    principalLog_eq_normedSpace_log U (hsmall.le.trans hhalf)
  simpa only [he] using hm

end
end AdditiveDichotomyRebuild.ClosedMatrixSubgroupLog
