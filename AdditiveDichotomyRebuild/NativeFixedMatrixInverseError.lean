import AdditiveDichotomyRebuild.NativeLocalMatrixLogCoordinates
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Local inverse stability for a fixed nonsingular matrix, obtained
directly from Mathlib's first-order inverse estimate. Both the radius
and Lipschitz constant are internally selected from the actual matrix. -/
namespace AdditiveDichotomyRebuild.NativeFixedMatrixInverseError
open NativeLocalMatrixLog
open scoped Topology Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

theorem unit_inverse_local_bound {R : Type*} [NormedRing R] [HasSummableGeomSeries R]
    [Nontrivial R] (u : Rˣ) :
    ∃ C : ℝ, 0<C ∧ ∃ r : ℝ, 0<r ∧ ∀ B : R, ‖B-u‖<r →
      IsUnit B ∧ ‖Ring.inverse B-(↑u⁻¹:R)‖ ≤ C*‖B-u‖ := by
  obtain ⟨C,hC,hbound⟩ := (NormedRing.inverse_add_norm_diff_first_order u).exists_pos
  obtain ⟨r,hr,hlocal⟩ := Metric.eventually_nhds_iff.mp hbound.bound
  have hinv : 0 < ‖(↑u⁻¹:R)‖⁻¹ := inv_pos.mpr (Units.norm_pos u⁻¹)
  refine ⟨C,hC,min r ‖(↑u⁻¹:R)‖⁻¹,lt_min hr hinv,?_⟩
  intro B hB
  refine ⟨(u.ofNearby B (hB.trans_le (min_le_right _ _))).isUnit,?_⟩
  have ht := hlocal (y := B-(u:R)) (by simpa only [dist_zero_right] using
    (hB.trans_le (min_le_left _ _)))
  have he : (u:R)+(B-(u:R)) = B := by abel
  rw [he] at ht
  simpa only [norm_norm] using ht

theorem matrix_inverse_local_bound {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (A : Matrix ι ι ℂ) (hA : A.det ≠ 0) :
    ∃ C : ℝ, 0<C ∧ ∃ r : ℝ, 0<r ∧ ∀ B : Matrix ι ι ℂ,
      operatorNorm (B-A)<r → B.det ≠ 0 ∧
        operatorNorm (B⁻¹-A⁻¹) ≤ C*operatorNorm (B-A) := by
  have hu : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr hA)
  obtain ⟨u,rfl⟩ := hu
  obtain ⟨C,hC,r,hr,hbound⟩ := unit_inverse_local_bound u
  refine ⟨C,hC,r,hr,?_⟩
  intro B hB
  obtain ⟨hunit,herror⟩ := hbound B hB
  refine ⟨((Matrix.isUnit_iff_isUnit_det B).mp hunit).ne_zero,?_⟩
  change ‖B⁻¹-(u:Matrix ι ι ℂ)⁻¹‖ ≤ C*‖B-u‖
  rw [Matrix.nonsing_inv_eq_ringInverse,Matrix.nonsing_inv_eq_ringInverse,Ring.inverse_unit]
  exact herror

end
end AdditiveDichotomyRebuild.NativeFixedMatrixInverseError
