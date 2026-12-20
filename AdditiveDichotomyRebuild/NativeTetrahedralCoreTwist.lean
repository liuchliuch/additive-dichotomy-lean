import AdditiveDichotomyRebuild.NativeTetrahedralAlignedBlockCores
import AdditiveDichotomyRebuild.NativeTetrahedralPerfectLift

/-! A physical action agreeing projectively with a tetrahedral Clifford
on the actual perfect core differs by a permutation-invariant factor. -/
namespace AdditiveDichotomyRebuild.NativeTetrahedral.BlockAlignment

open GateSemantics ProjectiveTower FiniteMomentCommutant NativeLocalFrameDescent
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective

noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem cliffordTwist_of_projective_tetrahedral_core_conjugacy
    {G : Type*} [Group G] [Group.IsPerfect G] {n : ℕ} (hn : 4 ≤ n)
    (ρ : G →* AmbientGroup n) (hρ : ∀ g, Fixed (matrixValue ρ g))
    (hdim : Module.finrank ℂ (commutant (matrixRepresentation ρ)) = 12)
    {A W : QubitMatrix n} (hA : GateSemantics.IsUnitary A) (hW : IsCliffordUnitary W)
    (hWfixed : Fixed W)
    (hmatch : ∀ g, project (conjugationHom (toMatrixUnit A hA) (ρ g)) =
      project (conjugationHom (toMatrixUnit W hW.choose) (ρ g))) :
    PermInvariantCliffordTwist A := by
  let a := toMatrixUnit A hA
  let w := toMatrixUnit W hW.choose
  let t := w⁻¹ * a
  have hprojective (g : G) : Commute (project t) (project (ρ g)) := by
    have h := hmatch g
    change project (a * ρ g * a⁻¹) = project (w * ρ g * w⁻¹) at h
    simp only [map_mul,map_inv] at h
    change project (w⁻¹ * a) * project (ρ g) = project (ρ g) * project (w⁻¹ * a)
    simp only [map_mul,map_inv]
    calc
      _ = (project w)⁻¹ * (project a * project (ρ g) * (project a)⁻¹) * project a := by group
      _ = (project w)⁻¹ * (project w * project (ρ g) * (project w)⁻¹) * project a := by rw [h]
      _ = _ := by group
  have ht : (t : QubitMatrix n) ∈ gaugeSpan n := by
    rw [← coreCommutant_eq_gaugeSpan ρ hρ
      (hdim.trans (gaugeSpan_finrank_eq_twelve_of_core hn ρ hρ hdim).symm)]
    exact (mem_coreCommutant_iff ρ _).mpr (fun g =>
      (commute_of_perfect_projective_commute ρ t hprojective g).symm)
  refine ⟨(t : QubitMatrix n), W, ?_, hW, fun σ =>
    (commute_of_mem_gaugeSpan (fixed_physicalPermutation σ) ht).symm⟩
  rw [← (commute_of_mem_gaugeSpan hWfixed ht).eq]
  have hfactor : a = w * t := by simp [t]
  exact congrArg (fun u : AmbientGroup n => (u : QubitMatrix n)) hfactor

end
end AdditiveDichotomyRebuild.NativeTetrahedral.BlockAlignment
