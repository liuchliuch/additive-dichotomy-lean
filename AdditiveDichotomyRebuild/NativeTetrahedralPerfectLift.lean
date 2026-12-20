import AdditiveDichotomyRebuild.NativeTetrahedralBinaryGroup
import AdditiveDichotomyRebuild.NativeCanonicalWeilTypesPerfect

/-! On odd widths the canonical lift of the sum-zero unitary subgroup
commutes with the collective tetrahedral action once its projective
action centralizes the two collective Pauli labels and the cyclic rotation. -/
namespace AdditiveDichotomyRebuild.NativeTetrahedral.BlockAlignment

open GateSemantics ProjectiveTower
open PauliSamplingCoordinates TensorFrameReflection
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective
open CFSG.LieType.Steinberg

noncomputable section
set_option backward.isDefEq.respectTransparency false

private theorem project_ker_le_center {n : ℕ} :
    (project (ι := Bits n)).ker ≤ Subgroup.center (AmbientGroup n) := by
  intro U hU
  obtain ⟨c,hc⟩ := (project_eq_iff U 1).mp (by simpa using hU)
  rw [hc,mul_one]
  exact Subgroup.mem_center_iff.mpr fun V =>
    (FormConventionBridge.scalarMatrixUnit_commute c V).symm

theorem commute_of_perfect_projective_commute {G : Type*} [Group G] [Group.IsPerfect G]
    {n : ℕ} (ρ : G →* AmbientGroup n) (W : AmbientGroup n)
    (hW : ∀ g, Commute (project W) (project (ρ g))) (g : G) :
    Commute (W : QubitMatrix n) (ρ g : QubitMatrix n) := by
  have he : (conjugationHom W).comp ρ = ρ := by
    apply eq_of_comp_eq_of_isPerfect project_ker_le_center
    ext h
    change project (W * ρ h * W⁻¹) = project (ρ h)
    rw [map_mul, map_mul, map_inv, (hW h).eq, mul_assoc, mul_inv_cancel, mul_one]
  have hg : W * ρ g * W⁻¹ = ρ g := DFunLike.congr_fun he g
  have hh : W * ρ g = ρ g * W := (mul_inv_eq_iff_eq_mul).mp hg
  exact congrArg (fun u : AmbientGroup n => (u : QubitMatrix n)) hh

def collectiveAxisUnit (n : ℕ) (a : Fin 4) : AmbientGroup n :=
  toMatrixUnit (tensorPower (unaryPauli a) n) (tensorPower_isUnitary
    (⟨by rw [unaryPauli_hermitian, unaryPauli_square],
      by rw [unaryPauli_hermitian, unaryPauli_square]⟩ : IsUnitary (unaryPauli a)) n)

def collectiveRotationUnit (n : ℕ) : AmbientGroup n :=
  toMatrixUnit (tensorPower rotation n) (tensorPower_isUnitary
    ⟨mul_eq_one_comm.mp rotation_mul_adjoint, rotation_mul_adjoint⟩ n)

/-- Exact tetrahedral invariance of the matrix lift. The three projective
centralizers are the consequences of fixing the two global Pauli labels
and preserving their collective order-three scalar transformation. -/
theorem fixed_of_perfect_projective_tetrahedral {G : Type*} [Group G] [Group.IsPerfect G]
    {n : ℕ} (ρ : G →* AmbientGroup n)
    (hX : ∀ g, Commute (project (collectiveAxisUnit n 1)) (project (ρ g)))
    (hZ : ∀ g, Commute (project (collectiveAxisUnit n 3)) (project (ρ g)))
    (hR : ∀ g, Commute (project (collectiveRotationUnit n)) (project (ρ g))) :
    ∀ g, Fixed (ρ g : QubitMatrix n) := by
  intro g
  exact ⟨commute_of_perfect_projective_commute ρ _ hX g,
    commute_of_perfect_projective_commute ρ _ hZ g,
    commute_of_perfect_projective_commute ρ _ hR g⟩

end
end AdditiveDichotomyRebuild.NativeTetrahedral.BlockAlignment
