import AdditiveDichotomyRebuild.NativeTetrahedralAlignedBlockCores
import AdditiveDichotomyRebuild.NativeTetrahedralPerfectLift
import AdditiveDichotomyRebuild.NativeCanonicalWeilCentralizer

/-! Equality of actual natural block actions determines the projective
cores. The collective cyclic rotation removes the Pauli ambiguity, and
the finite-dimensional argument then identifies the literal block algebra. -/
namespace AdditiveDichotomyRebuild.NativeTetrahedral.BlockAlignment

open GateSemantics ProjectiveTower FiniteMomentCommutant
open NativeCanonicalWeilTrace NativeCanonicalWeilCentralizer NativePauliNormalizerTrace
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective
open NativeFiniteTowerCliffordAssemblyLocalAlgebras NativeFlowPlacementFamily

noncomputable section
set_option backward.isDefEq.respectTransparency false

private theorem rotation_commutes_of_fixed {n : ℕ} (A : AmbientGroup n)
    (hA : Fixed (A : QubitMatrix n)) : Commute (collectiveRotationUnit n) A :=
  Units.ext hA.2.2.eq

theorem projective_eq_of_tetrahedral_natural_action
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    (s : System (Labels F n) (Bits n)) (ω : Fˣ) (hω : ω ≠ 1)
    (hscale : RealizesAction s (collectiveRotationUnit n)
      (linearLabelAction (scalarLinearAction ω)))
    (A B : AmbientGroup n) (α : (Fin n → F) ≃ₗ[F] (Fin n → F))
    (hA : Commute (collectiveRotationUnit n) A) (hB : Commute (collectiveRotationUnit n) B)
    (hActA : RealizesAction s A (linearLabelAction α))
    (hActB : RealizesAction s B (linearLabelAction α)) : project A = project B :=
  commuting_lift_unique s A B _ _ _ hActA hActB hscale
    (hA.symm.map project) (hB.symm.map project) (scalarLabel_fixedFree ω hω)

/-- Actual block core projective matching follows from agreement on their
natural actions after the physical intertwiner, using exact collective
rotation invariance before and after conjugation. -/
theorem projective_cores_match_of_natural_alignment
    {F L K : Type*} [Field F] [Fintype F] [DecidableEq F] [Group L] [Group K] {n : ℕ}
    (s : System (Labels F n) (Bits n)) (ω : Fˣ) (hω : ω ≠ 1)
    (hscale : RealizesAction s (collectiveRotationUnit n)
      (linearLabelAction (scalarLinearAction ω)))
    (S : Finset (Fin n)) (ρ : L →* AmbientGroup S.card) (τ : K →* AmbientGroup S.card)
    (hρ : ∀ g, Fixed (matrixValue ρ g)) (hτ : ∀ h, Fixed (matrixValue τ h))
    (C : AmbientGroup n) (hC : Commute (collectiveRotationUnit n) C)
    (halign : ∀ g, ∃ h, ∃ α : (Fin n → F) ≃ₗ[F] (Fin n → F),
      RealizesAction s (conjugationHom C (placementUnitHom (supportPlacement S) (ρ g)))
          (linearLabelAction α) ∧
      RealizesAction s (placementUnitHom (supportPlacement S) (τ h)) (linearLabelAction α)) :
    ∀ g, ∃ h,
      project (conjugationHom C (placementUnitHom (supportPlacement S) (ρ g))) =
        project (placementUnitHom (supportPlacement S) (τ h)) := by
  intro g
  obtain ⟨h,α,hactρ,hactτ⟩ := halign g
  let p := supportPlacement S
  have hcommρ := rotation_commutes_of_fixed (placementUnitHom p (ρ g)) (fixed_place p (hρ g))
  have hcommτ := rotation_commutes_of_fixed (placementUnitHom p (τ h)) (fixed_place p (hτ h))
  refine ⟨h,projective_eq_of_tetrahedral_natural_action s ω hω hscale _ _ α ?_ hcommτ hactρ hactτ⟩
  exact (hC.mul_right hcommρ).mul_right hC.inv_right

theorem normalizes_localFixed_of_natural_core_alignment
    {F L K : Type*} [Field F] [Fintype F] [DecidableEq F] [Group L] [Group K] {n : ℕ}
    (s : System (Labels F n) (Bits n)) (ω : Fˣ) (hω : ω ≠ 1)
    (hscale : RealizesAction s (collectiveRotationUnit n)
      (linearLabelAction (scalarLinearAction ω)))
    (S : Finset (Fin n)) (hS : 4 ≤ S.card)
    (ρ : L →* AmbientGroup S.card) (τ : K →* AmbientGroup S.card)
    (hUρ : FiniteMomentCommutant.IsUnitary ρ) (hUτ : FiniteMomentCommutant.IsUnitary τ)
    (hρ : ∀ g, Fixed (matrixValue ρ g)) (hτ : ∀ h, Fixed (matrixValue τ h))
    (hdimρ : Module.finrank ℂ (commutant (matrixRepresentation ρ)) = 12)
    (hdimτ : Module.finrank ℂ (commutant (matrixRepresentation τ)) = 12)
    (C : AmbientGroup n) (hC : Commute (collectiveRotationUnit n) C)
    (halign : ∀ g, ∃ h, ∃ α : (Fin n → F) ≃ₗ[F] (Fin n → F),
      RealizesAction s (conjugationHom C (placementUnitHom (supportPlacement S) (ρ g)))
          (linearLabelAction α) ∧
      RealizesAction s (placementUnitHom (supportPlacement S) (τ h)) (linearLabelAction α)) :
    Normalizes C (localFixed S) :=
  normalizes_localFixed_of_projective_cores_twelve S hS ρ τ hUρ hUτ hρ hτ hdimρ hdimτ C
    (projective_cores_match_of_natural_alignment s ω hω hscale S ρ τ hρ hτ C hC halign)

end
end AdditiveDichotomyRebuild.NativeTetrahedral.BlockAlignment
