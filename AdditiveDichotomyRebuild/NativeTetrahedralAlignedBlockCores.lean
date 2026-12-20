import AdditiveDichotomyRebuild.NativeTetrahedralBlockCoreAlgebra
import AdditiveDichotomyRebuild.NativeTetrahedralGaugeRank

/-! Dimension-twelve actual core commutants suffice to identify each local
tetrahedral algebra. This turns projective alignment on physical supports
into the algebra normalization used by the Clifford conclusion. -/
namespace AdditiveDichotomyRebuild.NativeTetrahedral.BlockAlignment

open GateSemantics ProjectiveTower FiniteMomentCommutant
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective
open NativeFiniteTowerCliffordAssemblyLocalAlgebras NativeFlowPlacementFamily
open NativeLocalFrameDescent MainDichotomySpecification

noncomputable section
set_option backward.isDefEq.respectTransparency false

private def fixedUnits (n : ℕ) : Subgroup (AmbientGroup n) where
  carrier := {u | Fixed (u : QubitMatrix n)}
  one_mem' := ⟨Commute.one_right _, Commute.one_right _, Commute.one_right _⟩
  mul_mem' hu hv := ⟨hu.1.mul_right hv.1,
    hu.2.1.mul_right hv.2.1, hu.2.2.mul_right hv.2.2⟩
  inv_mem' hu := ⟨hu.1.units_inv_right, hu.2.1.units_inv_right, hu.2.2.units_inv_right⟩

theorem widthGroup_fixed {G : GateLibrary} {n : ℕ} {u : AmbientGroup n}
    (hG : ∀ g, Fixed (G.matrix g)) (hu : u ∈ widthGroup G n) : Fixed (u : QubitMatrix n) := by
  have hle : widthGroup G n ≤ fixedUnits n := by
    apply (Subgroup.closure_le _).mpr
    rintro v (⟨a,rfl⟩ | ⟨σ,rfl⟩)
    · exact fixed_place a.placement (hG a.gate)
    · exact fixed_physicalPermutation σ
  exact hle hu

theorem gaugeSpan_finrank_eq_twelve_of_core {G : Type*} [Group G] {k : ℕ} (hk : 4 ≤ k)
    (ρ : G →* AmbientGroup k) (hρ : ∀ g, Fixed (matrixValue ρ g))
    (hdim : Module.finrank ℂ (commutant (matrixRepresentation ρ)) = 12) :
    Module.finrank ℂ (gaugeSpan k) = 12 := by
  have hle := Submodule.finrank_mono (gaugeSpan_le_coreCommutant ρ hρ)
  rw [coreCommutant_finrank, hdim] at hle
  exact le_antisymm hle (gaugeSpan_finrank_ge_twelve k hk)

theorem normalizes_localFixed_of_projective_cores_twelve
    {G H : Type*} [Group G] [Group H] {n : ℕ} (S : Finset (Fin n)) (hS : 4 ≤ S.card)
    (ρ : G →* AmbientGroup S.card) (τ : H →* AmbientGroup S.card)
    (hUρ : FiniteMomentCommutant.IsUnitary ρ) (hUτ : FiniteMomentCommutant.IsUnitary τ)
    (hρ : ∀ g, Fixed (matrixValue ρ g)) (hτ : ∀ h, Fixed (matrixValue τ h))
    (hdimρ : Module.finrank ℂ (commutant (matrixRepresentation ρ)) = 12)
    (hdimτ : Module.finrank ℂ (commutant (matrixRepresentation τ)) = 12) (C : AmbientGroup n)
    (halign : ∀ g, ∃ h,
      project (conjugationHom C (placementUnitHom (supportPlacement S) (ρ g))) =
        project (placementUnitHom (supportPlacement S) (τ h))) :
    Normalizes C (localFixed S) := by
  have hdim := gaugeSpan_finrank_eq_twelve_of_core hS ρ hρ hdimρ
  exact normalizes_localFixed_of_projective_cores S ρ τ hUρ hUτ hρ hτ
    (hdimρ.trans hdim.symm) (hdimτ.trans hdim.symm) C halign

/-- The unitarity and tetrahedral invariance of the physical block core
follow from its inclusion in the literal width group. -/
theorem normalizes_localFixed_of_physical_core
    {L K : Type*} [Group L] [Group K] {n : ℕ} (G : GateLibrary)
    (hG : ∀ g, Fixed (G.matrix g)) (S : Finset (Fin n)) (hS : 4 ≤ S.card)
    (ρ : L →* AmbientGroup S.card) (τ : K →* AmbientGroup S.card)
    (hρ : ∀ g, ρ g ∈ widthGroup G S.card)
    (hUτ : FiniteMomentCommutant.IsUnitary τ) (hτ : ∀ h, Fixed (matrixValue τ h))
    (hdimρ : Module.finrank ℂ (commutant (matrixRepresentation ρ)) = 12)
    (hdimτ : Module.finrank ℂ (commutant (matrixRepresentation τ)) = 12) (C : AmbientGroup n)
    (halign : ∀ g, ∃ h,
      project (conjugationHom C (placementUnitHom (supportPlacement S) (ρ g))) =
        project (placementUnitHom (supportPlacement S) (τ h))) :
    Normalizes C (localFixed S) :=
  normalizes_localFixed_of_projective_cores_twelve S hS ρ τ
    (fun g => (widthGroup_isUnitary (hρ g)).1) hUτ
    (fun g => widthGroup_fixed hG (hρ g)) hτ hdimρ hdimτ C halign

theorem native_cliffordCondition_of_projectively_aligned_tetrahedral_cores
    (G : GateLibrary) {n k : ℕ} (hwidth : ∀ g, G.arity g < n)
    (hk : k < n) (hfour : 4 ≤ k) (p : Placement 3 n) (C : AmbientGroup n)
    (hC : GateSemantics.IsUnitary (C : QubitMatrix n))
    (L K : Finset (Fin n) → Type*) [∀ S, Group (L S)] [∀ S, Group (K S)]
    (ρ : ∀ S, L S →* AmbientGroup S.card) (τ : ∀ S, K S →* AmbientGroup S.card)
    (hUρ : ∀ S, S.card = k → FiniteMomentCommutant.IsUnitary (ρ S))
    (hUτ : ∀ S, S.card = k → FiniteMomentCommutant.IsUnitary (τ S))
    (hρ : ∀ S, S.card = k → ∀ g, Fixed (matrixValue (ρ S) g))
    (hτ : ∀ S, S.card = k → ∀ h, Fixed (matrixValue (τ S) h))
    (hdimρ : ∀ S, S.card = k → Module.finrank ℂ (commutant (matrixRepresentation (ρ S))) = 12)
    (hdimτ : ∀ S, S.card = k → Module.finrank ℂ (commutant (matrixRepresentation (τ S))) = 12)
    (halign : ∀ S, S.card = k → ∀ g, ∃ h,
      project (conjugationHom C (placementUnitHom (supportPlacement S) (ρ S g))) =
        project (placementUnitHom (supportPlacement S) (τ S h)))
    (hfixed : ∀ g, Fixed (G.matrix g))
    (htwist : ∀ a : GateApplication G n, PermInvariantCliffordTwist
      ((C : QubitMatrix n) * place a.placement (G.matrix a.gate) * (C : QubitMatrix n).conjTranspose)) :
    SatisfiesCliffordCondition G := by
  apply native_cliffordCondition_of_tetrahedral_net G hwidth hk (by omega) p C hC _ hfixed htwist
  intro S hS
  exact normalizes_localFixed_of_projective_cores_twelve S (by omega)
    (ρ S) (τ S) (hUρ S hS) (hUτ S hS) (hρ S hS) (hτ S hS)
    (hdimρ S hS) (hdimτ S hS) C (halign S hS)

end
end AdditiveDichotomyRebuild.NativeTetrahedral.BlockAlignment
