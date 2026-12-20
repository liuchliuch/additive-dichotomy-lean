import AdditiveDichotomyRebuild.NativeTetrahedralCoreTwist
import AdditiveDichotomyRebuild.NativeTetrahedralDoubledWeil

/-! Clifford descent from matching on the actual odd-width core and
projective alignment of the two actual cores on every physical block. -/
namespace AdditiveDichotomyRebuild.NativeTetrahedral.BlockAlignment

open GateSemantics ProjectiveTower FiniteMomentCommutant
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective
open NativeFiniteTowerCliffordAssemblyLocalAlgebras NativeFlowPlacementFamily
open NativeLocalFrameDescent MainDichotomySpecification TensorFrameReflection

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

theorem native_cliffordCondition_of_matched_tetrahedral_cores
    (G : GateLibrary) {n k : ℕ} (hwidth : ∀ g, G.arity g < n)
    (hk : k < n) (hfour : 4 ≤ k) (p : Placement 3 n) (C : QubitMatrix n)
    (hC : GateSemantics.IsUnitary C) (hfixed : ∀ g, Fixed (G.matrix g))
    {J : Type*} [Group J] [Group.IsPerfect J] (ambient : J →* AmbientGroup n)
    (hAmbientFixed : ∀ h, Fixed (matrixValue ambient h))
    (hAmbientDim : Module.finrank ℂ (commutant (matrixRepresentation ambient)) = 12)
    (hAmbientClifford : ∀ h, IsCliffordUnitary (matrixValue ambient h))
    (physical canonical : Finset (Fin n) → Type*)
    [∀ S, Group (physical S)] [∀ S, Group (canonical S)]
    (ρ : ∀ S, physical S →* AmbientGroup S.card)
    (τ : ∀ S, canonical S →* AmbientGroup S.card)
    (hρ : ∀ S, S.card = k → ∀ g, ρ S g ∈ widthGroup G S.card)
    (hUτ : ∀ S, S.card = k → FiniteMomentCommutant.IsUnitary (τ S))
    (hτ : ∀ S, S.card = k → ∀ h, Fixed (matrixValue (τ S) h))
    (hdimρ : ∀ S, S.card = k → Module.finrank ℂ (commutant (matrixRepresentation (ρ S))) = 12)
    (hdimτ : ∀ S, S.card = k → Module.finrank ℂ (commutant (matrixRepresentation (τ S))) = 12)
    (halign : ∀ S, S.card = k → ∀ g, ∃ h,
      project (conjugationHom (toMatrixUnit C hC) (placementUnitHom (supportPlacement S) (ρ S g))) =
        project (placementUnitHom (supportPlacement S) (τ S h)))
    (hmatch : ∀ a : GateApplication G n, ∃ w : J, ∀ g : J,
      project (conjugationHom (conjugationHom (toMatrixUnit C hC) (nativeGateUnit a)) (ambient g)) =
        project (conjugationHom (ambient w) (ambient g))) : SatisfiesCliffordCondition G := by
  refine native_cliffordCondition_of_tetrahedral_net G hwidth hk (by omega) p
    (toMatrixUnit C hC) hC ?_ hfixed ?_
  · intro S hS
    exact normalizes_localFixed_of_physical_core G hfixed S (by omega) (ρ S) (τ S)
      (hρ S hS) (hUτ S hS) (hτ S hS) (hdimρ S hS) (hdimτ S hS) _ (halign S hS)
  · intro a
    obtain ⟨w,hw⟩ := hmatch a
    let A := C * a.matrix * C.conjTranspose
    have hA : GateSemantics.IsUnitary A :=
      (hC.mul a.isUnitary).mul (conjTranspose_isUnitary hC)
    have hAU : toMatrixUnit A hA = conjugationHom (toMatrixUnit C hC) (nativeGateUnit a) :=
      Units.ext rfl
    let hW := hAmbientClifford w
    have hWU : toMatrixUnit (matrixValue ambient w) hW.choose = ambient w := Units.ext rfl
    change PermInvariantCliffordTwist A
    apply cliffordTwist_of_projective_tetrahedral_core_conjugacy (by omega)
      ambient hAmbientFixed hAmbientDim hA hW (hAmbientFixed w)
    simpa only [hAU,hWU] using hw

end
end AdditiveDichotomyRebuild.NativeTetrahedral.BlockAlignment
