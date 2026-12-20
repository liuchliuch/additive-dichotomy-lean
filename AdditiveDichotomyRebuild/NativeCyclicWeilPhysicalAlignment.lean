import AdditiveDichotomyRebuild.NativeCyclicWeilTorusPhysical
import AdditiveDichotomyRebuild.NativeCyclicWeilDerivedNormalizer
import AdditiveDichotomyRebuild.NativeCyclicWeilCoordinateAlignmentTower

/-! Global torus coordinates from the actual doubled core and its cubic
collective scalar. The same terminal derived term controls every block. -/
namespace AdditiveDichotomyRebuild.NativeCyclicChargeNormalizer

open GateSemantics Matrix MonomialCircuitEstimator ProjectiveTower CommonUnaryFrame
open NativeCanonicalWeilOrbits NativeCanonicalWeilTypes NativeExtraspecialOperatorBasis
open CFSG.LieType.Universal.Unitary CFSG.LieType.BorelTits
open scoped Matrix

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

variable {F : Type} [Field F] [Finite F] [CharP F 2]

/-- The torus comparison for local alignment comes from ordinary ambient
core identification. Physical permutations supply its natural intertwiners
through the characteristic derived subgroup and the cubic scalar. -/
theorem physical_cubicTorus_orthonormal_coordinates_of_core_center
    (hF : Nat.card F = 4) (G : GateLibrary) {k : ℕ} (hk : 4 ≤ k) (h₃ : 3 ∣ k)
    (V : UnaryFrame) (D : UnaryMatrix) (hU : GateSemantics.IsUnitary D)
    (hD : D^3 = 1) (hDdet : D.det = 1)
    (a r : ℂ) (ha : a ≠ 0) (hr : IsPrimitiveRoot r 3)
    (hFrame : unaryConj V D = unaryCharge a r)
    (C : AmbientGroup (k+k)) (ρ : StandardSU F (k+k) →* AmbientGroup (k+k))
    (hρ : Function.Injective (fun g => project (ρ g)))
    (ω : Fˣ) (hω : ω ≠ 1)
    (hZ : project (ρ (cubicScalarSU hF (dvd_add h₃ h₃) ω)) =
      project (conjugationHom C (collectiveUnit D (k+k) hU)))
    (u : StandardSU F k →* AmbientGroup k) (hu : ∀ g, u g ∈ widthGroup G k)
    (ω₀ : Fˣ)
    (hZ₀ : project (u (cubicScalarSU hF h₃ ω₀)) = project (collectiveUnit D k hU))
    (m : ℕ)
    (hCore : ρ.range = (derivedSeries (widthGroup G (k+k)) m).map
      ((conjugationHom C).comp (widthGroup G (k+k)).subtype)) :
    ∃ (b : F) (P : GL (Fin (k+k)) F)
      (hP : conjTr (unitaryInvolution F 2 1) P.val * P.val = antidiag (k+k)), b ≠ 1 ∧
      ∀ t : Exponents (k+k), t ∈ sumZero (k+k) → ∃ g : StandardSU F (k+k),
        project (conjugationHom C (cubicTorus D hU hD (Multiplicative.ofAdd t))) =
          project (ρ g) ∧ (conjEquiv P hP g).val.val =
            Matrix.diagonal (fun i => b ^ (t i).val) := by
  have hρ' : Function.Injective ρ := fun _ _ he => hρ (congrArg project he)
  have hfaith := cubicTorusMatrix_injective_inPhysicalFrame (n := k+k) V D a r ha hr hFrame
  have hperm := actualDerivedCore_physicalPermutation_NaturalAction hF (by omega : 4 ≤ k+k)
    (dvd_add h₃ h₃) G m C ρ hρ hCore D hU ω hω hZ
  exact physical_cubicTorus_orthonormal_coordinates_of_actual_derived hF G hk h₃ D hU hD hDdet C ρ
    hρ' hfaith u hu (cubicScalarSU hF h₃ ω₀) (cubicScalarSU_cube hF h₃ ω₀) hZ₀ m
    (le_of_eq hCore.symm) hperm

theorem physical_cubicTorus_coordinates_of_core_center
    (hF : Nat.card F = 4) (G : GateLibrary) {k : ℕ} (hk : 4 ≤ k) (h₃ : 3 ∣ k)
    (V : UnaryFrame) (D : UnaryMatrix) (hU : GateSemantics.IsUnitary D)
    (hD : D^3 = 1) (hDdet : D.det = 1)
    (a r : ℂ) (ha : a ≠ 0) (hr : IsPrimitiveRoot r 3)
    (hFrame : unaryConj V D = unaryCharge a r)
    (C : AmbientGroup (k+k)) (ρ : StandardSU F (k+k) →* AmbientGroup (k+k))
    (hρ : Function.Injective (fun g => project (ρ g)))
    (ω : Fˣ) (hω : ω ≠ 1)
    (hZ : project (ρ (cubicScalarSU hF (dvd_add h₃ h₃) ω)) =
      project (conjugationHom C (collectiveUnit D (k+k) hU)))
    (u : StandardSU F k →* AmbientGroup k) (hu : ∀ g, u g ∈ widthGroup G k)
    (ω₀ : Fˣ)
    (hZ₀ : project (u (cubicScalarSU hF h₃ ω₀)) = project (collectiveUnit D k hU))
    (m : ℕ)
    (hCore : ρ.range = (derivedSeries (widthGroup G (k+k)) m).map
      ((conjugationHom C).comp (widthGroup G (k+k)).subtype)) :
    ∃ (b : F) (T : StandardSU F (k+k) ≃* SUid (unitaryInvolution F 2 1) (k+k)), b ≠ 1 ∧
      ∀ t : Exponents (k+k), t ∈ sumZero (k+k) → ∃ g : StandardSU F (k+k),
        project (conjugationHom C (cubicTorus D hU hD (Multiplicative.ofAdd t))) =
          project (ρ g) ∧ ((T g).val : Matrix (Fin (k+k)) (Fin (k+k)) F) =
            Matrix.diagonal (fun i => b ^ (t i).val) := by
  obtain ⟨b,P,hP,hb,hT⟩ := physical_cubicTorus_orthonormal_coordinates_of_core_center hF G hk h₃
    V D hU hD hDdet a r ha hr hFrame C ρ hρ ω hω hZ u hu ω₀ hZ₀ m hCore
  exact ⟨b,conjEquiv P hP,hb,hT⟩

end
end AdditiveDichotomyRebuild.NativeCyclicChargeNormalizer
