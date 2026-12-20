import AdditiveDichotomyRebuild.NativeCyclicWeilCoordinateAlignment
import AdditiveDichotomyRebuild.NativeCyclicBlockCenterCanonical

/-! Lift the actual placed physical cores into the ordinary ambient special
unitary group using derived-series membership. -/
namespace AdditiveDichotomyRebuild.NativeCyclicChargeNormalizer

open GateSemantics Matrix MonomialCircuitEstimator ProjectiveTower
open NativeCanonicalWeilOrbits NativeCanonicalWeilTrace NativeCanonicalWeilTypes
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective
open NativeFlowPlacementFamily NativeFiniteTowerCliffordAssemblyLocalAlgebras
open CFSG.LieType.Universal.Unitary CFSG.LieType.BorelTits

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {F : Type} [Field F] [Finite F] [CharP F 2]

private def liftRange {A B H : Type*} [Group A] [Group B] [Group H]
    (ρ : A →* H) (hρ : Function.Injective ρ) (u : B →* H)
    (hu : ∀ g, u g ∈ ρ.range) : B →* A :=
  (MonoidHom.ofInjective hρ).symm.toMonoidHom.comp (u.codRestrict ρ.range hu)

private theorem liftRange_spec {A B H : Type*} [Group A] [Group B] [Group H]
    (ρ : A →* H) (hρ : Function.Injective ρ) (u : B →* H)
    (hu : ∀ g, u g ∈ ρ.range) (g : B) : ρ (liftRange ρ hρ u hu g) = u g :=
  MonoidHom.apply_ofInjective_symm hρ ⟨u g,hu g⟩

private theorem half_lt_choose_two {k : ℕ} (hk : 5 ≤ k) : k < k.choose 2 := by
  rw [Nat.choose_two_right]
  have hle := Nat.mul_le_mul_right k (show 4 ≤ k-1 by omega)
  have hh : 4*k ≤ k*(k-1) := by simpa [Nat.mul_comm] using hle
  omega

private theorem placed_mem_actualDerived_image
    (hF : Nat.card F = 4) (G : GateLibrary) {r k : ℕ} (hk : 5 ≤ k) (hr : r = k)
    (p : Placement r (k+k)) (u : StandardSU F r →* AmbientGroup r)
    (hu : ∀ g, u g ∈ widthGroup G r) (C : AmbientGroup (k+k)) (m : ℕ)
    (g : StandardSU F r) :
    conjugationHom C (placementUnitHom p (u g)) ∈
      (derivedSeries (widthGroup G (k+k)) m).map
        ((conjugationHom C).comp (widthGroup G (k+k)).subtype) := by
  subst r
  let _ := standardSU_isPerfect hF (show 4 ≤ k by omega)
  exact ⟨doubledWidthPlacementHom G p ⟨u g,hu g⟩,
    placed_perfect_core_mem_derivedSeries G p u hu m g,rfl⟩

/-- In doubled physical width the comparison homomorphism for every placed
block follows from perfectness and the actual ambient derived term. -/
theorem blockAlignment_of_doubled_derived_core
    (hF : Nat.card F = 4) (G : GateLibrary) {k : ℕ} (hk : 5 ≤ k) (h₃ : 3 ∣ k)
    (D : UnaryMatrix) (hU : GateSemantics.IsUnitary D) (hD : D^3 = 1)
    (ω : Fˣ) (hω : ω ≠ 1) (a : F) (ha : a ≠ 1) (C : AmbientGroup (k+k))
    (ρ : StandardSU F (k+k) →* AmbientGroup (k+k))
    (hρ : Function.Injective (fun g => project (ρ g)))
    (T : StandardSU F (k+k) ≃* SUid (unitaryInvolution F 2 1) (k+k))
    (m : ℕ)
    (hCore : ((derivedSeries (widthGroup G (k+k)) m).map
      ((conjugationHom C).comp (widthGroup G (k+k)).subtype)) ≤ ρ.range)
    (S : Finset (Fin (k+k))) (hS : S.card = k)
    (u v : StandardSU F S.card →* AmbientGroup S.card)
    (huWidth : ∀ g, u g ∈ widthGroup G S.card)
    (hu : u (cubicScalarSU hF (hS.symm ▸ h₃) ω) = collectiveUnit D S.card hU)
    (ψ : StandardSU F S.card →* StandardSU F (k+k))
    (hψ : ∀ g, project (placementUnitHom (supportPlacement S) (v g)) = project (ρ (ψ g)))
    (hCanSupport : ∀ g, HasCoordinateSupport S ((T (ψ g)).val : Matrix (Fin (k+k)) (Fin (k+k)) F))
    (hCanInjective : Function.Injective ψ)
    (hTorus : ∀ t : Exponents (k+k), t ∈ sumZero (k+k) →
      ∃ g : StandardSU F (k+k),
        project (conjugationHom C (cubicTorus D hU hD (Multiplicative.ofAdd t))) =
          project (ρ g) ∧ ((T g).val : Matrix (Fin (k+k)) (Fin (k+k)) F) =
            Matrix.diagonal (fun i => a ^ (t i).val)) :
    ∀ g, ∃ h : StandardSU F S.card,
      project (conjugationHom C (placementUnitHom (supportPlacement S) (u g))) =
        project (placementUnitHom (supportPlacement S) (v h)) := by
  have hsmall : k+k - S.card < S.card.choose 2 := by
    rw [hS,Nat.add_sub_cancel]
    exact half_lt_choose_two hk
  let u' := (conjugationHom C).comp ((placementUnitHom (supportPlacement S)).comp u)
  have hu' (g : StandardSU F S.card) : u' g ∈ ρ.range := by
    exact hCore (placed_mem_actualDerived_image hF G hk hS (supportPlacement S) u huWidth C m g)
  have hρ' : Function.Injective ρ := fun _ _ he => hρ (congrArg project he)
  let φ := liftRange ρ hρ' u' hu'
  have hφ (g : StandardSU F S.card) :
      project (conjugationHom C (placementUnitHom (supportPlacement S) (u g))) =
        project (ρ (φ g)) := congrArg project ((liftRange_spec ρ hρ' u' hu' g).symm)
  exact blockAlignment_of_cubicTorusMatching hF S (hS.symm ▸ hk) (hS.symm ▸ h₃) hsmall
    D hU hD ω hω a ha C ρ hρ T φ ψ u v hu hφ hψ hCanSupport hCanInjective hTorus

end
end AdditiveDichotomyRebuild.NativeCyclicChargeNormalizer
