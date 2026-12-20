import AdditiveDichotomyRebuild.NativeCyclicWeilCoordinateImage
import AdditiveDichotomyRebuild.NativeCyclicWeilCoreDescent

/-! Matching the actual sum-zero torus in one natural basis suffices for
alignment of the whole ordinary block cores. -/
namespace AdditiveDichotomyRebuild.NativeCyclicChargeNormalizer

open GateSemantics Matrix NativeCanonicalWeilOrbits NativeCanonicalWeilTrace
open NativePauliNormalizerTrace NativeCanonicalWeilCentralizer
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective
open NativeFlowPlacementFamily NativeFiniteTowerCliffordAssemblyLocalAlgebras
open NativeCanonicalWeilTypes MonomialCircuitEstimator ProjectiveTower
open CFSG.LieType.Universal.Unitary CFSG.LieType.BorelTits
open scoped BigOperators Matrix

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {F : Type} [Field F] [Finite F] [CharP F 2] {n : ℕ}

/-- Faithfulness of the physical projective representation follows from
its action on the complete natural Pauli label space. -/
theorem projective_core_injective_of_natural_action [Fintype F] [DecidableEq F]
    (ρ : StandardSU F n →* AmbientGroup n)
    (s : System (Labels F n) (Bits n))
    (hact : ∀ g, RealizesAction s (ρ g)
      (linearLabelAction (naturalSUAction (unitaryInvolution F 2 1) g))) :
    Function.Injective (fun g => project (ρ g)) := by
  intro g h he
  have eqLabel (x : Fin n → F) :
      naturalSUAction (unitaryInvolution F 2 1) g x =
        naturalSUAction (unitaryInvolution F 2 1) h x := by
    let q := Multiplicative.ofAdd x
    have hg := (realizesAction_iff s _ _).mp (hact g) q
    have hh := (realizesAction_iff s _ _).mp (hact h) q
    change project (ρ g) = project (ρ h) at he
    rw [he] at hg
    exact congrArg Multiplicative.toAdd
      (projective_representatives_injective s (hg.symm.trans hh))
  apply SUExtras.mat_injective
  apply (Matrix.toLinAlgEquiv' (R := F) (n := Fin n)).injective
  exact LinearMap.ext eqLabel

private theorem mapped_incidence_torus_val (S : Finset (Fin n))
    (D : UnaryMatrix) (hU : GateSemantics.IsUnitary D) (hD : D^3 = 1) :
    (cubicTorus D hU hD (Multiplicative.ofAdd (incidence S))).val =
      place (supportPlacement S) (tensorPower D S.card) :=
  (cubicTorus_val D hU hD _).trans
    (cubicTorusMatrix_incidence D S (supportPlacement S) (supportPlacement_range S))

private theorem incidence_mem_sumZero_of_three_dvd (S : Finset (Fin n))
    (hS : 3 ∣ S.card) : incidence S ∈ sumZero n := by
  change sumCoordinates n (incidence S) = 0
  rw [sumCoordinates_incidence]
  obtain ⟨m,hm⟩ := hS
  rw [hm,Nat.cast_mul,ZMod.natCast_self,zero_mul]

private theorem center_aligned_from_torus
    (hF : Nat.card F = 4) (S : Finset (Fin n)) (hS : 3 ∣ S.card)
    (D : UnaryMatrix) (hU : GateSemantics.IsUnitary D) (hD : D^3 = 1)
    (ω : Fˣ) (a : F) (C : AmbientGroup n)
    (ρ : StandardSU F n →* AmbientGroup n)
    (hρ : Function.Injective (fun g => project (ρ g)))
    (T : StandardSU F n ≃* SUid (unitaryInvolution F 2 1) n)
    (φ : StandardSU F S.card →* StandardSU F n)
    (u : StandardSU F S.card →* AmbientGroup S.card)
    (hu : u (cubicScalarSU hF hS ω) = collectiveUnit D S.card hU)
    (hφ : ∀ g, project (conjugationHom C (placementUnitHom (supportPlacement S) (u g))) =
      project (ρ (φ g)))
    (hTorus : ∃ g : StandardSU F n,
      project (conjugationHom C (cubicTorus D hU hD (Multiplicative.ofAdd (incidence S)))) =
        project (ρ g) ∧ ((T g).val : Matrix (Fin n) (Fin n) F) = centralSupportMatrix S a) :
    ((T (φ (cubicScalarSU hF hS ω))).val : Matrix (Fin n) (Fin n) F) =
      centralSupportMatrix S a := by
  obtain ⟨g,hg,hcenter⟩ := hTorus
  have he : placementUnitHom (supportPlacement S) (u (cubicScalarSU hF hS ω)) =
      cubicTorus D hU hD (Multiplicative.ofAdd (incidence S)) := by
    apply Units.ext
    rw [hu,placementUnitHom_val]
    exact (mapped_incidence_torus_val S D hU hD).symm
  have hf := hφ (cubicScalarSU hF hS ω)
  rw [he,hg] at hf
  have hh := hρ hf
  rwa [hh] at hcenter

/-- A single torus-coordinate comparison on the actual represented
sum-zero subgroup replaces the original family of block alignment
witnesses. Canonical local models are compared in the same natural basis. -/
theorem blockAlignment_of_cubicTorusMatching
    (hF : Nat.card F = 4) (S : Finset (Fin n)) (hk : 5 ≤ S.card) (h₃ : 3 ∣ S.card)
    (hsmall : n - S.card < S.card.choose 2)
    (D : UnaryMatrix) (hU : GateSemantics.IsUnitary D) (hD : D^3 = 1)
    (ω : Fˣ) (hω : ω ≠ 1) (a : F) (ha : a ≠ 1) (C : AmbientGroup n)
    (ρ : StandardSU F n →* AmbientGroup n)
    (hρ : Function.Injective (fun g => project (ρ g)))
    (T : StandardSU F n ≃* SUid (unitaryInvolution F 2 1) n)
    (φ ψ : StandardSU F S.card →* StandardSU F n)
    (u v : StandardSU F S.card →* AmbientGroup S.card)
    (hu : u (cubicScalarSU hF h₃ ω) = collectiveUnit D S.card hU)
    (hφ : ∀ g, project (conjugationHom C (placementUnitHom (supportPlacement S) (u g))) =
      project (ρ (φ g)))
    (hψ : ∀ g, project (placementUnitHom (supportPlacement S) (v g)) = project (ρ (ψ g)))
    (hCanSupport : ∀ g, HasCoordinateSupport S ((T (ψ g)).val : Matrix (Fin n) (Fin n) F))
    (hCanInjective : Function.Injective ψ)
    (hTorus : ∀ t : Exponents n, t ∈ sumZero n → ∃ g : StandardSU F n,
      project (conjugationHom C (cubicTorus D hU hD (Multiplicative.ofAdd t))) =
        project (ρ g) ∧ ((T g).val : Matrix (Fin n) (Fin n) F) =
          Matrix.diagonal (fun i => a ^ (t i).val)) :
    ∀ g, ∃ h : StandardSU F S.card,
      project (conjugationHom C (placementUnitHom (supportPlacement S) (u g))) =
        project (placementUnitHom (supportPlacement S) (v h)) := by
  let φ' := T.toMonoidHom.comp φ
  let ψ' := T.toMonoidHom.comp ψ
  have hOneBlock :
      ∃ g : StandardSU F n,
        project (conjugationHom C (cubicTorus D hU hD (Multiplicative.ofAdd (incidence S)))) =
          project (ρ g) ∧ ((T g).val : Matrix (Fin n) (Fin n) F) = centralSupportMatrix S a := by
    obtain ⟨g,hg,hm⟩ := hTorus (incidence S) (incidence_mem_sumZero_of_three_dvd S h₃)
    refine ⟨g,hg,hm.trans ?_⟩
    unfold centralSupportMatrix
    congr 1
    funext i
    have hone : (1 : ZMod 3).val = 1 := rfl
    by_cases hi : i ∈ S <;> simp [incidence,hi,hone]
  have hZ := center_aligned_from_torus hF S h₃ D hU hD ω a C ρ hρ T φ u hu hφ hOneBlock
  have hSup : ∀ g, HasCoordinateSupport S ((φ' g).val : Matrix (Fin n) (Fin n) F) :=
    actual_su_natural_support_of_cubic_center hF hk h₃ ω hω ((SUid _ n).subtype.comp φ')
      S a ha hsmall hZ
  intro g
  obtain ⟨h,he⟩ := supported_SU_image_inclusion hF S φ' ψ' hSup hCanSupport
    (T.injective.comp hCanInjective) g
  have hcoord : φ g = ψ h := T.injective he
  refine ⟨h,(hφ g).trans (?_)⟩
  rw [hcoord,← hψ h]

end
end AdditiveDichotomyRebuild.NativeCyclicChargeNormalizer
