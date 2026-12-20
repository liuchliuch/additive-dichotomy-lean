import AdditiveDichotomyRebuild.NativeCyclicWeilRebasedBlockAlignment
import AdditiveDichotomyRebuild.NativeCyclicWeilCanonicalCore
import AdditiveDichotomyRebuild.NativeCyclicWeilPhysicalAlignment

/-! From the actual matched ordinary width core, compute the common
orthonormal torus basis and build the canonical placed comparison lifts. -/
namespace AdditiveDichotomyRebuild.NativeCyclicChargeNormalizer

open GateSemantics Matrix ProjectiveTower MonomialCircuitEstimator CommonUnaryFrame
open NativeCanonicalWeilOrbits NativeCanonicalWeilTypes NativeCanonicalWeilTrace
open NativeCanonicalPauliFrame NativeExtraspecialOperatorBasis NativePauliNormalizerTrace
open NativeFlowPlacementFamily NativeFiniteTowerCliffordAssemblyLocalAlgebras
open CFSG.LieType.Universal.Unitary CFSG.LieType.BorelTits
open scoped Matrix MatrixGroups

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]

/-- Once the classified ordinary core is matched, both the global block
coordinate system and the canonical local comparison representations are
constructed. The ambient matching is a literal derived-core equality. -/
theorem actual_doubled_core_aligns_canonical_blocks_with_normalizer
    (hF : Nat.card F = 4) (G : GateLibrary) {k : ℕ} (hk : 8 ≤ k) (he : Even k) (h₃ : 3 ∣ k)
    (V : UnaryFrame) (a r : ℂ) (ha : a ≠ 0) (hr : IsPrimitiveRoot r 3)
    (hV : unaryConj V canonicalCubicUnary = unaryCharge a r)
    (w : Fˣ) (hw : w ≠ 1) (C : AmbientGroup (k+k))
    (hC : Commute C (collectiveUnit canonicalCubicUnary (k+k) canonicalCubicUnary_unitary))
    (R : GL (Fin (k+k)) F)
    (hR : conjTr (unitaryInvolution F 2 1) R.val * R.val = antidiag (k+k))
    (ρ : StandardSU F (k+k) →* AmbientGroup (k+k))
    (hUρ : FiniteMomentCommutant.IsUnitary ρ)
    (hρ : ∀ g, RealizesAction (standardSystem (k+k)) (ρ g)
      (canonicalWeilBinaryAction hF w hw (conjEquiv R hR) g))
    (hρQ : ∀ g, Commute (project (ρ g))
      (project (collectiveUnit canonicalCubicUnary (k+k) canonicalCubicUnary_unitary)))
    (m : ℕ)
    (hCore : ρ.range = ((derivedSeries (widthGroup G (k+k)) m).map
      ((conjugationHom C).comp (widthGroup G (k+k)).subtype)))
    (ω : Fˣ) (hω : ω ≠ 1)
    (u₀ : StandardSU F k →* AmbientGroup k) (hu₀ : ∀ g, u₀ g ∈ widthGroup G k)
    (hz₀ : project (u₀ (cubicScalarSU hF h₃ ω)) =
      project (collectiveUnit canonicalCubicUnary k canonicalCubicUnary_unitary))
    (u : ∀ J : Finset (Fin (k+k)), StandardSU F J.card →* AmbientGroup J.card)
    (huWidth : ∀ J : Finset (Fin (k+k)), J.card = k → ∀ g, u J g ∈ widthGroup G J.card)
    (huZ : ∀ (J : Finset (Fin (k+k))) (hJ : J.card = k),
      project (u J (cubicScalarSU hF (hJ.symm ▸ h₃) ω)) =
        project (collectiveUnit canonicalCubicUnary J.card canonicalCubicUnary_unitary)) :
    ∃ (v : ∀ J : Finset (Fin (k+k)), StandardSU F J.card →* AmbientGroup J.card)
      (W : Matrix.unitaryGroup (Bits (k+k)) ℂ),
      IsCliffordUnitary W.val ∧ Commute W.val (tensorPower canonicalCubicUnary (k+k)) ∧
      (∃ β : MulAut (StandardSU F (k+k)), ∀ g,
        conjugationHom (Unitary.toUnits W) (ρ g) = ρ (β g)) ∧
      (∀ J : Finset (Fin (k+k)), J.card = k → ∃ core : CyclicWeilCore F J.card canonicalCubicUnary,
        core.action = v J) ∧
      ∀ J : Finset (Fin (k+k)), J.card = k → ∀ g : StandardSU F J.card,
        ∃ h : StandardSU F J.card,
          project (conjugationHom (Unitary.toUnits W * C)
            (placementUnitHom (supportPlacement J) (u J g))) =
          project (placementUnitHom (supportPlacement J) (v J h)) := by
  classical
  let T := conjEquiv R hR
  have hinj := projective_canonical_cubic_core_injective hF w hw T ρ hρ
  obtain ⟨_,_,hZ⟩ := canonical_WeilCore_and_projective_center hF (by omega : 3 ≤ k+k)
    (dvd_add h₃ h₃) w hw R hR ρ hUρ hρ hρQ
  have hZ' : project (ρ (cubicScalarSU hF (dvd_add h₃ h₃) w)) =
      project (conjugationHom C (collectiveUnit canonicalCubicUnary (k+k) canonicalCubicUnary_unitary)) := by
    rw [hZ]
    apply congrArg project
    change _ = C * collectiveUnit canonicalCubicUnary (k+k) canonicalCubicUnary_unitary * C⁻¹
    rw [hC.eq,mul_assoc,mul_inv_cancel,mul_one]
  obtain ⟨b,P,hP,hb,hTor⟩ := physical_cubicTorus_orthonormal_coordinates_of_core_center hF G
    (by omega : 4 ≤ k) h₃ V canonicalCubicUnary canonicalCubicUnary_unitary canonicalCubicUnary_cube
    canonicalCubicUnary_det a r ha hr hV C ρ hinj w hw hZ' u₀ hu₀ ω hz₀ m hCore
  have hwitt : Nat.card F = (2^1)^2 := hF
  let Q (J : Finset (Fin (k+k))) := (exists_wittMatrix hwitt J.card).choose
  let hQ (J : Finset (Fin (k+k))) := (exists_wittMatrix hwitt J.card).choose_spec
  let U (J : Finset (Fin (k+k))) := conjEquiv (Q J) (hQ J)
  have hex (J : {J : Finset (Fin (k+k)) // J.card = k}) :=
    exists_canonical_cubic_Weil_representation hF (J.property.symm ▸ he) (J.property.symm ▸ hk)
      w hw (U J.val)
  choose v' hU' hAct' hQ' using hex
  let v (J : Finset (Fin (k+k))) : StandardSU F J.card →* AmbientGroup J.card :=
    if hJ : J.card = k then v' ⟨J,hJ⟩ else 1
  have hv (J : Finset (Fin (k+k))) (hJ : J.card = k) : v J = v' ⟨J,hJ⟩ := dif_pos hJ
  have hvU (J : Finset (Fin (k+k))) (hJ : J.card = k) : FiniteMomentCommutant.IsUnitary (v J) := by
    rw [hv J hJ]
    exact hU' ⟨J,hJ⟩
  have hvAct (J : Finset (Fin (k+k))) (hJ : J.card = k) (g : StandardSU F J.card) :
      RealizesAction (standardSystem J.card) (v J g) (canonicalWeilBinaryAction hF w hw (U J) g) := by
    rw [hv J hJ]
    exact hAct' ⟨J,hJ⟩ g
  have hvQ (J : Finset (Fin (k+k))) (hJ : J.card = k) (g : StandardSU F J.card) :
      Commute (project (v J g)) (project (collectiveUnit canonicalCubicUnary J.card canonicalCubicUnary_unitary)) := by
    rw [hv J hJ]
    exact hQ' ⟨J,hJ⟩ g
  obtain ⟨W,hW,hWQ,hNormalizer,hAlign⟩ := canonical_blockAlignment_of_rebased_torus_with_normalizer hF G (by omega) h₃ w hw C
    P R hP hR ρ hρ hρQ m (le_of_eq hCore.symm) b hb hTor U u v huWidth ω hω huZ hvU hvAct hvQ
  refine ⟨v,W,hW,hWQ,hNormalizer,fun J hJ => ?_,hAlign⟩
  obtain ⟨core,hcore,_⟩ := canonical_WeilCore_and_projective_center hF (show 3 ≤ J.card by omega)
    (hJ.symm ▸ h₃) w hw (Q J) (hQ J) (v J) (hvU J hJ) (hvAct J hJ) (hvQ J hJ)
  exact ⟨core,hcore⟩

/-- The original alignment interface, forgetting the constructed ambient core automorphism. -/
theorem actual_doubled_core_aligns_canonical_blocks
    (hF : Nat.card F = 4) (G : GateLibrary) {k : ℕ} (hk : 8 ≤ k) (he : Even k) (h₃ : 3 ∣ k)
    (V : UnaryFrame) (a r : ℂ) (ha : a ≠ 0) (hr : IsPrimitiveRoot r 3)
    (hV : unaryConj V canonicalCubicUnary = unaryCharge a r)
    (w : Fˣ) (hw : w ≠ 1) (C : AmbientGroup (k+k))
    (hC : Commute C (collectiveUnit canonicalCubicUnary (k+k) canonicalCubicUnary_unitary))
    (R : GL (Fin (k+k)) F)
    (hR : conjTr (unitaryInvolution F 2 1) R.val * R.val = antidiag (k+k))
    (ρ : StandardSU F (k+k) →* AmbientGroup (k+k))
    (hUρ : FiniteMomentCommutant.IsUnitary ρ)
    (hρ : ∀ g, RealizesAction (standardSystem (k+k)) (ρ g)
      (canonicalWeilBinaryAction hF w hw (conjEquiv R hR) g))
    (hρQ : ∀ g, Commute (project (ρ g))
      (project (collectiveUnit canonicalCubicUnary (k+k) canonicalCubicUnary_unitary)))
    (m : ℕ)
    (hCore : ρ.range = ((derivedSeries (widthGroup G (k+k)) m).map
      ((conjugationHom C).comp (widthGroup G (k+k)).subtype)))
    (ω : Fˣ) (hω : ω ≠ 1)
    (u₀ : StandardSU F k →* AmbientGroup k) (hu₀ : ∀ g, u₀ g ∈ widthGroup G k)
    (hz₀ : project (u₀ (cubicScalarSU hF h₃ ω)) =
      project (collectiveUnit canonicalCubicUnary k canonicalCubicUnary_unitary))
    (u : ∀ J : Finset (Fin (k+k)), StandardSU F J.card →* AmbientGroup J.card)
    (huWidth : ∀ J : Finset (Fin (k+k)), J.card = k → ∀ g, u J g ∈ widthGroup G J.card)
    (huZ : ∀ (J : Finset (Fin (k+k))) (hJ : J.card = k),
      project (u J (cubicScalarSU hF (hJ.symm ▸ h₃) ω)) =
        project (collectiveUnit canonicalCubicUnary J.card canonicalCubicUnary_unitary)) :
    ∃ (v : ∀ J : Finset (Fin (k+k)), StandardSU F J.card →* AmbientGroup J.card)
      (W : Matrix.unitaryGroup (Bits (k+k)) ℂ),
      IsCliffordUnitary W.val ∧ Commute W.val (tensorPower canonicalCubicUnary (k+k)) ∧
      (∀ J : Finset (Fin (k+k)), J.card = k → ∃ core : CyclicWeilCore F J.card canonicalCubicUnary,
        core.action = v J) ∧
      ∀ J : Finset (Fin (k+k)), J.card = k → ∀ g : StandardSU F J.card,
        ∃ h : StandardSU F J.card,
          project (conjugationHom (Unitary.toUnits W * C)
            (placementUnitHom (supportPlacement J) (u J g))) =
          project (placementUnitHom (supportPlacement J) (v J h)) := by
  obtain ⟨v,W,hW,hWQ,_,hCanonical,hAlign⟩ :=
    actual_doubled_core_aligns_canonical_blocks_with_normalizer hF G hk he h₃ V a r ha hr hV w hw
      C hC R hR ρ hUρ hρ hρQ m hCore ω hω u₀ hu₀ hz₀ u huWidth huZ
  exact ⟨v,W,hW,hWQ,hCanonical,hAlign⟩

end
end AdditiveDichotomyRebuild.NativeCyclicChargeNormalizer
