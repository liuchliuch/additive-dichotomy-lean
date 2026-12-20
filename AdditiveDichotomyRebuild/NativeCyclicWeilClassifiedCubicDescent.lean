import AdditiveDichotomyRebuild.NativeCyclicWeilActualWidthTwists
import AdditiveDichotomyRebuild.NativeCyclicWeilCoreDescent

/-! Close cyclic descent once the original ordinary derived cores have
been matched with their three canonical Weil sectors. -/
namespace AdditiveDichotomyRebuild.NativeCyclicChargeNormalizer

open GateSemantics Matrix ProjectiveTower CommonUnaryFrame
open NativeCanonicalWeilOrbits NativeCanonicalWeilTypes NativeCanonicalPauliFrame
open NativePauliNormalizerTrace NativeExtraspecialOperatorBasis NativeFlowPlacementFamily
open NativeFiniteTowerCliffordAssemblyLocalAlgebras NativeLocalFrameDescent
open CFSG.LieType.Universal.Unitary CFSG.LieType.BorelTits
open scoped Matrix MatrixGroups

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {n : ℕ}

private theorem conjugationHom_mul_cubic (A B u : AmbientGroup n) :
    conjugationHom (A*B) u = conjugationHom A (conjugationHom B u) := by
  change (A*B)*u*(A*B)⁻¹ = A*(B*u*B⁻¹)*A⁻¹
  group

private theorem derived_core_eq_after_normalizer (G : GateLibrary) (m : ℕ)
    (ρ : StandardSU F n →* AmbientGroup n) (C W : AmbientGroup n)
    (hCore : ρ.range = (derivedSeries (widthGroup G n) m).map
      ((conjugationHom C).comp (widthGroup G n).subtype))
    (β : MulAut (StandardSU F n))
    (hW : ∀ g, conjugationHom W (ρ g) = ρ (β g)) :
    ρ.range = (derivedSeries (widthGroup G n) m).map
      ((conjugationHom (W*C)).comp (widthGroup G n).subtype) := by
  ext x
  constructor
  · rintro ⟨g,rfl⟩
    have hg : ρ (β.symm g) ∈ (derivedSeries (widthGroup G n) m).map
        ((conjugationHom C).comp (widthGroup G n).subtype) := by
      rw [← hCore]
      exact ⟨β.symm g,rfl⟩
    obtain ⟨u,hu,he⟩ := hg
    refine ⟨u,hu,?_⟩
    change conjugationHom C u.val = ρ (β.symm g) at he
    change conjugationHom (W*C) u.val = ρ g
    rw [conjugationHom_mul_cubic,he,hW,β.apply_symm_apply]
  · rintro ⟨u,hu,rfl⟩
    have hm : conjugationHom C u.val ∈ ρ.range := by
      rw [hCore]
      exact ⟨u,hu,rfl⟩
    obtain ⟨g,hg⟩ := hm
    refine ⟨β g,?_⟩
    change ρ g = conjugationHom C u.val at hg
    change ρ (β g) = conjugationHom (W*C) u.val
    rw [conjugationHom_mul_cubic,← hg,hW]

/-- Only supports of the selected block size need ordinary core matches. -/
private theorem cyclicClifford_of_matchedWeilCoresOnBlocks
    (hK : Nat.card F = 4)
    (G : GateLibrary) {n k : ℕ} (hk₃ : 3 ≤ k) (hk : k < n)
    (hkeven : Even k) (hneven : Even n) (hwidth : ∀ g, G.arity g < n)
    (a ω : ℂ) (ha : a ≠ 0) (hω : IsPrimitiveRoot ω 3)
    (V : UnaryFrame) (D : UnaryMatrix) (hD : unaryConj V D = unaryCharge a ω)
    (hU : GateSemantics.IsUnitary D) (hD₃ : D^3 = 1) (hDtr : Matrix.trace D = -1)
    (C : QubitMatrix n) (hC : GateSemantics.IsUnitary C)
    (ρ : CyclicWeilCore F n D)
    (physical canonical : (J : Finset (Fin n)) → J.card = k → CyclicWeilCore F J.card D)
    (alignment : ∀ (J : Finset (Fin n)) (hJ : J.card = k), ∀ g : StandardSU F J.card,
      ∃ h : StandardSU F J.card,
        project (conjugationHom (toMatrixUnit C hC)
          (placementUnitHom (supportPlacement J) ((physical J hJ).action g))) =
        project (placementUnitHom (supportPlacement J) ((canonical J hJ).action h)))
    (symmetry : ∀ g, Commute (G.matrix g) (tensorPower D (G.arity g)))
    (matched : ∀ u : widthGroup G n, ∃ W : QubitMatrix n, ∃ hW : IsCliffordUnitary W,
      Commute W (tensorPower D n) ∧ ∀ g,
        project (conjugationHom (conjugationHom (toMatrixUnit C hC) u.val) (ρ.action g)) =
        project (conjugationHom (toMatrixUnit W hW.choose) (ρ.action g))) :
    SatisfiesCliffordCondition G := by
  have htwist (u : widthGroup G n) :
      PermInvariantCliffordTwist (C * u.val.val * C.conjTranspose) := by
    obtain ⟨W,hW,hWQ,he⟩ := matched u
    let A := C * u.val.val * C.conjTranspose
    have hA : GateSemantics.IsUnitary A :=
      (hC.mul (widthGroup_isUnitary u.property)).mul (TensorFrameReflection.conjTranspose_isUnitary hC)
    apply cliffordTwist_of_projective_SU_core_conjugacy hK (by omega) hneven
      ρ.action D hU hD₃ hDtr ω hω ρ.commutes ρ.commutantDim hA hW hWQ
    have hunit : toMatrixUnit A hA = conjugationHom (toMatrixUnit C hC) u.val := Units.ext rfl
    rw [hunit]
    exact he
  refine cyclicClifford_of_blockNormalizer_inPhysicalFrame G hk₃ hk hwidth a ω ha hω
    V D hD C hC ?_ symmetry ?_ ?_
  · intro J hJ A hA
    exact literalBlock_normalized_of_projective_cores J hJ D hk₃ hkeven hU hD₃ hDtr ω hω
      (physical J hJ).action (canonical J hJ).action (physical J hJ).commutes (physical J hJ).commutantDim
      (canonical J hJ).commutes (canonical J hJ).commutantDim C hC (alignment J hJ) A hA
  · intro q
    exact htwist ⟨nativeGateUnit q, nativeGateUnit_mem_widthGroup q⟩
  · intro i j _
    exact htwist ⟨physicalPermutationHom n (Equiv.swap i j),
      physicalPermutation_mem_widthGroup G (Equiv.swap i j)⟩


/-- The native gates are Clifford in one common unary frame, given the
ordinary three-Weil-sector identification of the actual derived cores.
The local block alignment and the physical Clifford automorphisms are
both obtained from the derived group and its cubic scalar. -/
theorem cyclicClifford_of_classified_ordinary_cubic_cores
    (hF : Nat.card F = 4) (G : GateLibrary) {k : ℕ} (hk : 8 ≤ k) (he : Even k) (h₃ : 3 ∣ k)
    (hwidth : ∀ g, G.arity g < k+k)
    (V : UnaryFrame) (a r : ℂ) (ha : a ≠ 0) (hr : IsPrimitiveRoot r 3)
    (hV : unaryConj V canonicalCubicUnary = unaryCharge a r)
    (w : Fˣ) (hw : w ≠ 1) (C : AmbientGroup (k+k)) (hUC : GateSemantics.IsUnitary (C : QubitMatrix (k+k)))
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
    (physical : ∀ J : Finset (Fin (k+k)), J.card = k → CyclicWeilCore F J.card canonicalCubicUnary)
    (huWidth : ∀ (J : Finset (Fin (k+k))) (hJ : J.card = k) (g : StandardSU F J.card),
      (physical J hJ).action g ∈ widthGroup G J.card)
    (huZ : ∀ (J : Finset (Fin (k+k))) (hJ : J.card = k),
      project ((physical J hJ).action (cubicScalarSU hF (hJ.symm ▸ h₃) ω)) =
        project (collectiveUnit canonicalCubicUnary J.card canonicalCubicUnary_unitary))
    (symmetry : ∀ g, Commute (G.matrix g) (tensorPower canonicalCubicUnary (G.arity g))) :
    SatisfiesCliffordCondition G := by
  classical
  let D := canonicalCubicUnary
  let hD := canonicalCubicUnary_unitary
  let u (J : Finset (Fin (k+k))) : StandardSU F J.card →* AmbientGroup J.card :=
    if hJ : J.card = k then (physical J hJ).action else 1
  have hu (J : Finset (Fin (k+k))) (hJ : J.card = k) : u J = (physical J hJ).action := dite_eq_left hJ
  have hWidth (J : Finset (Fin (k+k))) (hJ : J.card = k) (g : StandardSU F J.card) :
      u J g ∈ widthGroup G J.card := by rw [hu J hJ]; exact huWidth J hJ g
  have hLocalCenter (J : Finset (Fin (k+k))) (hJ : J.card = k) :
      project (u J (cubicScalarSU hF (hJ.symm ▸ h₃) ω)) = project (collectiveUnit D J.card hD) := by
    rw [hu J hJ]; exact huZ J hJ
  obtain ⟨v,W,hW,hWQ,⟨β,hWconj⟩,hCanonical,hAlign⟩ := actual_doubled_core_aligns_canonical_blocks_with_normalizer
    hF G hk he h₃ V a r ha hr hV w hw C hC R hR ρ hUρ hρ hρQ m hCore ω hω u₀ hu₀ hz₀ u
    hWidth hLocalCenter
  choose canonical hCanonicalAction using hCanonical
  obtain ⟨ambient,hAmbientAction,_⟩ := canonical_WeilCore_and_projective_center hF (by omega : 3 ≤ k+k)
    (dvd_add h₃ h₃) w hw R hR ρ hUρ hρ hρQ
  let Wunit := Unitary.toUnits W
  let C' := Wunit*C
  have hUC' : GateSemantics.IsUnitary C'.val :=
    (show GateSemantics.IsUnitary W.val from Unitary.mem_iff.mp W.property).mul hUC
  have hC' : Commute C' (collectiveUnit D (k+k) hD) :=
    (show Commute Wunit (collectiveUnit D (k+k) hD) from Units.ext hWQ.eq).mul_left hC
  have hC'unit : toMatrixUnit C'.val hUC' = C' := Units.ext rfl
  have hCore' := derived_core_eq_after_normalizer G m ρ C Wunit hCore β hWconj
  have hTwist := actual_cubic_core_width_clifford_twists hF G (by omega : 4 ≤ k+k)
    (dvd_add h₃ h₃) w hw R hR ρ hUρ hρ hρQ C' hC' m hCore' symmetry
  refine cyclicClifford_of_matchedWeilCoresOnBlocks hF G (by omega) (by omega) he ((show Even (k+k) from ⟨k,rfl⟩))
    hwidth a r ha hr V D hV hD canonicalCubicUnary_cube canonicalCubicUnary_trace C'.val hUC'
    ambient physical canonical ?_ symmetry ?_
  · intro J hJ g
    rw [hC'unit,hCanonicalAction J hJ,← hu J hJ]
    exact hAlign J hJ g
  · intro x
    obtain ⟨L,hL,hLQ,hLg⟩ := hTwist x
    refine ⟨L.val,hL,hLQ,fun g => ?_⟩
    have hLunit : toMatrixUnit L.val hL.choose = Unitary.toUnits L := Units.ext rfl
    rw [hC'unit,hLunit,hAmbientAction]
    exact congrArg project (hLg g)

end
end AdditiveDichotomyRebuild.NativeCyclicChargeNormalizer
