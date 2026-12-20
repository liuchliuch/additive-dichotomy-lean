import AdditiveDichotomyRebuild.NativeTetrahedralPhysicalBlockAnchor
import AdditiveDichotomyRebuild.NativeTetrahedralCanonicalPermutationModel
import AdditiveDichotomyRebuild.NativeTetrahedralNaturalHom

/-! The actual permutation anchor determines the support of each placed
block. Restricting its natural action gives the canonical physical comparison. -/
namespace AdditiveDichotomyRebuild.NativeTetrahedral.BlockAlignment

open GateSemantics ProjectiveTower NativeFlowPlacementFamily NativeDihedralSocleExtraction
open NativeCanonicalWeilOrbits NativeCanonicalWeilTypes NativeCanonicalPauliFrame
open NativePauliNormalizerTrace NativeCyclicChargeNormalizer NativeTetrahedral
open NativeCanonicalWeilTrace (linearLabelAction)
open NativeExtraspecialOperatorBasis (project)
open NativeFiniteTowerCliffordAssemblyLocalAlgebras (supportPlacement)
open CFSG.ClassicalGroups.UnitaryFlag CFSG.LieType.Universal.Unitary CFSG.LieType.BorelTits
open scoped Matrix MatrixGroups

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]

private theorem placement_cast_enumeration {k s n : ℕ} (hs : s = k)
    (p : Placement s n) (U : AmbientGroup k) :
    placementUnitHom ((finCongr hs.symm).toEmbedding.trans p) U =
      placementUnitHom p (hs.symm ▸ U) := by
  cases hs
  have hp : (finCongr rfl).toEmbedding.trans p = p := by
    ext i
    rfl
  rw [hp]

private theorem cast_ambientHom_apply {U : Type} [Group U] {s t : ℕ}
    (h : s = t) (u : U →* AmbientGroup t) (a : U) :
    ((h.symm ▸ u : U →* AmbientGroup s) a) = (h.symm ▸ u a) := by
  cases h
  rfl

/-- The original placements of the core compare projectively to the
canonical placements in the anchored ambient coordinates. -/
theorem anchored_blocks_align_of_canonical_natural_actions
    (hF : Nat.card F = 4) (w : Fˣ) (hw : w ≠ 1) (G : GateLibrary) {m : ℕ}
    (hk : 20 ≤ m+1) (hOdd : Odd (m+1)) (h₃ : 3 ∣ m)
    [Group.IsPerfect (StandardSU F m)]
    (C : CanonicalTetrahedralOddCore hF w hw m)
    (f : StandardSU F m ≃* WidthResidual (widthGroup G (m+1)))
    (ν : WidthResidual (widthGroup G (3*(m+1))) →* SUid (unitaryInvolution F 2 1) (3*(m+1)))
    (hν : Function.Injective ν)
    (π : widthGroup G (3*(m+1)) →* WidthResidual (widthGroup G (3*(m+1))))
    (hπ : ∀ a, π a.val = a)
    (hAnchor : ∀ (a b : Fin (3*(m+1))) x,
      naturalWidthRepresentation ν (π (physicalWidthPermutation G (3*(m+1)) (Equiv.swap a b))) x =
        wireSwapLinear a b x)
    (W : AmbientGroup (3*(m+1)))
    (hAct : ∀ y : WidthResidual (widthGroup G (3*(m+1))),
      RealizesAction (standardSystem (3*(m+1))) (conjugationHom W y.val.val)
        (generalLinearWeilBinaryAction hF w hw (3*(m+1)) (ν y).val))
    (hCubic : ∀ y : WidthResidual (widthGroup G (3*(m+1))),
      Commute (conjugationHom W y.val.val) (cubicChargeUnit (3*(m+1)))) :
    ∀ (S : Finset (Fin (3*(m+1)))) (hS : S.card = m+1) (g : StandardSU F m),
      ∃ h : StandardSU F m,
        project (conjugationHom W (placementUnitHom (supportPlacement S)
          ((hS.symm ▸ ((widthGroup G (m+1)).subtype.comp
            ((WidthResidual (widthGroup G (m+1))).subtype.comp f.toMonoidHom))) g))) =
          project (placementUnitHom (supportPlacement S) ((hS.symm ▸ C.action) h)) := by
  intro S hS g
  let p := (finCongr hS.symm).toEmbedding.trans (supportPlacement S)
  let β := oddBlock_residualPlacement G p
    ((WidthResidual (widthGroup G (m+1))).subtype.comp f.toMonoidHom)
  have hr : m+1-1 = m := by omega
  letI : Group.IsPerfect (StandardSU F (m+1-1)) :=
    hr.symm ▸ (inferInstance : Group.IsPerfect (StandardSU F m))
  obtain ⟨hOff,hFix⟩ := actual_anchored_block_natural_support hF G hk hOdd h₃ w hw
    f ν hν π hπ hAnchor S hS
  let A := conjEquiv C.gramMatrix C.gram
  let τ (a : SUid (unitaryInvolution F 2 1) m) := C.action (A.symm a)
  have hτ (a : SUid (unitaryInvolution F 2 1) m) (L : SUid (unitaryInvolution F 2 1) (m+1))
      (hL : (Matrix.GeneralLinearGroup.toLin L.val).toLinearEquiv =
        oddNaturalAction C.naturalFrame (Matrix.GeneralLinearGroup.toLin a.val).toLinearEquiv) :
      RealizesAction (standardSystem (m+1)) (τ a) (generalLinearWeilBinaryAction hF w hw (m+1) L.val) := by
    change RealizesAction (standardSystem (m+1)) (C.action (A.symm a))
      (MulAut.congr (binaryFieldLabelEquiv hF w hw (m+1)).symm
        (linearLabelAction (Matrix.GeneralLinearGroup.toLin L.val).toLinearEquiv))
    rw [hL]
    have hPauli := C.actionPauli (A.symm a)
    change RealizesAction (standardSystem (m+1)) (C.action (A.symm a))
      (MulAut.congr (binaryFieldLabelEquiv hF w hw (m+1)).symm
        (linearLabelAction (oddNaturalAction C.naturalFrame
          (Matrix.GeneralLinearGroup.toLin (A (A.symm a)).val).toLinearEquiv))) at hPauli
    rw [A.apply_symm_apply] at hPauli
    exact hPauli
  have hfield : Nat.card F = (2^1)^2 := hF
  obtain ⟨P,hP⟩ := exists_wittMatrix hfield (3*(m+1))
  obtain ⟨Q,hQ⟩ := exists_wittMatrix hfield S.card
  obtain ⟨j,hj⟩ := anchored_tetrahedral_block_matches_canonical hF w hw S hS
    C.naturalFrame C.ones C.naturalHermitian (conjEquiv P hP) (conjEquiv Q hQ)
    (ν (β g)) (conjugationHom W (β g).val.val) (hAct (β g)) (hCubic (β g))
    (hOff g) (hFix g) τ hτ
    (fun a => matrixUnit_inv_eq_conjTranspose _ (C.actionUnitary (A.symm a)))
    (fun a => C.action_commutes_cubic (A.symm a))
  refine ⟨A.symm j,?_⟩
  rw [cast_ambientHom_apply hS, cast_ambientHom_apply hS, ← placement_cast_enumeration hS]
  exact hj

end
end AdditiveDichotomyRebuild.NativeTetrahedral.BlockAlignment
