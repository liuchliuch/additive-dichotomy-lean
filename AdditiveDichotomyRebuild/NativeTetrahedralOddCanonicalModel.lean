import AdditiveDichotomyRebuild.NativeTetrahedralOddPlacedAction
import AdditiveDichotomyRebuild.NativeCyclicWeilCanonicalCore
import AdditiveDichotomyRebuild.NativeCanonicalWeilChargeProjective
import AdditiveDichotomyRebuild.NativeWeilFusionCapacityBinary

/-! The canonical odd core, its literal (F_4) action, and its
physical fixedness and commutant dimension are constructed together. -/
namespace AdditiveDichotomyRebuild.NativeTetrahedral.BlockAlignment

open GateSemantics ProjectiveTower Matrix Representation
open NativeCanonicalWeilOrbits NativeCanonicalWeilCenter NativeCanonicalPauliFrame
open NativeCanonicalWeilTypes NativeCanonicalWeilCentralizer NativePauliNormalizerTrace
open NativeCanonicalWeilTrace
open NativeCyclicChargeNormalizer NativeExtraspecialOperatorBasis
open NativeExtraspecialPauliFrameProjective NativeTetrahedral FiniteMomentCommutant
open NativeWeilFusionCapacity NativeFlowPlacementFamily
open NativeInversePlacement
open CFSG.ClassicalGroups.UnitaryFlag CFSG.LieType.Universal.Unitary CFSG.LieType.BorelTits
open scoped Matrix MatrixGroups

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]

/-- The actual canonical model keeps the natural and physical changes
of frame selected before the core elements. -/
structure CanonicalTetrahedralOddCore
    (hF : Nat.card F=4) (w : Fˣ) (hw : w≠1) (m : ℕ) where
  gramMatrix : GL (Fin m) F
  gram : conjTr (unitaryInvolution F 2 1) gramMatrix.val*gramMatrix.val=antidiag m
  evenAction : StandardSU F m →* AmbientGroup m
  evenUnitary : FiniteMomentCommutant.IsUnitary evenAction
  evenDim : Module.finrank ℂ (commutant (matrixRepresentation evenAction))=3
  evenCubic : ∀ g, Commute (cubicChargeUnit m) (evenAction g)
  evenPauli : ∀ g, RealizesAction (standardSystem m) (evenAction g)
    (canonicalWeilBinaryAction hF w hw (conjEquiv gramMatrix gram) g)
  naturalFrame : (Fin (m+1)→F)≃ₗ[F](Fin (m+1)→F)
  ones : naturalFrame (Pi.single (Fin.last m) 1)=(fun _ => 1)
  sum : ∀ x, wireSum (naturalFrame x)=x (Fin.last m)
  naturalGram : ∀ x y,
    gramForm (fourField hF) (1 : Matrix (Fin (m+1)) (Fin (m+1)) F)
      (naturalFrame x) (naturalFrame y) =
    gramForm (fourField hF) (1 : Matrix (Fin (m+1)) (Fin (m+1)) F) x y
  physicalFrame : Matrix.unitaryGroup (Bits (m+1)) ℂ
  physicalClifford : IsCliffordUnitary physicalFrame.val
  physicalPauli : RealizesAction (standardSystem (m+1)) (Unitary.toUnits physicalFrame)
    (MulAut.congr (binaryFieldLabelEquiv hF w hw (m+1)).symm (linearLabelAction naturalFrame))
  physicalCubic : Commute (Unitary.toUnits physicalFrame) (cubicChargeUnit (m+1))
  actionPauli : ∀ g, RealizesAction (standardSystem (m+1))
    (conjugatedPlacedCore evenAction (Unitary.toUnits physicalFrame) g)
    (MulAut.congr (binaryFieldLabelEquiv hF w hw (m+1)).symm (linearLabelAction
      (oddNaturalAction naturalFrame
        (Matrix.GeneralLinearGroup.toLin ((conjEquiv gramMatrix gram) g).val).toLinearEquiv)))
  actionFixed : ∀ g, Fixed (matrixValue (conjugatedPlacedCore evenAction (Unitary.toUnits physicalFrame)) g)
  actionClifford : ∀ g,
    IsCliffordUnitary (matrixValue (conjugatedPlacedCore evenAction (Unitary.toUnits physicalFrame)) g)
  actionDim : Module.finrank ℂ
    (commutant (matrixRepresentation (conjugatedPlacedCore evenAction (Unitary.toUnits physicalFrame))))=12

abbrev CanonicalTetrahedralOddCore.action {hF : Nat.card F=4} {w : Fˣ} {hw : w≠1} {m : ℕ}
    (D : CanonicalTetrahedralOddCore hF w hw m) :=
  conjugatedPlacedCore D.evenAction (Unitary.toUnits D.physicalFrame)

theorem CanonicalTetrahedralOddCore.actionUnitary {hF : Nat.card F=4} {w : Fˣ} {hw : w≠1}
    {m : ℕ} (D : CanonicalTetrahedralOddCore hF w hw m) (g : StandardSU F m) :
    GateSemantics.IsUnitary (D.action g).val := by
  let n := m+1
  let W := Unitary.toUnits D.physicalFrame
  let p := leadingPlacement m 1
  have hW : W ∈ unitarySubgroup n := by
    exact ⟨Matrix.mem_unitaryGroup_iff'.mp D.physicalFrame.property,
      Matrix.mem_unitaryGroup_iff.mp D.physicalFrame.property⟩
  have hρ : GateSemantics.IsUnitary (D.evenAction g).val :=
    ⟨D.evenUnitary g,mul_eq_one_comm.mp (D.evenUnitary g)⟩
  have hP : placementUnitHom p (D.evenAction g) ∈ unitarySubgroup n := by
    change GateSemantics.IsUnitary (placementUnitHom p (D.evenAction g)).val
    rw [placementUnitHom_val]
    exact place_isUnitary p hρ
  exact (unitarySubgroup n).mul_mem ((unitarySubgroup n).mul_mem hW hP)
    ((unitarySubgroup n).inv_mem hW)

/-- The actual even action is faithful because its literal Pauli
labels give the faithful natural action of the full ordinary SU. -/
theorem CanonicalTetrahedralOddCore.evenAction_injective {hF : Nat.card F=4} {w : Fˣ}
    {hw : w≠1} {m : ℕ} (D : CanonicalTetrahedralOddCore hF w hw m) :
    Function.Injective D.evenAction := by
  intro g j h
  let T := conjEquiv D.gramMatrix D.gram
  let e := binaryFieldLabelEquiv hF w hw m
  let α := canonicalWeilBinaryAction hF w hw T
  let s := standardSystem m
  have hα (p : BinaryLabel m) : α g p = α j p := by
    apply projective_representatives_injective s
    have hg := (realizesAction_iff s (D.evenAction g) (α g)).mp (D.evenPauli g) p
    have hj := (realizesAction_iff s (D.evenAction j) (α j)).mp (D.evenPauli j) p
    rw [h] at hg
    exact hg.symm.trans hj
  apply T.injective
  apply Subtype.ext
  apply Units.ext
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro v
  let p := e.symm (Multiplicative.ofAdd v)
  have hp : (e p).toAdd=v := congrArg Multiplicative.toAdd (e.apply_symm_apply _)
  have he := congrArg (fun q => (e q).toAdd) (hα p)
  change (e (canonicalWeilBinaryAction hF w hw T g p)).toAdd =
    (e (canonicalWeilBinaryAction hF w hw T j p)).toAdd at he
  rw [canonicalWeilBinaryAction_field_apply,canonicalWeilBinaryAction_field_apply,hp] at he
  exact he

/-- Ordered placement and the physical frame preserve faithfulness. -/
theorem CanonicalTetrahedralOddCore.action_injective {hF : Nat.card F=4} {w : Fˣ}
    {hw : w≠1} {m : ℕ} (D : CanonicalTetrahedralOddCore hF w hw m) :
    Function.Injective D.action := by
  intro g j h
  let W := Unitary.toUnits D.physicalFrame
  let p := leadingPlacement m 1
  change W*placementUnitHom p (D.evenAction g)*W⁻¹ =
    W*placementUnitHom p (D.evenAction j)*W⁻¹ at h
  have hp := mul_left_cancel (mul_right_cancel h)
  apply D.evenAction_injective
  apply Units.ext
  apply place_injective p
  simpa only [placementUnitHom_val] using congrArg Units.val hp

theorem exists_canonical_tetrahedral_odd_core (hF : Nat.card F=4) (w : Fˣ) (hw : w≠1)
    {m : ℕ} (hm : 8 ≤ m) (he : Even m) (hn : Odd (m + 1)) :
    Nonempty (CanonicalTetrahedralOddCore hF w hw m) := by
  obtain ⟨R,hR⟩ := exists_wittMatrix (p:=2) (f:=1) hF m
  let T := conjEquiv R hR
  obtain ⟨ρ,hρU,hρ,hρQ⟩ := exists_canonical_cubic_Weil_representation hF he hm w hw T
  have hρC (g : StandardSU F m) : Commute (cubicChargeUnit m) (ρ g) :=
    (commute_of_projective_commute (ρ g) (cubicChargeUnit m) (hρQ g)
      (collectiveMatrix_trace_ne_zero canonicalCubicUnary m canonicalCubicUnary_trace)).symm
  obtain ⟨core,hCore⟩ := canonical_WeilCore_without_center hF (by omega) w hw R hR ρ hρU hρ hρQ
  have hDim : Module.finrank ℂ (commutant (matrixRepresentation ρ))=3 := hCore ▸ core.commutantDim
  obtain ⟨Q,W,hQ,hSum,hIso,hWC,hWP,hWComm,_,_⟩ := exists_odd_tetrahedral_frame_clifford hF w hw hn
  letI : Group.IsPerfect (StandardSU F m) := standardSU_perfect (K := F) (r := m) hF (by omega)
  obtain ⟨hAct,hFix⟩ := canonical_odd_core_realizes_and_fixed hF w hw T ρ hρU hρ hρC
    Q hQ (Unitary.toUnits W) hWP hWComm
  have hCliff (g : StandardSU F m) : IsCliffordUnitary (matrixValue ρ g) := by
    let U : Matrix.unitaryGroup (Bits m) ℂ := ⟨(ρ g).val,⟨hρU g,mul_eq_one_comm.mp (hρU g)⟩⟩
    have hU : Unitary.toUnits U=ρ g := Units.ext rfl
    exact clifford_of_realizes_standard U _ (hU.symm ▸ hρ g)
  exact ⟨⟨R,hR,ρ,hρU,hDim,hρC,hρ,Q,hQ,hSum,hIso,W,hWC,hWP,hWComm,hAct,hFix,
    conjugatedPlacedCore_clifford ρ W hCliff hWC,
    commutant_finrank_twelve_of_conjugate_placed_weil ρ (Unitary.toUnits W) hDim⟩⟩

end
end AdditiveDichotomyRebuild.NativeTetrahedral.BlockAlignment
