import AdditiveDichotomyRebuild.NativeTetrahedralOddFrameClifford
import AdditiveDichotomyRebuild.NativeFlowPlacementFamilyTransport
import AdditiveDichotomyRebuild.FiniteLocalPauliCircuitSemantics
import AdditiveDichotomyRebuild.NativeTetrahedralCubicOrientation

/-! The first-wire block of the ordinary Weil lift acts on the original
binary Pauli labels by the natural action with the final coordinate fixed. -/
namespace AdditiveDichotomyRebuild.NativeTetrahedral.BlockAlignment

open GateSemantics ProjectiveTower Matrix PauliSamplingCoordinates PauliNormalForm
open FiniteLocalPauliCircuitSemantics MonomialCircuitEstimator TensorFrameReflection
open NativeCanonicalPauliFrame NativeCanonicalWeilOrbits NativeCanonicalWeilTrace NativeCanonicalWeilCenter
open NativeCanonicalWeilCentralizer NativePauliNormalizerTrace NativeCyclicChargeNormalizer
open NativeFlowPlacementFamily NativeCanonicalWeilTypes
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective NativeTetrahedral
open FiniteMomentCommutant
open CFSG.ClassicalGroups.UnitaryFlag CFSG.LocalAnalysis.ComponentInitial CFSG.LieType.BorelTits CFSG.LieType.Universal.Unitary
open scoped Matrix MatrixGroups

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

/-- Exact Pauli placement of a natural action on the leading block. -/
theorem placed_natural_action_fixes_final_label {F : Type} [Field F] [Finite F] [CharP F 2]
    (hF : Nat.card F=4) (w : Fˣ) (hw : w≠1) {m : ℕ}
    (a : (Fin m→F)≃ₗ[F](Fin m→F)) (A : AmbientGroup m)
    (hA : GateSemantics.IsUnitary A.val)
    (ha : RealizesAction (standardSystem m) A
      (MulAut.congr (binaryFieldLabelEquiv hF w hw m).symm (linearLabelAction a))) :
    RealizesAction (standardSystem (m+1)) (placementUnitHom (leadingPlacement m 1) A)
      (MulAut.congr (binaryFieldLabelEquiv hF w hw (m+1)).symm (linearLabelAction (extendNatural a))) := by
  classical
  let p := leadingPlacement m 1
  let E := binaryFieldLabelEquiv hF w hw m
  let E' := binaryFieldLabelEquiv hF w hw (m+1)
  let α := MulAut.congr E.symm (linearLabelAction a)
  let β := MulAut.congr E'.symm (linearLabelAction (extendNatural a))
  let U : Matrix.unitaryGroup (Bits m) ℂ := ⟨A.val,hA⟩
  have hU : Unitary.toUnits U=A := Units.ext rfl
  have hCliff := clifford_of_realizes_standard U α (hU.symm ▸ ha)
  have hInv : A⁻¹.val=A.val.conjTranspose := by rw [←hU] <;> rfl
  let W := placementUnitHom p A
  have hW : W⁻¹.val=W.val.conjTranspose := by
    rw [←map_inv,placementUnitHom_val,hInv,placementUnitHom_val,place_conjTranspose]
  have eqE (b : BinaryLabel m) : (E (α b)).toAdd=a (E b).toAdd := by
    rw [show E (α b)=linearLabelAction a (E b) from E.apply_symm_apply _,linearLabelAction_toAdd]
  have eqE' (b : BinaryLabel (m+1)) : (E' (β b)).toAdd=extendNatural a (E' b).toAdd := by
    rw [show E' (β b)=linearLabelAction (extendNatural a) (E' b) from E'.apply_symm_apply _,
      linearLabelAction_toAdd]
  let cut (b : BinaryLabel (m+1)) : BinaryLabel m :=
    (⟨fun i => b.1.bits i.castSucc⟩,⟨fun i => b.2.bits i.castSucc⟩)
  let lab {l : ℕ} (b : BinaryLabel l) : Label l := maskLabel b.1.bits b.2.bits
  have hCut (b : BinaryLabel (m+1)) : cut (β b)=α (cut b) := by
    apply E.injective
    apply Multiplicative.toAdd.injective
    rw [eqE]
    funext i
    have he := congrFun (eqE' b) i.castSucc
    change (E' (β b)).toAdd i.castSucc=Fin.snoc (α := fun _ => F)
      (a (Fin.init (E' b).toAdd)) ((E' b).toAdd (Fin.last m)) i.castSucc at he
    rw [Fin.snoc_castSucc] at he
    exact he
  have hLast (b : BinaryLabel (m+1)) : lab (β b) (Fin.last m)=lab b (Fin.last m) := by
    have h := congrFun (eqE' b) (Fin.last m)
    change (E' (β b)).toAdd (Fin.last m)=Fin.snoc (α := fun _ => F) (a (Fin.init (E' b).toAdd))
      ((E' b).toAdd (Fin.last m)) (Fin.last m) at h
    rw [Fin.snoc_last] at h
    have he : ((β b).1.bits (Fin.last m),(β b).2.bits (Fin.last m)) =
        (b.1.bits (Fin.last m),b.2.bits (Fin.last m)) :=
      binaryFieldValue_injective (w:F) w.ne_zero (fun h => hw (Units.ext h)) h
    exact congrArg (fun z : Bit×Bit => if z.1=0 then if z.2=0 then (0:Fin 4) else 3
      else if z.2=0 then 1 else 2) he
  have hLocal (b : BinaryLabel m) : signedPermutation A.val hCliff (lab b)=lab (α b) := by
    have hh := (realizesAction_iff (standardSystem m) _ _).mp ha b
    rw [MulAut.conj_apply,labelProjective_eq_maskPauli,labelProjective_eq_maskPauli,
      ←map_mul,←map_inv,←map_mul] at hh
    obtain ⟨c,hc⟩ := (project_eq_iff _ _).mp hh
    have hc' : conjugate A.val (pauli (lab b))=(c:ℂ)•pauli (lab (α b)) := by
      have h := congrArg Units.val hc
      change (A*pauliUnit (lab b)*A⁻¹).val=(scalarHom c*pauliUnit (lab (α b))).val at h
      simp only [Units.val_mul,hInv,scalarHom_val,smul_mul_assoc,Matrix.one_mul] at h
      change A.val * pauli (lab b) * A.val.conjTranspose =
        (c:ℂ) • pauli (lab (α b)) at h
      exact h
    have h := (clifford_signed_pauli_action A.val hCliff (lab b)).symm.trans hc'
    have hNZ : signedPhase A.val hCliff (lab b)≠0 := by
      intro hz
      have h := signedPhase_norm A.val hCliff (lab b)
      rw [hz,norm_zero] at h
      exact zero_ne_one h
    exact (signed_pauli_unique hNZ h).1
  have hLab (b : BinaryLabel (m+1)) : placedLabelPerm p (signedPermutation A.val hCliff) (lab b)=lab (β b) := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [placedLabelPerm_off p _ _ (Fin.last m) ?_,hLast]
      rintro ⟨j,hj⟩
      exact Fin.castSucc_ne_last j hj
    · change placedLabelPerm p (signedPermutation A.val hCliff) (lab b) (p j)=lab (β b) (p j)
      rw [placedLabelPerm_on]
      change signedPermutation A.val hCliff (lab (cut b)) j=lab (cut (β b)) j
      rw [hLocal,hCut]
  apply (realizesAction_iff (standardSystem (m+1)) _ _).mpr
  intro b
  rw [MulAut.conj_apply,labelProjective_eq_maskPauli,labelProjective_eq_maskPauli,
    ←map_mul,←map_inv,←map_mul]
  let c := signedPhase A.val hCliff (restrictLabel p (lab b))
  have hc : c≠0 := by
    intro hz
    have h := signedPhase_norm A.val hCliff (restrictLabel p (lab b))
    change ‖c‖=1 at h
    rw [hz,norm_zero] at h
    exact zero_ne_one h
  apply (project_eq_iff _ _).mpr
  refine ⟨Units.mk0 c hc,Units.ext ?_⟩
  change (W*pauliUnit (lab b)*W⁻¹).val=(scalarHom (Units.mk0 c hc)*pauliUnit (lab (β b))).val
  rw [Units.val_mul,Units.val_mul,Units.val_mul,scalarHom_val,smul_mul_assoc,Matrix.one_mul,hW,
    placementUnitHom_val]
  change conjugate (place p A.val) (pauli (lab b))=c•pauli (lab (β b))
  rw [place_signed_pauli_action p A.val hCliff,hLab]


/-- The actual placed ordinary canonical Weil core acts on the natural
sum-zero complement and is fixed by the original tetrahedral matrices. -/
theorem canonical_odd_core_realizes_and_fixed {F : Type} [Field F] [Finite F] [CharP F 2]
    (hF : Nat.card F=4) (w : Fˣ) (hw : w≠1) {m : ℕ}
    (T : StandardSU F m≃*SUid (unitaryInvolution F 2 1) m)
    [Group.IsPerfect (StandardSU F m)] (ρ : StandardSU F m→*AmbientGroup m)
    (hρU : FiniteMomentCommutant.IsUnitary ρ)
    (hρ : ∀ g, RealizesAction (standardSystem m) (ρ g) (canonicalWeilBinaryAction hF w hw T g))
    (hρC : ∀ g, Commute (collectiveUnit canonicalCubicUnary m canonicalCubicUnary_unitary) (ρ g))
    (Q : (Fin (m+1)→F)≃ₗ[F](Fin (m+1)→F))
    (hQ : Q (Pi.single (Fin.last m) 1)=(fun _ => 1)) (W : AmbientGroup (m+1))
    (hW : RealizesAction (standardSystem (m+1)) W
      (MulAut.congr (binaryFieldLabelEquiv hF w hw (m+1)).symm (linearLabelAction Q)))
    (hWC : Commute W (collectiveUnit canonicalCubicUnary (m+1) canonicalCubicUnary_unitary)) :
    let n := m+1
    let σ := conjugatedPlacedCore ρ W
    let a (g : StandardSU F m) := (Matrix.GeneralLinearGroup.toLin (T g).val).toLinearEquiv
    (∀ g, RealizesAction (standardSystem n) (σ g)
      (MulAut.congr (binaryFieldLabelEquiv hF w hw n).symm (linearLabelAction (oddNaturalAction Q (a g))))) ∧
    ∀ g, Fixed (matrixValue σ g) := by
  intro n σ a
  let s := standardSystem n
  let e := binaryFieldLabelEquiv hF w hw n
  let W₀ := MulAut.congr e.symm (linearLabelAction Q)
  let E (g : StandardSU F m) := MulAut.congr e.symm (linearLabelAction (extendNatural (a g)))
  let D (g : StandardSU F m) := MulAut.congr e.symm (linearLabelAction (oddNaturalAction Q (a g)))
  have hReal (g : StandardSU F m) : RealizesAction s (σ g) (D g) := by
    have hU : GateSemantics.IsUnitary (ρ g).val :=
      ⟨hρU g,mul_eq_one_comm.mp (hρU g)⟩
    have hP : RealizesAction s (placementUnitHom (leadingPlacement m 1) (ρ g)) (E g) :=
      placed_natural_action_fixes_final_label hF w hw (a g) (ρ g) hU (hρ g)
    have h := realizes_mul s (realizes_mul s hW hP) (realizes_inv s hW)
    change RealizesAction s (W*placementUnitHom (leadingPlacement m 1) (ρ g)*W⁻¹) (D g)
    have hD : W₀*E g*W₀⁻¹=D g := by
      let L := MulAut.congr e.symm
      change L (linearLabelAction Q)*L (linearLabelAction (extendNatural (a g)))*
        (L (linearLabelAction Q))⁻¹=L (linearLabelAction (oddNaturalAction Q (a g)))
      rw [←map_mul L,←map_inv L,←map_mul L]
      apply congrArg L
      ext b
      rfl
    rw [←hD]
    exact h
  refine ⟨hReal,?_⟩
  let uX : BinaryLabel n := (⟨fun _ => 1⟩,1)
  let uZ : BinaryLabel n := (1,⟨fun _ => 1⟩)
  obtain ⟨_,_,hX,hZ⟩ := standard_axis_labels (Fin.last m)
  obtain ⟨hEX,hEZ⟩ := binary_field_global_axes hF w hw n
  have hFix (g : StandardSU F m) (p : BinaryLabel n) (c : F)
      (hp : (e p).toAdd=c•(fun _ => 1)) : D g p=p := by
    apply e.injective
    apply Multiplicative.toAdd.injective
    change (e (D g p)).toAdd=(e p).toAdd
    have hd : e (D g p)=linearLabelAction (oddNaturalAction Q (a g)) (e p) := e.apply_symm_apply _
    rw [hd,linearLabelAction_toAdd,hp]
    exact oddNaturalAction_fixes_onesLine Q hQ (a g) c
  have hc (g : StandardSU F m) (p : BinaryLabel n) (hp : D g p=p) :
      Commute (labelProjective s p) (project (σ g)) := by
    have h := (realizesAction_iff s _ _).mp (hReal g) p
    rw [hp,MulAut.conj_apply] at h
    exact ((mul_inv_eq_iff_eq_mul).mp h).symm
  have hWRot := (commutes_collectiveRotation_of_canonicalCubic W hWC).symm
  apply fixed_of_perfect_projective_tetrahedral σ
  · intro g
    have hx := hc g uX (hFix g uX 1 (by simpa only [one_smul] using hEX))
    rwa [show labelProjective s uX=project (collectiveAxisUnit n 1) from hX] at hx
  · intro g
    have hz := hc g uZ (hFix g uZ (w:F) hEZ)
    rwa [show labelProjective s uZ=project (collectiveAxisUnit n 3) from hZ] at hz
  · intro g
    have hR := (commutes_collectiveRotation_of_canonicalCubic (ρ g) (hρC g).symm).symm
    have hRm : Commute (tensorPower rotation m) (ρ g).val := congrArg Units.val hR.eq
    have hP : Commute (collectiveRotationUnit n) (placementUnitHom (leadingPlacement m 1) (ρ g)) :=
      Units.ext (tensorPower_commute_place (leadingPlacement m 1) rotation hRm).eq
    exact ((hWRot.mul_right hP).mul_right hWRot.inv_right).map project

end
end AdditiveDichotomyRebuild.NativeTetrahedral.BlockAlignment
