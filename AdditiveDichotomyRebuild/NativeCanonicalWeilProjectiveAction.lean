import AdditiveDichotomyRebuild.NativeCanonicalWeilNormalizedRoots
import AdditiveDichotomyRebuild.NativeCyclicWeilCoordinateClifford
import AdditiveDichotomyRebuild.NativeTetrahedralCubicRigidity
import AdditiveDichotomyRebuild.NativeFrameTowerTransport

/-! The charge-preserving projective representation of the natural
unitary core exists directly from the Pauli action. Its coordinate
permutations are the literal physical wire permutations. -/
namespace AdditiveDichotomyRebuild.NativeCyclicChargeNormalizer

open GateSemantics Matrix ProjectiveTower PauliSamplingCoordinates NativeCanonicalPauliFrame
open NativeCanonicalWeilTrace NativeCanonicalWeilCentralizer NativeCanonicalWeilCenter
open NativeCanonicalWeilTypes NativeCanonicalWeilOrbits NativePauliNormalizerTrace
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective
open NativeTetrahedral NativeFrameTowerTransport
open CFSG.ClassicalGroups.UnitaryFlag CFSG.LieType.Universal.Unitary CFSG.LieType.BorelTits
open scoped BigOperators Matrix MatrixGroups
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

/-- Build the projective action with exact charge-centralizing unitary
representatives. The ordinary perfect lift is not needed for this action. -/
theorem exists_cubic_projective_action {H : Type*} [Group H] (n : ℕ)
    (α : H→*MulAut (BinaryLabel n)) (τ : MulAut (BinaryLabel n))
    (hτ : RealizesAction (standardSystem n) (collectiveUnit canonicalCubicUnary n canonicalCubicUnary_unitary) τ)
    (hfree : ∀ p, τ p=p → p=1)
    (hpair : ∀ g p q, pairingValue (α g p) (α g q)=pairingValue p q)
    (hcomm : ∀ g, Function.Commute (α g) τ) :
    ∃ (P : H→*ProjectiveMatrixGroup (Bits n)) (U : H→Matrix.unitaryGroup (Bits n) ℂ),
      (∀ g, P g=project (Unitary.toUnits (U g))) ∧
      (∀ g, RealizesAction (standardSystem n) (Unitary.toUnits (U g)) (α g)) ∧
      ∀ g, Commute (collectiveUnit canonicalCubicUnary n canonicalCubicUnary_unitary) (Unitary.toUnits (U g)) := by
  let S := standardSystem n
  let D := collectiveUnit canonicalCubicUnary n canonicalCubicUnary_unitary
  have hx (g : H) : ∃ U : Matrix.unitaryGroup (Bits n) ℂ,
      RealizesAction S (Unitary.toUnits U) (α g) ∧ Commute (project (Unitary.toUnits U)) (project D) := by
    obtain ⟨U,_,hu⟩ := exists_clifford_realizes_pairing_automorphism (α g) (hpair g)
    obtain ⟨p,hp,hc⟩ := exists_commuting_correction S (Unitary.toUnits U) D (α g) τ hu
      hτ (hcomm g) hfree
    let V : Matrix.unitaryGroup (Bits n) ℂ := ⟨S.representative p,S.unitary p⟩
    have hv : Unitary.toUnits (V*U) = S.representative p * Unitary.toUnits U := Units.ext rfl
    exact ⟨V*U,hv.symm ▸ hp,hv.symm ▸ hc⟩
  choose U hU hC using hx
  let P : H→*ProjectiveMatrixGroup (Bits n) :=
    { toFun := fun g => project (Unitary.toUnits (U g))
      map_one' := by
        have h₁ : RealizesAction S 1 (α 1) := (realizesAction_iff S _ _).mpr (by simp)
        simpa only [map_one] using commuting_lift_unique S (Unitary.toUnits (U 1)) 1 D
          (α 1) τ (hU 1) h₁ hτ (hC 1) (by simp only [map_one]; exact Commute.one_left _) hfree
      map_mul' := fun g k => by
        have hmul : RealizesAction S (Unitary.toUnits (U g)*Unitary.toUnits (U k)) (α (g*k)) := by
          rw [map_mul]
          exact realizes_mul S (hU g) (hU k)
        have he := commuting_lift_unique S (Unitary.toUnits (U (g*k)))
          (Unitary.toUnits (U g)*Unitary.toUnits (U k)) D (α (g*k)) τ (hU _) hmul
          hτ (hC _) (by rw [map_mul]; exact (hC g).mul_left (hC k)) hfree
        simpa only [map_mul] using he }
  refine ⟨P,U,fun _ => rfl,hU,?_⟩
  intro g
  exact (commute_of_projective_commute (Unitary.toUnits (U g)) D (hC g)
    (collectiveMatrix_trace_ne_zero _ _ canonicalCubicUnary_trace)).symm

variable {F : Type} [Field F] [Finite F] [CharP F 2] {n : ℕ}

/-- The four-field natural action is read on the literal standard binary
Pauli labels. -/
theorem generalLinearWeilBinaryAction_field_apply (hF : Nat.card F=4) (w : Fˣ) (hw : w≠1)
    (M : GL (Fin n) F) (p : BinaryLabel n) :
    let e := binaryFieldLabelEquiv hF w hw n
    (e (generalLinearWeilBinaryAction hF w hw n M p)).toAdd=M.val *ᵥ (e p).toAdd := by
  intro e
  let A := (Matrix.GeneralLinearGroup.toLin M).toLinearEquiv
  change (e (e.symm (linearLabelAction A (e p)))).toAdd = _
  rw [e.apply_symm_apply,linearLabelAction_toAdd]
  rfl

/-- A literal orthonormal coordinate permutation has the physical wire
permutation as its actual charge-centralizing lift. -/
theorem physicalPermutation_realizes_fourField (hF : Nat.card F=4) (w : Fˣ) (hw : w≠1)
    (σ : Equiv.Perm (Fin n)) (M : GL (Fin n) F) (hM : M.val=(σ⁻¹).permMatrix F) :
    RealizesAction (standardSystem n) (physicalPermutationHom n σ)
      (generalLinearWeilBinaryAction hF w hw n M) := by
  let α := generalLinearWeilBinaryAction hF w hw n M
  apply (realizesAction_iff (standardSystem n) _ _).mpr
  intro p
  let q := α p
  have hf (i : Fin n) := congrFun (generalLinearWeilBinaryAction_field_apply hF w hw M p) i
  rw [hM,Matrix.permMatrix_mulVec] at hf
  have hb (i : Fin n) : (q.1.bits i,q.2.bits i)=(p.1.bits (σ.symm i),p.2.bits (σ.symm i)) := by
    apply binaryFieldValue_injective (w:F) w.ne_zero (fun h => hw (Units.ext h))
    exact hf i
  have hmask : maskLabel q.1.bits q.2.bits=permuteLabel σ (maskLabel p.1.bits p.2.bits) := by
    funext i
    change maskLabel q.1.bits q.2.bits i = maskLabel p.1.bits p.2.bits (σ.symm i)
    have hx : q.1.bits i = p.1.bits (σ.symm i) := congrArg Prod.fst (hb i)
    have hz : q.2.bits i = p.2.bits (σ.symm i) := congrArg Prod.snd (hb i)
    simp only [maskLabel,hx,hz]
  rw [labelProjective_eq_maskPauli,show α p=q from rfl,labelProjective_eq_maskPauli,hmask,
      MulAut.conj_apply,←map_mul,←map_inv,←map_mul]
  apply congrArg project
  apply Units.ext
  change physicalPermutation σ * pauli (maskLabel p.1.bits p.2.bits) * (physicalPermutation σ)ᴴ = _
  exact pauli_relabel σ _

/-- The projective unitary model in orthonormal coordinates has a direct
Pauli implementation at any arity. -/
theorem exists_orthonormal_projective_Weil_action (hF : Nat.card F=4) (w : Fˣ) (hw : w≠1) :
    ∃ (P : SUid (unitaryInvolution F 2 1) n→*ProjectiveMatrixGroup (Bits n))
      (U : SUid (unitaryInvolution F 2 1) n→Matrix.unitaryGroup (Bits n) ℂ),
      (∀ g, P g=project (Unitary.toUnits (U g))) ∧
      (∀ g, RealizesAction (standardSystem n) (Unitary.toUnits (U g))
        (generalLinearWeilBinaryAction hF w hw n g.val)) ∧
      (∀ g, Commute (collectiveUnit canonicalCubicUnary n canonicalCubicUnary_unitary) (Unitary.toUnits (U g))) ∧
      ∀ g (σ : Equiv.Perm (Fin n)), g.val.val=(σ⁻¹).permMatrix F →
        P g=project (physicalPermutationHom n σ) := by
  let H := SUid (unitaryInvolution F 2 1) n
  let e := binaryFieldLabelEquiv hF w hw n
  let α := (generalLinearWeilBinaryAction hF w hw n).comp H.subtype
  let τ := canonicalCubicBinaryAction hF w hw n
  have hα (g : H) (p : BinaryLabel n) : (e (α g p)).toAdd=g.val.val *ᵥ (e p).toAdd :=
    generalLinearWeilBinaryAction_field_apply hF w hw g.val p
  have hτ (p : BinaryLabel n) : (e (τ p)).toAdd=(w:F) • (e p).toAdd := by
    change (e (e.symm (linearLabelAction (scalarLinearAction w) (e p)))).toAdd = _
    rw [e.apply_symm_apply,linearLabelAction_toAdd]
    rfl
  have hf (p : BinaryLabel n) (hp : τ p=p) : p=1 := by
    apply e.injective
    rw [map_one]
    apply scalarLabel_fixedFree w hw
    apply Multiplicative.toAdd.injective
    have he := congrArg (fun q => (e q).toAdd) hp
    rw [hτ] at he
    exact he
  have hPa (g : H) (p q : BinaryLabel n) : pairingValue (α g p) (α g q)=pairingValue p q := by
    let M := g.val.val
    let A := (Matrix.GeneralLinearGroup.toLin g.val).toLinearEquiv
    have hiso : ∀ x y, gramForm (fourField hF) (1:Matrix (Fin n) (Fin n) F) (A x) (A y) =
      gramForm (fourField hF) (1:Matrix (Fin n) (Fin n) F) x y := by
      apply (gramForm_isometry_iff (fourField hF) (1:Matrix (Fin n) (Fin n) F) M).mpr
      have hbar : M.map (fourField hF).bar=M.map (unitaryInvolution F 2 1) := by
        ext i j
        exact ((fourField hF).bar_apply (M i j)).trans (unitaryInvolution_apply F 2 1 (M i j)).symm
      rw [hbar,Matrix.mul_one]
      exact g.property.2
    exact preserves_binary_pauli_pairing_of_preserves_hermitian hF w hw A hiso p q
  have hcomm (g : H) : Function.Commute (α g) τ := by
    intro p
    apply e.injective
    apply Multiplicative.toAdd.injective
    rw [hα,hτ,hτ,hα,Matrix.mulVec_smul]
  obtain ⟨P,U,hP,hU,hC⟩ := exists_cubic_projective_action n α τ
    (canonicalCubicBinaryAction_realized hF w hw) hf hPa hcomm
  refine ⟨P,U,hP,hU,hC,?_⟩
  intro g σ hg
  rw [hP]
  apply commuting_lift_unique (standardSystem n) _ _
    (collectiveUnit canonicalCubicUnary n canonicalCubicUnary_unitary) (α g) τ (hU g)
    (physicalPermutation_realizes_fourField hF w hw σ g.val hg)
    (canonicalCubicBinaryAction_realized hF w hw) ((hC g).symm.map project) ?_ hf
  apply Commute.map
  change Commute (physicalPermutationHom n σ) (collectiveUnit canonicalCubicUnary n canonicalCubicUnary_unitary)
  apply Units.ext
  exact (tensorPower_commutes_physicalPermutation canonicalCubicUnary σ).symm

/-- A natural unitary matrix of arbitrary determinant has a charge-commuting
Pauli lift. This implements the unitary part of a semilinear automorphism. -/
theorem exists_cubic_charge_lift_of_unitary_natural (hF : Nat.card F=4) (w : Fˣ) (hw : w≠1)
    (B : GL (Fin n) F) (hB : conjTr (unitaryInvolution F 2 1) B.val*B.val=1) :
    ∃ V : MatUnit (Bits n),
      Commute (collectiveUnit canonicalCubicUnary n canonicalCubicUnary_unitary) V ∧
      RealizesAction (standardSystem n) V (generalLinearWeilBinaryAction hF w hw n B) := by
  let e := binaryFieldLabelEquiv hF w hw n
  let S := standardSystem n
  let D := collectiveUnit canonicalCubicUnary n canonicalCubicUnary_unitary
  let α := generalLinearWeilBinaryAction hF w hw n B
  let τ := canonicalCubicBinaryAction hF w hw n
  have hα (p : BinaryLabel n) : (e (α p)).toAdd=B.val *ᵥ (e p).toAdd :=
    generalLinearWeilBinaryAction_field_apply hF w hw B p
  have hτ (p : BinaryLabel n) : (e (τ p)).toAdd=(w:F)•(e p).toAdd := by
    change (e (e.symm (linearLabelAction (scalarLinearAction w) (e p)))).toAdd = _
    rw [e.apply_symm_apply,linearLabelAction_toAdd]
    rfl
  have hf (p : BinaryLabel n) (hp : τ p=p) : p=1 := by
    apply e.injective
    rw [map_one]
    apply scalarLabel_fixedFree w hw
    apply Multiplicative.toAdd.injective
    have he := congrArg (fun q => (e q).toAdd) hp
    rw [hτ] at he
    exact he
  have hPa (p q : BinaryLabel n) : pairingValue (α p) (α q)=pairingValue p q := by
    let A := (Matrix.GeneralLinearGroup.toLin B).toLinearEquiv
    have hiso : ∀ x y, gramForm (fourField hF) (1:Matrix (Fin n) (Fin n) F) (A x) (A y) =
        gramForm (fourField hF) (1:Matrix (Fin n) (Fin n) F) x y := by
      apply (gramForm_isometry_iff (fourField hF) (1:Matrix (Fin n) (Fin n) F) B.val).mpr
      have hbar : B.val.map (fourField hF).bar=B.val.map (unitaryInvolution F 2 1) := by
        ext i j
        exact ((fourField hF).bar_apply (B.val i j)).trans (unitaryInvolution_apply F 2 1 (B.val i j)).symm
      rw [hbar,Matrix.mul_one]
      exact hB
    exact preserves_binary_pauli_pairing_of_preserves_hermitian hF w hw A hiso p q
  have hcomm : Function.Commute α τ := by
    intro p
    apply e.injective
    apply Multiplicative.toAdd.injective
    rw [hα,hτ,hτ,hα,Matrix.mulVec_smul]
  obtain ⟨U,_,hu⟩ := exists_clifford_realizes_pairing_automorphism α hPa
  obtain ⟨p,hp,hc⟩ := exists_commuting_correction S (Unitary.toUnits U) D α τ hu
    (canonicalCubicBinaryAction_realized hF w hw) hcomm hf
  exact ⟨S.representative p*Unitary.toUnits U,
    (commute_of_projective_commute _ D hc (collectiveMatrix_trace_ne_zero _ _ canonicalCubicUnary_trace)).symm,hp⟩

end
end AdditiveDichotomyRebuild.NativeCyclicChargeNormalizer
