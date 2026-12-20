import AdditiveDichotomyRebuild.NativeCyclicWeilCanonicalCubic
import AdditiveDichotomyRebuild.NativeCyclicWeilCoordinateEmbedding
import AdditiveDichotomyRebuild.FiniteLocalPauliCircuitSemantics
import AdditiveDichotomyRebuild.NativeTetrahedralPlacement

/-! Canonical ordinary Weil lifts agree on the literal block embeddings.
Local Clifford conjugation is compared through the actual physical placement. -/
namespace AdditiveDichotomyRebuild.NativeCyclicChargeNormalizer

open GateSemantics Matrix ProjectiveTower MonomialCircuitEstimator PauliSamplingCoordinates
open NativeCanonicalWeilOrbits NativeCanonicalWeilTypes NativeCanonicalWeilTrace NativeCanonicalWeilCenter
open NativeCanonicalPauliFrame NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective
open NativePauliNormalizerTrace NativeCanonicalWeilCentralizer NativeFlowPlacementFamily
open NativeFiniteTowerCliffordAssemblyLocalAlgebras FiniteLocalPauliCircuitSemantics
open TensorMonomialReflection NativeTetrahedral
open CFSG.LieType.Universal.Unitary CFSG.LieType.BorelTits
open scoped Matrix

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

variable {F : Type} [Field F] [Finite F] [CharP F 2] {n : ℕ}

def coordinateBlockCore (S : Finset (Fin n))
    (T : StandardSU F n ≃* SUid (unitaryInvolution F 2 1) n)
    (U : StandardSU F S.card ≃* SUid (unitaryInvolution F 2 1) S.card) :
    StandardSU F S.card →* StandardSU F n :=
  T.symm.toMonoidHom.comp ((extendSupportSUid S (unitaryInvolution F 2 1)).comp U.toMonoidHom)

theorem coordinateBlockCore_injective (S : Finset (Fin n))
    (T : StandardSU F n ≃* SUid (unitaryInvolution F 2 1) n)
    (U : StandardSU F S.card ≃* SUid (unitaryInvolution F 2 1) S.card) :
    Function.Injective (coordinateBlockCore S T U) :=
  T.symm.injective.comp ((extendSupportSUid_injective S _).comp U.injective)

theorem coordinateBlockCore_matrix (S : Finset (Fin n))
    (T : StandardSU F n ≃* SUid (unitaryInvolution F 2 1) n)
    (U : StandardSU F S.card ≃* SUid (unitaryInvolution F 2 1) S.card)
    (g : StandardSU F S.card) :
    (T (coordinateBlockCore S T U g)).val.val = extendSupportMatrix S (U g).val.val := by
  change (T (T.symm (extendSupportSUid S _ (U g)))).val.val = _
  rw [T.apply_symm_apply]
  rfl

theorem coordinateBlockCore_supported (S : Finset (Fin n))
    (T : StandardSU F n ≃* SUid (unitaryInvolution F 2 1) n)
    (U : StandardSU F S.card ≃* SUid (unitaryInvolution F 2 1) S.card)
    (g : StandardSU F S.card) :
    HasCoordinateSupport S (T (coordinateBlockCore S T U g)).val.val := by
  rw [coordinateBlockCore_matrix S T U g]
  exact extendSupportMatrix_supported S _

private def restrictBinary {k : ℕ} (p : Placement k n) (b : BinaryLabel n) : BinaryLabel k :=
  (⟨b.1.bits ∘ p⟩,⟨b.2.bits ∘ p⟩)

private def maskOfBinary {k : ℕ} (b : BinaryLabel k) : Label k := maskLabel b.1.bits b.2.bits

private theorem binaryFieldLabelEquiv_restrict (hF : Nat.card F = 4) (w : Fˣ) (hw : w ≠ 1)
    {k : ℕ} (p : Placement k n) (b : BinaryLabel n) :
    (binaryFieldLabelEquiv hF w hw k (restrictBinary p b)).toAdd =
      (binaryFieldLabelEquiv hF w hw n b).toAdd ∘ p := rfl

private theorem binaryAction_coordinateBlock_on
    (hF : Nat.card F = 4) (w : Fˣ) (hw : w ≠ 1) (S : Finset (Fin n))
    (T : StandardSU F n ≃* SUid (unitaryInvolution F 2 1) n)
    (U : StandardSU F S.card ≃* SUid (unitaryInvolution F 2 1) S.card)
    (g : StandardSU F S.card) (p : BinaryLabel n) :
    restrictBinary (supportPlacement S) (canonicalWeilBinaryAction hF w hw T
      (coordinateBlockCore S T U g) p) =
        canonicalWeilBinaryAction hF w hw U g (restrictBinary (supportPlacement S) p) := by
  apply (binaryFieldLabelEquiv hF w hw S.card).injective
  apply Multiplicative.toAdd.injective
  rw [binaryFieldLabelEquiv_restrict,canonicalWeilBinaryAction_field_apply,
    canonicalWeilBinaryAction_field_apply,coordinateBlockCore_matrix,binaryFieldLabelEquiv_restrict]
  funext i
  exact extendSupportMatrix_mulVec_on S _ _ i

private theorem binaryAction_coordinateBlock_off
    (hF : Nat.card F = 4) (w : Fˣ) (hw : w ≠ 1) (S : Finset (Fin n))
    (T : StandardSU F n ≃* SUid (unitaryInvolution F 2 1) n)
    (U : StandardSU F S.card ≃* SUid (unitaryInvolution F 2 1) S.card)
    (g : StandardSU F S.card) (p : BinaryLabel n) (i : Fin n) (hi : i ∉ S) :
    maskOfBinary (canonicalWeilBinaryAction hF w hw T (coordinateBlockCore S T U g) p) i =
      maskOfBinary p i := by
  let q := canonicalWeilBinaryAction hF w hw T (coordinateBlockCore S T U g) p
  have h := canonicalWeilBinaryAction_field_apply hF w hw T (coordinateBlockCore S T U g) p
  have he := congrFun h i
  rw [coordinateBlockCore_matrix,extendSupportMatrix_mulVec_off S _ _ i hi] at he
  change binaryFieldValue (w:F) (q.1.bits i) (q.2.bits i) =
    binaryFieldValue (w:F) (p.1.bits i) (p.2.bits i) at he
  have hp : (q.1.bits i,q.2.bits i) = (p.1.bits i,p.2.bits i) :=
    binaryFieldValue_injective (w:F) w.ne_zero (fun h => hw (Units.ext h)) he
  exact congrArg (fun b : Bit × Bit => if b.1 = 0 then if b.2 = 0 then (0 : Fin 4) else 3
    else if b.2 = 0 then 1 else 2) hp

/-- The literal lift of an individual natural block operator retains
its action under the original physical wire placement. -/
theorem placed_individual_coordinate_action
    (hF : Nat.card F = 4) (w : Fˣ) (hw : w ≠ 1) (S : Finset (Fin n))
    (T : StandardSU F n ≃* SUid (unitaryInvolution F 2 1) n)
    (U : StandardSU F S.card ≃* SUid (unitaryInvolution F 2 1) S.card)
    (g : StandardSU F S.card) (A : AmbientGroup S.card)
    (hA : A⁻¹.val = A.val.conjTranspose)
    (hv : RealizesAction (standardSystem S.card) A (canonicalWeilBinaryAction hF w hw U g)) :
    RealizesAction (standardSystem n) (placementUnitHom (supportPlacement S) A)
      (canonicalWeilBinaryAction hF w hw T (coordinateBlockCore S T U g)) := by
  let p := supportPlacement S
  let W := placementUnitHom p A
  let α := canonicalWeilBinaryAction hF w hw T (coordinateBlockCore S T U g)
  let β := canonicalWeilBinaryAction hF w hw U g
  have hW : W⁻¹.val = W.val.conjTranspose := by
    rw [← map_inv,placementUnitHom_val,hA,placementUnitHom_val,place_conjTranspose]
  apply (realizesAction_iff (standardSystem n) _ _).mpr
  intro b
  let b' := restrictBinary p b
  have hOn : restrictLabel p (maskOfBinary (α b)) = maskOfBinary (β b') :=
    congrArg maskOfBinary (binaryAction_coordinateBlock_on hF w hw S T U g b)
  have hOff : offPauli p (maskOfBinary (α b)) = offPauli p (maskOfBinary b) := by
    ext y x
    apply Finset.prod_congr rfl
    intro i _
    have hi : i.val ∉ S := fun hi => i.property ((Set.ext_iff.mp (supportPlacement_range S) i.val).mpr hi)
    rw [binaryAction_coordinateBlock_off hF w hw S T U g b i.val hi]
  have hLocal := (realizesAction_iff (standardSystem S.card) _ _).mp hv b'
  rw [MulAut.conj_apply,labelProjective_eq_maskPauli,labelProjective_eq_maskPauli,
    ← map_mul,← map_inv,← map_mul] at hLocal
  obtain ⟨c,hc⟩ := (project_eq_iff _ _).mp hLocal
  have hMatrix : conjugate A.val (pauli (maskOfBinary b')) =
      (c : ℂ) • pauli (maskOfBinary (β b')) := by
    have h := congrArg Units.val hc
    change (A * pauliUnit (maskOfBinary b') * A⁻¹).val =
      (scalarHom c * pauliUnit (maskOfBinary (β b'))).val at h
    simp only [Units.val_mul,scalarHom_val,hA,smul_mul_assoc,Matrix.one_mul] at h
    change A.val * pauli (maskOfBinary b') * A.val.conjTranspose =
      (c : ℂ) • pauli (maskOfBinary (β b')) at h
    exact h
  rw [MulAut.conj_apply,labelProjective_eq_maskPauli,labelProjective_eq_maskPauli,
    ← map_mul,← map_inv,← map_mul]
  apply (project_eq_iff _ _).mpr
  refine ⟨c,Units.ext ?_⟩
  change W.val * pauli (maskOfBinary b) * W⁻¹.val =
    (scalarHom c * pauliUnit (maskOfBinary (α b))).val
  rw [hW,placementUnitHom_val,Units.val_mul,scalarHom_val,smul_mul_assoc,Matrix.one_mul]
  change conjugate (place p A.val) (pauli (maskOfBinary b)) = (c : ℂ) • pauli (maskOfBinary (α b))
  rw [place_conjugate_pauli,pauli_placement_blocks p (maskOfBinary (α b)),hOn,hOff]
  change TensorMonomialReflection.reindex (placementBitsEquiv p) (placementBitsEquiv p)
      (blockMatrix (conjugate A.val (pauli (maskOfBinary b'))) (offPauli p (maskOfBinary b))) = _
  rw [hMatrix]
  ext y x
  simp only [TensorMonomialReflection.reindex,blockMatrix,Matrix.smul_apply,smul_eq_mul]
  ring

private theorem placed_coordinate_action
    (hF : Nat.card F = 4) (w : Fˣ) (hw : w ≠ 1) (S : Finset (Fin n))
    (T : StandardSU F n ≃* SUid (unitaryInvolution F 2 1) n)
    (U : StandardSU F S.card ≃* SUid (unitaryInvolution F 2 1) S.card)
    (v : StandardSU F S.card →* AmbientGroup S.card) (hV : FiniteMomentCommutant.IsUnitary v)
    (hv : ∀ g, RealizesAction (standardSystem S.card) (v g) (canonicalWeilBinaryAction hF w hw U g))
    (g : StandardSU F S.card) :
    RealizesAction (standardSystem n) (placementUnitHom (supportPlacement S) (v g))
      (canonicalWeilBinaryAction hF w hw T (coordinateBlockCore S T U g)) := by
  apply placed_individual_coordinate_action hF w hw S T U g (v g) _ (hv g)
  have h := FiniteMomentCommutant.matrixValue_inv_eq_conjTranspose v hV g
  change (v g⁻¹).val = (v g).val.conjTranspose at h
  rwa [map_inv] at h

/-- The canonical embedded ordinary block lift has the same projective
image as the actual placed local Weil operator, for every block element. -/
theorem canonical_coordinateBlock_projective_eq_placement
    (hF : Nat.card F = 4) (w : Fˣ) (hw : w ≠ 1) (S : Finset (Fin n))
    (T : StandardSU F n ≃* SUid (unitaryInvolution F 2 1) n)
    (U : StandardSU F S.card ≃* SUid (unitaryInvolution F 2 1) S.card)
    (ρ : StandardSU F n →* AmbientGroup n)
    (hρ : ∀ g, RealizesAction (standardSystem n) (ρ g) (canonicalWeilBinaryAction hF w hw T g))
    (hρQ : ∀ g, Commute (project (ρ g)) (project (collectiveUnit canonicalCubicUnary n canonicalCubicUnary_unitary)))
    (v : StandardSU F S.card →* AmbientGroup S.card) (hV : FiniteMomentCommutant.IsUnitary v)
    (hv : ∀ g, RealizesAction (standardSystem S.card) (v g) (canonicalWeilBinaryAction hF w hw U g))
    (hvQ : ∀ g, Commute (project (v g))
      (project (collectiveUnit canonicalCubicUnary S.card canonicalCubicUnary_unitary)))
    (g : StandardSU F S.card) :
    project (placementUnitHom (supportPlacement S) (v g)) = project (ρ (coordinateBlockCore S T U g)) := by
  let D := canonicalCubicUnary
  let hD := canonicalCubicUnary_unitary
  let Q := collectiveUnit D n hD
  have hTrace := collectiveMatrix_trace_ne_zero D S.card canonicalCubicUnary_trace
  have hComm := commute_of_projective_commute (v g) (collectiveUnit D S.card hD) (hvQ g) hTrace
  have hPlace : Commute (placementUnitHom (supportPlacement S) (v g)) Q := by
    apply Units.ext
    change place (supportPlacement S) (v g).val * tensorPower D n =
      tensorPower D n * place (supportPlacement S) (v g).val
    have hm : Commute (tensorPower D S.card) (v g).val := congrArg Units.val hComm.symm.eq
    exact (tensorPower_commute_place (supportPlacement S) D hm).symm.eq
  apply commuting_lift_unique (standardSystem n) _ _ Q _ _
    (placed_coordinate_action hF w hw S T U v hV hv g) (hρ _) (canonicalCubicBinaryAction_realized hF w hw)
    (hPlace.map project) (hρQ _) ?_
  intro b hb
  let e := binaryFieldLabelEquiv hF w hw n
  have he := congrArg e hb
  change e (e.symm (linearLabelAction (scalarLinearAction w) (e b))) = e b at he
  rw [e.apply_symm_apply] at he
  apply e.injective
  rw [map_one]
  exact scalarLabel_fixedFree w hw (e b) he

end
end AdditiveDichotomyRebuild.NativeCyclicChargeNormalizer
