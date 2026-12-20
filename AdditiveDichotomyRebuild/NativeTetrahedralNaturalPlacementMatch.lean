import AdditiveDichotomyRebuild.NativeTetrahedralNaturalRestriction
import AdditiveDichotomyRebuild.NativeCyclicWeilCanonicalPlacement
import AdditiveDichotomyRebuild.NativeCanonicalWeilProjectiveAction

/-! Equality of the literal natural block operator gives projective
equality of the two actual physical lifts, via the cubic centralizer. -/
namespace AdditiveDichotomyRebuild.NativeTetrahedral.BlockAlignment

open GateSemantics ProjectiveTower NativeFlowPlacementFamily
open NativeCyclicChargeNormalizer NativeCanonicalPauliFrame NativeCanonicalWeilTypes
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective NativePauliNormalizerTrace
open NativeCanonicalWeilOrbits NativeCanonicalWeilCentralizer
open NativeFiniteTowerCliffordAssemblyLocalAlgebras NativeLocalFrameDescent
open CFSG.ClassicalGroups.UnitaryFlag
open CFSG.LieType.Universal.Unitary CFSG.LieType.BorelTits
open scoped Matrix MatrixGroups

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {F : Type} [Field F] [Finite F] [CharP F 2]
variable {n : ℕ}

theorem extended_support_matrix_of_natural_rows (S : Finset (Fin n))
    (V : Matrix (Fin n) (Fin n) F) (L : Matrix (Fin S.card) (Fin S.card) F)
    (hOn : ∀ x i, (V *ᵥ x) (supportPlacement S i) =
      (L *ᵥ (x ∘ supportPlacement S)) i)
    (hOff : ∀ x i, i ∉ S → (V *ᵥ x) i = x i) :
    V = extendSupportMatrix S L := by
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro x
  funext i
  change (V *ᵥ x) i = (extendSupportMatrix S L *ᵥ x) i
  by_cases hi : i ∈ S
  · have hr : i ∈ Set.range (supportPlacement S) := by rw [supportPlacement_range]; exact hi
    obtain ⟨j,rfl⟩ := hr
    rw [hOn,extendSupportMatrix_mulVec_on]
  · rw [hOff _ _ hi,extendSupportMatrix_mulVec_off S _ _ _ hi]

/-- The actual full and local Clifford operators have identical
projective classes after placing the local action on the supported wires. -/
theorem projective_placement_match_from_natural_rows
    (hF : Nat.card F = 4) (w : Fˣ) (hw : w ≠ 1)
    (S : Finset (Fin n))
    (T : StandardSU F n ≃* SUid (unitaryInvolution F 2 1) n)
    (E : StandardSU F S.card ≃* SUid (unitaryInvolution F 2 1) S.card)
    (V : SUid (unitaryInvolution F 2 1) n)
    (L : SUid (unitaryInvolution F 2 1) S.card)
    (U : AmbientGroup n) (W : AmbientGroup S.card)
    (hOn : ∀ x i, (V.val.val *ᵥ x) (supportPlacement S i) =
      (L.val.val *ᵥ (x ∘ supportPlacement S)) i)
    (hOff : ∀ x i, i ∉ S → (V.val.val *ᵥ x) i = x i)
    (hU : RealizesAction (standardSystem n) U (generalLinearWeilBinaryAction hF w hw n V.val))
    (hW : RealizesAction (standardSystem S.card) W
      (generalLinearWeilBinaryAction hF w hw S.card L.val))
    (hUnit : W⁻¹.val = W.val.conjTranspose)
    (hUC : Commute U (collectiveUnit canonicalCubicUnary n canonicalCubicUnary_unitary))
    (hWC : Commute W (collectiveUnit canonicalCubicUnary S.card canonicalCubicUnary_unitary)) :
    project U = project (placementUnitHom (supportPlacement S) W) := by
  let g := E.symm L
  let u := coordinateBlockCore S T E g
  have hEq : T u = V := by
    apply Subtype.ext
    apply Units.ext
    rw [coordinateBlockCore_matrix,show E g = L from E.apply_symm_apply _]
    exact (extended_support_matrix_of_natural_rows S V.val.val L.val.val hOn hOff).symm
  have hW' : RealizesAction (standardSystem S.card) W
      (canonicalWeilBinaryAction hF w hw E g) := by
    rw [canonicalWeilBinaryAction_eq_generalLinear,show E g = L from E.apply_symm_apply _]
    exact hW
  have hPlace := placed_individual_coordinate_action hF w hw S T E g W hUnit hW'
  have hAct : RealizesAction (standardSystem n) (placementUnitHom (supportPlacement S) W)
      (generalLinearWeilBinaryAction hF w hw n V.val) := by
    rw [canonicalWeilBinaryAction_eq_generalLinear,show coordinateBlockCore S T E g = u from rfl,
      hEq] at hPlace
    exact hPlace
  let D := collectiveUnit canonicalCubicUnary n canonicalCubicUnary_unitary
  have hC : Commute (placementUnitHom (supportPlacement S) W) D := by
    apply Units.ext
    exact (NativeTetrahedral.tensorPower_commute_place (supportPlacement S) canonicalCubicUnary
      (congrArg Units.val hWC.symm.eq)).symm.eq
  apply commuting_lift_unique (standardSystem n) U (placementUnitHom (supportPlacement S) W) D
    (generalLinearWeilBinaryAction hF w hw n V.val) (canonicalCubicBinaryAction hF w hw n)
    hU hAct (canonicalCubicBinaryAction_realized hF w hw) (hUC.map project) (hC.map project)
  intro p hp
  let e := binaryFieldLabelEquiv hF w hw n
  apply e.injective
  rw [map_one]
  apply NativeCanonicalWeilTrace.scalarLabel_fixedFree w hw
  exact (e.apply_symm_apply _).symm.trans (congrArg e hp)

private theorem cast_suid_mulVec {a b : ℕ} (h : a = b)
    (L : SUid (unitaryInvolution F 2 1) a) (x : Fin b → F) (i : Fin b) :
    (((h ▸ L : SUid (unitaryInvolution F 2 1) b).val.val) *ᵥ x) i =
      (L.val.val *ᵥ (x ∘ finCongr h)) (finCongr h.symm i) := by
  cases h
  rfl

private theorem cast_cubic_lift {a b : ℕ} (h : a = b)
    (hF : Nat.card F = 4) (w : Fˣ) (hw : w ≠ 1)
    (L : SUid (unitaryInvolution F 2 1) a) (W : AmbientGroup a)
    (hAct : RealizesAction (standardSystem a) W (generalLinearWeilBinaryAction hF w hw a L.val))
    (hUnit : W⁻¹.val = W.val.conjTranspose)
    (hComm : Commute W (collectiveUnit canonicalCubicUnary a canonicalCubicUnary_unitary)) :
    let L' : SUid (unitaryInvolution F 2 1) b := h ▸ L
    let W' : AmbientGroup b := h ▸ W
    RealizesAction (standardSystem b) W' (generalLinearWeilBinaryAction hF w hw b L'.val) ∧
      W'⁻¹.val = W'.val.conjTranspose ∧
      Commute W' (collectiveUnit canonicalCubicUnary b canonicalCubicUnary_unitary) := by
  cases h
  exact ⟨hAct,hUnit,hComm⟩

theorem suid_natural_preserves_wire_hermitian {n : ℕ}
    (hF : Nat.card F = 4) (V : SUid (unitaryInvolution F 2 1) n)
    (x y : Fin n → F) :
    wireHermitian (unitaryInvolution F 2 1) (V.val.val *ᵥ x) (V.val.val *ᵥ y) =
      wireHermitian (unitaryInvolution F 2 1) x y := by
  have h := (mem_SUid.mp V.property).2
  have hbar : V.val.val.map (fourField hF).bar = V.val.val.map (unitaryInvolution F 2 1) := by
    ext i j
    simp [Matrix.map_apply,(fourField hF).bar_apply,unitaryInvolution_apply,frobenius_def]
  have hu := (gramForm_isometry_iff (fourField hF) (1 : Matrix (Fin n) (Fin n) F)
    V.val.val).mpr (by simpa only [hbar,Matrix.mul_one,conjTr] using h) x y
  simpa [wireHermitian,gramForm_apply,Matrix.one_mulVec,dotProduct,
    (fourField hF).bar_apply,unitaryInvolution_apply,frobenius_def] using hu

/-- The natural operator of an actual supported block lies in the
canonical placed subgroup, with equality of the physical projective classes. -/
theorem anchored_tetrahedral_block_matches_canonical {m : ℕ}
    (hF : Nat.card F = 4) (w : Fˣ) (hw : w ≠ 1)
    (S : Finset (Fin n)) (hS : S.card = m+1)
    (Q : (Fin (m+1) → F) ≃ₗ[F] (Fin (m+1) → F))
    (hQe : Q (Pi.single (Fin.last m) 1) = (fun _ => 1))
    (hQ : ∀ x y, hermitianDot (unitaryInvolution F 2 1) (Q x) (Q y) =
      hermitianDot (unitaryInvolution F 2 1) x y)
    (T : StandardSU F n ≃* SUid (unitaryInvolution F 2 1) n)
    (E : StandardSU F S.card ≃* SUid (unitaryInvolution F 2 1) S.card)
    (V : SUid (unitaryInvolution F 2 1) n) (U : AmbientGroup n)
    (hU : RealizesAction (standardSystem n) U (generalLinearWeilBinaryAction hF w hw n V.val))
    (hUC : Commute U (collectiveUnit canonicalCubicUnary n canonicalCubicUnary_unitary))
    (hOff : ∀ x i, i ∉ S → (V.val.val *ᵥ x) i = x i)
    (hFix : ∀ x : Fin n → F, (∀ i ∈ S, ∀ j ∈ S, x i = x j) → V.val.val *ᵥ x = x)
    (τ : SUid (unitaryInvolution F 2 1) m → AmbientGroup (m+1))
    (hAct : ∀ H (L : SUid (unitaryInvolution F 2 1) (m+1)),
      (Matrix.GeneralLinearGroup.toLin L.val).toLinearEquiv =
        oddNaturalAction Q (Matrix.GeneralLinearGroup.toLin H.val).toLinearEquiv →
      RealizesAction (standardSystem (m+1)) (τ H) (generalLinearWeilBinaryAction hF w hw (m+1) L.val))
    (hUnit : ∀ g, (τ g)⁻¹.val = (τ g).val.conjTranspose)
    (hComm : ∀ g, Commute (τ g) (collectiveUnit canonicalCubicUnary (m+1) canonicalCubicUnary_unitary)) :
    ∃ g, project U =
      project (placementUnitHom (supportPlacement S) (hS.symm ▸ τ g)) := by
  let e : S ≃ Fin (m+1) := S.equivFin.trans (finCongr hS)
  let A := (Matrix.GeneralLinearGroup.toLin V.val).toLinearEquiv
  have hA : ∀ x y, hermitianDot (unitaryInvolution F 2 1) (A x) (A y) =
      hermitianDot (unitaryInvolution F 2 1) x y :=
    fun x y => suid_natural_preserves_wire_hermitian hF V x y
  have hA_det : A.toLinearMap.det = 1 := by
    change (Matrix.toLin' V.val.val).det = 1
    rw [LinearMap.det_toLin']
    exact (mem_SUid.mp V.property).1
  obtain ⟨g,L,hL,hOn⟩ := exists_canonical_odd_block_operator hF S e A Q hQe hQ hA hOff hFix hA_det
  let B : SUid (unitaryInvolution F 2 1) S.card := hS.symm ▸ L
  let W : AmbientGroup S.card := hS.symm ▸ τ g
  obtain ⟨hW,hWU,hWC⟩ := cast_cubic_lift hS.symm hF w hw L (τ g) (hAct g L hL) (hUnit g) (hComm g)
  refine ⟨g,projective_placement_match_from_natural_rows hF w hw S T E V B U W ?_ hOff
    hU hW hWU hUC hWC⟩
  intro x i
  have he := congrArg (fun p : (S → F) × (OutsideWires S → F) => p.1 (S.equivFin.symm i)) (hOn x)
  rw [← hL] at he
  change (V.val.val *ᵥ x) (S.equivFin.symm i).val =
    (L.val.val *ᵥ (fun j => x (e.symm j).val)) (e (S.equivFin.symm i)) at he
  have hei : e (S.equivFin.symm i) = finCongr hS i := by
    change finCongr hS (S.equivFin (S.equivFin.symm i)) = finCongr hS i
    rw [S.equivFin.apply_symm_apply]
  rw [hei] at he
  change (V.val.val *ᵥ x) (supportPlacement S i) =
    (L.val.val *ᵥ ((x ∘ supportPlacement S) ∘ finCongr hS.symm)) (finCongr hS i) at he
  exact he.trans (cast_suid_mulVec hS.symm L (x ∘ supportPlacement S) i).symm

end
end AdditiveDichotomyRebuild.NativeTetrahedral.BlockAlignment
