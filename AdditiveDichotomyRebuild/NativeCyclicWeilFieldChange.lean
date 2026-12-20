import AdditiveDichotomyRebuild.NativeCyclicWeilActualWidthTwists
import AdditiveDichotomyRebuild.NativeCyclicWeilChargeCRT

/-! The field involution has a literal physical intertwiner. It
inverts the collective cubic and thus preserves its identity charge. -/
namespace AdditiveDichotomyRebuild.NativeCyclicChargeNormalizer

open GateSemantics ProjectiveTower Matrix Representation
open NativeCanonicalPauliFrame NativeCanonicalWeilCenter NativeCanonicalWeilTypes
open NativeCanonicalWeilOrbits NativeCanonicalWeilTrace NativeCanonicalWeilCentralizer
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective NativePauliNormalizerTrace
open CFSG.ClassicalGroups.UnitaryFlag CFSG.LieType.Universal.Unitary CFSG.LieType.BorelTits
open scoped Matrix MatrixGroups

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {F : Type} [Field F] [Finite F] [CharP F 2] {n : ℕ}

private def glFourField (n : ℕ) : MulAut (GL (Fin n) F) :=
  Units.mapEquiv (RingEquiv.mapMatrix (m := Fin n) (unitaryInvolution F 2 1)).toMulEquiv

private theorem coordinateField_mem_SUid (M : SUid (unitaryInvolution F 2 1) n) :
    glFourField n M.val ∈ SUid (unitaryInvolution F 2 1) n := by
  let σ := unitaryInvolution F 2 1
  apply mem_SUid.mpr
  obtain ⟨hdet,hU⟩ := mem_SUid.mp M.property
  change (M.val.val.map σ).det = 1 ∧ conjTr σ (M.val.val.map σ) * (M.val.val.map σ) = 1
  refine ⟨?_,?_⟩
  · calc
      (M.val.val.map σ).det = σ M.val.val.det := (σ.map_det M.val.val).symm
      _ = 1 := by rw [hdet,map_one]
  · have hconj : conjTr σ (M.val.val.map σ) = (conjTr σ M.val.val).map σ := by
      ext i j
      rfl
    rw [hconj,← Matrix.map_mul,hU,Matrix.map_one σ (map_zero σ) (map_one σ)]

def coordinateFieldAutomorphism (hF : Nat.card F = 4) :
    MulAut (SUid (unitaryInvolution F 2 1) n) where
  toFun M := ⟨glFourField n M.val,coordinateField_mem_SUid M⟩
  invFun M := ⟨glFourField n M.val,coordinateField_mem_SUid M⟩
  left_inv M := by
    apply Subtype.ext
    apply Units.ext
    ext i j
    exact unitaryInvolution_involutive (by simpa using hF) (M.val.val i j)
  right_inv M := by
    apply Subtype.ext
    apply Units.ext
    ext i j
    exact unitaryInvolution_involutive (by simpa using hF) (M.val.val i j)
  map_mul' M N := Subtype.ext (map_mul (glFourField n) M.val N.val)

private theorem fourField_bar_eq (hF : Nat.card F = 4) (x : F) :
    (fourField hF).bar x = unitaryInvolution F 2 1 x := by
  rw [(fourField hF).bar_apply,unitaryInvolution_apply,pow_one]

private theorem field_inverts_scalar_label (hF : Nat.card F = 4)
    (w : Fˣ) (hw : w ≠ 1) (p : BinaryLabel n) :
    binaryLabelFieldInvolution hF w hw n (canonicalCubicBinaryAction hF w hw n p) =
      (canonicalCubicBinaryAction hF w hw n)⁻¹ (binaryLabelFieldInvolution hF w hw n p) := by
  let e := binaryFieldLabelEquiv hF w hw n
  let D := canonicalCubicBinaryAction hF w hw n
  let B := binaryLabelFieldInvolution hF w hw n
  have hD (q : BinaryLabel n) (i : Fin n) : (e (D q)).toAdd i = (w : F) * (e q).toAdd i := by
    change (e (e.symm (linearLabelAction (scalarLinearAction w) (e q)))).toAdd i = _
    rw [e.apply_symm_apply,linearLabelAction_toAdd]
    rfl
  have hW : w^3 = 1 := by
    have h : Nat.card Fˣ = 3 := by rw [Nat.card_units,hF]
    rw [← h,pow_card_eq_one']
  have hnorm : (w : F) * (fourField hF).bar (w : F) = 1 := by
    rw [(fourField hF).bar_apply,← pow_succ']
    exact congrArg Units.val hW
  change B (D p) = D⁻¹ (B p)
  apply D.injective
  rw [MulAut.apply_inv_self]
  apply e.injective
  apply Multiplicative.toAdd.injective
  funext i
  rw [hD]
  change (w : F) * (e (B (D p))).toAdd i = (e (B p)).toAdd i
  rw [binaryLabelFieldInvolution_coordinate,binaryLabelFieldInvolution_coordinate,
    hD,map_mul,← mul_assoc,hnorm,one_mul]

private theorem field_intertwines_canonical_labels (hF : Nat.card F = 4)
    (w : Fˣ) (hw : w ≠ 1) (T : StandardSU F n ≃* SUid (unitaryInvolution F 2 1) n)
    (g : StandardSU F n) (p : BinaryLabel n) :
    let B := binaryLabelFieldInvolution hF w hw n
    let α := canonicalWeilBinaryAction hF w hw T
    let β := T.trans ((coordinateFieldAutomorphism hF).trans T.symm)
    B (α g p) = α (β g) (B p) := by
  intro B α β
  let e := binaryFieldLabelEquiv hF w hw n
  apply e.injective
  apply Multiplicative.toAdd.injective
  funext i
  have hMat (h : StandardSU F n) (r : BinaryLabel n) :=
    congrFun (canonicalWeilBinaryAction_field_apply hF w hw T h r) i
  change (e (binaryLabelFieldInvolution hF w hw n (α g p))).toAdd i = (e (α (β g) (B p))).toAdd i
  rw [binaryLabelFieldInvolution_coordinate,hMat,hMat]
  have hβ : T (β g) = coordinateFieldAutomorphism hF (T g) := T.apply_symm_apply _
  rw [hβ,fourField_bar_eq hF]
  refine (RingHom.map_mulVec (unitaryInvolution F 2 1).toRingHom
    (T g).val.val (e p).toAdd i).trans ?_
  have hVec : ((unitaryInvolution F 2 1).toRingHom : F → F) ∘ (e p).toAdd = (e (B p)).toAdd := by
    funext j
    exact (fourField_bar_eq hF _).symm.trans (binaryLabelFieldInvolution_coordinate hF w hw p j).symm
  rw [hVec]
  rfl

private theorem fourField_corrected_inverts_cubic (hF : Nat.card F = 4)
    (w : Fˣ) (hw : w ≠ 1) :
    ∃ W : AmbientGroup n, RealizesAction (standardSystem n) W (binaryLabelFieldInvolution hF w hw n) ∧
      conjugationHom W (collectiveUnit canonicalCubicUnary n canonicalCubicUnary_unitary) =
        (collectiveUnit canonicalCubicUnary n canonicalCubicUnary_unitary)⁻¹ := by
  let s := standardSystem n
  let τ := canonicalCubicBinaryAction hF w hw n
  let B := binaryLabelFieldInvolution hF w hw n
  let Q := collectiveUnit canonicalCubicUnary n canonicalCubicUnary_unitary
  have hQ := canonicalCubicBinaryAction_realized (n := n) hF w hw
  obtain ⟨U,_,hU⟩ := exists_clifford_realizes_pairing_automorphism B
    (binaryLabelFieldInvolution_preserves_pairing hF w hw)
  have hFree (x : BinaryLabel n) (hx : τ⁻¹ x = x) : x = 1 := by
    have hx' : τ x = x := (congrArg τ hx.symm).trans (τ.apply_symm_apply x)
    let e := binaryFieldLabelEquiv hF w hw n
    apply e.injective
    rw [map_one]
    apply scalarLabel_fixedFree w hw
    exact (e.apply_symm_apply _).symm.trans (congrArg e hx')
  obtain ⟨q,hAct,hInt⟩ := exists_intertwining_correction s (Unitary.toUnits U) Q Q⁻¹ B τ τ⁻¹
    hU hQ (realizes_inv s hQ) (field_inverts_scalar_label hF w hw) hFree
  let W := s.representative q * Unitary.toUnits U
  refine ⟨W,hAct,?_⟩
  have hProject : project (W*Q*W⁻¹) = project Q⁻¹ := by
    have hInt' : project W * project Q = project Q⁻¹ * project W := hInt
    calc
      project (W*Q*W⁻¹) = (project W * project Q) * (project W)⁻¹ := by
        simp only [map_mul,map_inv]
      _ = (project Q⁻¹ * project W) * (project W)⁻¹ := by rw [hInt']
      _ = project Q⁻¹ := by group
  obtain ⟨c,hc⟩ := (project_eq_iff _ _).mp hProject
  have hTrace : (W*Q*W⁻¹ : AmbientGroup n).val.trace = Q.val.trace := by
    rw [Units.val_mul,Units.val_mul,Matrix.trace_mul_comm,← mul_assoc,← Units.val_mul,
      inv_mul_cancel,Units.val_one,Matrix.one_mul]
  have hQtr : Q.val.trace = (-1 : ℂ)^n := by
    change (tensorPower canonicalCubicUnary n).trace = _
    rw [FiniteCharacterAsymptotics.trace_tensorPower,canonicalCubicUnary_trace]
  have hQitr : (Q⁻¹ : AmbientGroup n).val.trace = Q.val.trace := by
    change (tensorPower canonicalCubicUnary n).conjTranspose.trace = _
    rw [Matrix.trace_conjTranspose]
    change (starRingEnd ℂ) Q.val.trace = Q.val.trace
    rw [hQtr]
    simp
  rw [hc,Units.val_mul,scalarHom_val,smul_mul_assoc,Matrix.one_mul,Matrix.trace_smul,smul_eq_mul,
    hQitr] at hTrace
  have hc₁ : (c : ℂ) = 1 := by
    have hnz : Q.val.trace ≠ 0 := by rw [hQtr]; exact pow_ne_zero _ (by norm_num)
    apply mul_right_cancel₀ hnz
    simpa only [one_mul] using hTrace
  change W*Q*W⁻¹ = Q⁻¹
  have hcUnit : c = 1 := Units.ext hc₁
  rw [hc,hcUnit,map_one,one_mul]

/-- Field conjugation of the four-field natural module is realized by
one physical unitary matrix inverting the collective cubic. -/
theorem exists_cubic_field_intertwiner (hF : Nat.card F = 4) (hn : 4 ≤ n)
    (w : Fˣ) (hw : w ≠ 1) (T : StandardSU F n ≃* SUid (unitaryInvolution F 2 1) n)
    (ρ : StandardSU F n →* AmbientGroup n)
    (hAct : ∀ g, RealizesAction (standardSystem n) (ρ g) (canonicalWeilBinaryAction hF w hw T g))
    (hQ : ∀ g, Commute (collectiveUnit canonicalCubicUnary n canonicalCubicUnary_unitary) (ρ g)) :
    let β := T.trans ((coordinateFieldAutomorphism hF).trans T.symm)
    ∃ W : AmbientGroup n,
      conjugationHom W (collectiveUnit canonicalCubicUnary n canonicalCubicUnary_unitary) =
        (collectiveUnit canonicalCubicUnary n canonicalCubicUnary_unitary)⁻¹ ∧
      ∀ g, conjugationHom W (ρ g) = ρ (β g) := by
  intro β
  let s := standardSystem n
  let α := canonicalWeilBinaryAction hF w hw T
  let B := binaryLabelFieldInvolution hF w hw n
  let Q := collectiveUnit canonicalCubicUnary n canonicalCubicUnary_unitary
  obtain ⟨W,hW,hWQ⟩ := fourField_corrected_inverts_cubic (n := n) hF w hw
  refine ⟨W,hWQ,fun g => ?_⟩
  have hconjComm (y : StandardSU F n) : Commute (conjugationHom W (ρ y)) Q := by
    have h := ((hQ y).map (conjugationHom W)).symm
    change Commute (conjugationHom W (ρ y)) (conjugationHom W Q) at h
    rw [hWQ] at h
    simpa only [inv_inv] using h.inv_right
  have hLabels (y : StandardSU F n) : B * α y * B⁻¹ = α (β y) := by
    apply MulEquiv.ext
    intro p
    change B (α y (B⁻¹ p)) = α (β y) p
    rw [field_intertwines_canonical_labels hF w hw T y (B⁻¹ p),MulAut.apply_inv_self]
  have hProject (y : StandardSU F n) : project (conjugationHom W (ρ y)) = project (ρ (β y)) := by
    apply commuting_lift_unique s _ _ Q (α (β y)) (canonicalCubicBinaryAction hF w hw n)
    · rw [← hLabels y]
      exact realizes_mul s (realizes_mul s hW (hAct y)) (realizes_inv s hW)
    · exact hAct (β y)
    · exact canonicalCubicBinaryAction_realized hF w hw
    · exact (hconjComm y).map project
    · exact (hQ (β y)).symm.map project
    · intro p hp
      let e := binaryFieldLabelEquiv hF w hw n
      apply e.injective
      rw [map_one]
      apply scalarLabel_fixedFree w hw
      exact (e.apply_symm_apply _).symm.trans (congrArg e hp)
  exact DFunLike.congr_fun (lift_eq_of_projective_eq hF hn ((conjugationHom W).comp ρ)
    (ρ.comp β.toMonoidHom) hProject) g

/-- On the actual scalar center the orthonormal field involution sends
the selected generator to its inverse. -/
theorem coordinate_field_inverts_cubic_scalar (hF : Nat.card F = 4)
    (h₃ : 3 ∣ n) (w : Fˣ) (R : GL (Fin n) F)
    (hR : conjTr (unitaryInvolution F 2 1) R.val * R.val = antidiag n) :
    let T := conjEquiv R hR
    let β := T.trans ((coordinateFieldAutomorphism hF).trans T.symm)
    β (cubicScalarSU hF h₃ w) = (cubicScalarSU hF h₃ w)⁻¹ := by
  intro T β
  let z := cubicScalarSU hF h₃ w
  have hz : (T z).val = GeneralLinearGroup.scalar (Fin n) w := by
    change R * GeneralLinearGroup.scalar (Fin n) w * R⁻¹ = _
    rw [(commute_scalar w R).eq,mul_assoc,mul_inv_cancel,mul_one]
  have hW : w^3 = 1 := by
    have h : Nat.card Fˣ = 3 := by rw [Nat.card_units,hF]
    rw [← h,pow_card_eq_one']
  have hInv : (w : F)^2 = ((w⁻¹ : Fˣ) : F) := by
    apply w.eq_inv_of_mul_eq_one_right
    rw [← pow_succ]
    exact congrArg Units.val hW
  apply T.injective
  change T (T.symm (coordinateFieldAutomorphism hF (T z))) = T z⁻¹
  rw [T.apply_symm_apply,map_inv]
  apply Subtype.ext
  change glFourField n (T z).val = (T z).val⁻¹
  rw [hz,← map_inv]
  apply Units.ext
  ext i j
  change unitaryInvolution F 2 1 ((GeneralLinearGroup.scalar (Fin n) w).val i j) =
    (GeneralLinearGroup.scalar (Fin n) w⁻¹).val i j
  rw [GeneralLinearGroup.coe_scalar,GeneralLinearGroup.coe_scalar]
  by_cases e : i=j
  · subst j
    simpa [Matrix.scalar,Matrix.diagonal,unitaryInvolution_apply,frobenius_def] using hInv
  · simp [Matrix.scalar,Matrix.diagonal,e]

private theorem standard_coordinate_field_involutive (hF : Nat.card F = 4)
    (T : StandardSU F n ≃* SUid (unitaryInvolution F 2 1) n) :
    Function.Involutive (T.trans ((coordinateFieldAutomorphism hF).trans T.symm)) := by
  intro g
  apply T.injective
  simp only [MulEquiv.trans_apply,MulEquiv.apply_symm_apply]
  exact (coordinateFieldAutomorphism hF).left_inv (T g)

/-- Every relabeling of the actual special-unitary core is implemented
by one matrix normalizing the collective cubic up to inversion. -/
theorem exists_cubic_normalizing_intertwiner_of_automorphism
    (hF : Nat.card F = 4) (hn : 4 ≤ n) (h₃ : 3 ∣ n) (w : Fˣ) (hw : w ≠ 1)
    (R : GL (Fin n) F) (hR : conjTr (unitaryInvolution F 2 1) R.val * R.val = antidiag n)
    (ρ : StandardSU F n →* AmbientGroup n)
    (hAct : ∀ g, RealizesAction (standardSystem n) (ρ g)
      (canonicalWeilBinaryAction hF w hw (conjEquiv R hR) g))
    (hQ : ∀ g, Commute (collectiveUnit canonicalCubicUnary n canonicalCubicUnary_unitary) (ρ g))
    (α : MulAut (StandardSU F n)) :
    let Q := collectiveUnit canonicalCubicUnary n canonicalCubicUnary_unitary
    ∃ W : AmbientGroup n, (conjugationHom W Q = Q ∨ conjugationHom W Q = Q⁻¹) ∧
      ∀ g, conjugationHom W (ρ g) = ρ (α g) := by
  classical
  intro Q
  letI : Fintype F := Fintype.ofFinite F
  let z := cubicScalarSU hF h₃ w
  let T := conjEquiv R hR
  have hQp g := ((hQ g).map project).symm
  have hFixed (δ : MulAut (StandardSU F n)) (hδ : δ z = z) :
      ∃ A : AmbientGroup n, conjugationHom A Q = Q ∧
        ∀ g, conjugationHom A (ρ g) = ρ (δ g) := by
    obtain ⟨U,hU,hUδ⟩ := standardSU_centerFixed_automorphism_is_unitary hF hn h₃ w hw δ hδ
    let V := R*U*R⁻¹
    have hVU := coordinate_unitary_of_antidiag R U hR hU
    have hVδ (g : StandardSU F n) : (T (δ g)).val = V * (T g).val * V⁻¹ := by
      change R * (δ g).val * R⁻¹ = (R*U*R⁻¹)*(R*g.val*R⁻¹)*(R*U*R⁻¹)⁻¹
      rw [hUδ]
      group
    obtain ⟨W,_,hW,hWδ⟩ := exists_cubic_clifford_of_coordinate_automorphism
      hF hn w hw T ρ hAct hQp δ V hVU hVδ
    refine ⟨Unitary.toUnits W,?_,hWδ⟩
    have hc : Commute (Unitary.toUnits W) Q := by
      apply Units.ext
      exact hW.eq
    change Unitary.toUnits W * Q * (Unitary.toUnits W)⁻¹ = Q
    rw [hc.eq,mul_assoc,mul_inv_cancel,mul_one]
  rcases standardSU_cubicScalar_automorphism_cases hF hn h₃ w hw α with h | h
  · obtain ⟨W,hW,hA⟩ := hFixed α h
    exact ⟨W,Or.inl hW,hA⟩
  · let β := T.trans ((coordinateFieldAutomorphism hF).trans T.symm)
    have hβ : β z = z⁻¹ := coordinate_field_inverts_cubic_scalar hF h₃ w R hR
    let δ := α.trans β
    have hδ : δ z = z := by
      change β (α z) = z
      rw [h,map_inv,hβ,inv_inv]
    obtain ⟨U,hUQ,hU⟩ := hFixed δ hδ
    obtain ⟨V,hVQ,hV⟩ := exists_cubic_field_intertwiner hF hn w hw T ρ hAct hQ
    have hComp (x : AmbientGroup n) :
        conjugationHom (V*U) x = conjugationHom V (conjugationHom U x) := by
      change V*U*x*(V*U)⁻¹ = V*(U*x*U⁻¹)*V⁻¹
      group
    refine ⟨V*U,Or.inr (by rw [hComp,hUQ,hVQ]),fun g => ?_⟩
    rw [hComp,hU,hV]
    exact congrArg ρ (standard_coordinate_field_involutive hF T (α g))

/-- The identity charge is fixed up to an exact linear comparison
under every reparameterization of the canonical natural group. -/
theorem canonical_identity_charge_equiv_of_automorphism
    (hF : Nat.card F = 4) (hn : 4 ≤ n) (h₃ : 3 ∣ n) (w : Fˣ) (hw : w ≠ 1)
    (R : GL (Fin n) F) (hR : conjTr (unitaryInvolution F 2 1) R.val * R.val = antidiag n)
    (ρ : StandardSU F n →* AmbientGroup n)
    (hAct : ∀ g, RealizesAction (standardSystem n) (ρ g)
      (canonicalWeilBinaryAction hF w hw (conjEquiv R hR) g))
    (hQ : ∀ g, Commute (collectiveUnit canonicalCubicUnary n canonicalCubicUnary_unitary) (ρ g))
    (α : MulAut (StandardSU F n)) :
    Nonempty (Representation.Equiv (actualCubicChargeAction ρ hQ 1)
      (actualCubicChargeAction (ρ.comp α.toMonoidHom) (fun g => hQ (α g)) 1)) := by
  obtain ⟨W,hW,hρ⟩ := exists_cubic_normalizing_intertwiner_of_automorphism
    hF hn h₃ w hw R hR ρ hAct hQ α
  let Q := collectiveUnit canonicalCubicUnary n canonicalCubicUnary_unitary
  let D := collectiveOperator canonicalCubicUnary n
  let E := D.eigenspace 1
  let L := Matrix.toLinAlgEquiv' (R := ℂ) (n := Bits n)
  have hw (x : E) : L W.val x.val ∈ E := by
    have hDx : D x.val = x.val := by
      simpa only [one_smul] using Module.End.mem_eigenspace_iff.mp x.property
    have aux (A : AmbientGroup n) (hA : conjugationHom W Q = A) :
        L A.val (L W.val x.val) = L W.val x.val := by
      have he : A * W = W * Q := by
        change W*Q*W⁻¹ = A at hA
        rw [← hA,mul_assoc,inv_mul_cancel,mul_one]
      have he' := congrArg (fun u : AmbientGroup n => L u.val x.val) he
      rw [Units.val_mul,Units.val_mul,map_mul,map_mul] at he'
      change L A.val (L W.val x.val) = L W.val (D x.val) at he'
      rw [hDx] at he'
      exact he'
    apply Module.End.mem_eigenspace_iff.mpr
    rw [one_smul]
    rcases hW with h | h
    · exact aux Q h
    · have hA := congrArg (L Q.val) (aux Q⁻¹ h)
      have hOne : L Q.val * L (Q⁻¹ : AmbientGroup n).val = 1 := by
        rw [← map_mul,← Units.val_mul,mul_inv_cancel,Units.val_one,map_one]
      change (L Q.val * L (Q⁻¹ : AmbientGroup n).val) (L W.val x.val) =
        D (L W.val x.val) at hA
      rw [hOne,Module.End.one_apply] at hA
      exact hA.symm
  let W₀ : E →ₗ[ℂ] E := ((L W.val).comp E.subtype).codRestrict E hw
  have hInj : Function.Injective W₀ := by
    intro x y h
    apply Subtype.ext
    exact (Matrix.GeneralLinearGroup.toLin W).toLinearEquiv.injective
      (congrArg Subtype.val h)
  have hSurj : Function.Surjective W₀ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hInj
  refine ⟨Representation.Equiv.mk (LinearEquiv.ofBijective W₀ ⟨hInj,hSurj⟩) (fun g => ?_)⟩
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change L W.val (L (ρ g).val x.val) = L (ρ (α g)).val (L W.val x.val)
  have he : W * ρ g = ρ (α g) * W := by
    have h : W * ρ g * W⁻¹ = ρ (α g) := hρ g
    rw [← h,mul_assoc,inv_mul_cancel,mul_one]
  have he' := congrArg (fun u : AmbientGroup n => L u.val x.val) he
  simpa only [Units.val_mul,map_mul,Module.End.mul_apply] using he'

end
end AdditiveDichotomyRebuild.NativeCyclicChargeNormalizer
