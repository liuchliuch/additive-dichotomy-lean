import AdditiveDichotomyRebuild.NativeCyclicWeilCanonicalCubic

/-! A Hermitian change of coordinates of the standard unitary core has
an actual charge-preserving Clifford representative. -/
namespace AdditiveDichotomyRebuild.NativeCyclicChargeNormalizer

open GateSemantics Matrix ProjectiveTower NativeCanonicalPauliFrame
open NativeCanonicalWeilOrbits NativeCanonicalWeilTypes NativeCanonicalWeilTrace NativeCanonicalWeilCenter
open NativePauliNormalizerTrace NativeCanonicalWeilCentralizer
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective
open CFSG.ClassicalGroups.UnitaryFlag CFSG.LieType.Universal.Unitary CFSG.LieType.BorelTits
open scoped Matrix

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

variable {F : Type} [Field F] [Finite F] [CharP F 2] {n : ℕ}

private theorem linearAction_of_unitary_preserves_stdHermitian (hF : Nat.card F = 4)
    (A : GL (Fin n) F)
    (hA : conjTr (unitaryInvolution F 2 1) A.val * A.val = 1)
    (x y : Fin n → F) :
    let a := (Matrix.GeneralLinearGroup.toLin A).toLinearEquiv
    gramForm (fourField hF) (1 : Matrix (Fin n) (Fin n) F) (a x) (a y) =
      gramForm (fourField hF) (1 : Matrix (Fin n) (Fin n) F) x y := by
  change gramForm (fourField hF) (1 : Matrix (Fin n) (Fin n) F)
    (A.val *ᵥ x) (A.val *ᵥ y) = _
  apply (gramForm_isometry_iff (fourField hF) (1 : Matrix (Fin n) (Fin n) F) A.val).mpr ?_ x y
  have hbar : A.val.map (fourField hF).bar = A.val.map (unitaryInvolution F 2 1) := by
    ext i j
    exact ((fourField hF).bar_apply (A.val i j)).trans (unitaryInvolution_apply F 2 1 (A.val i j)).symm
  rw [hbar,Matrix.mul_one]
  exact hA

/-- A literal four-field Hermitian isometry has a physical Clifford
lift commuting exactly with the collective cubic. -/
theorem exists_cubic_clifford_realizes_natural_isometry
    (hF : Nat.card F = 4) (w : Fˣ) (hw : w ≠ 1)
    (a : (Fin n → F) ≃ₗ[F] (Fin n → F))
    (hA : ∀ x y, gramForm (fourField hF) (1 : Matrix (Fin n) (Fin n) F) (a x) (a y) =
      gramForm (fourField hF) (1 : Matrix (Fin n) (Fin n) F) x y) :
    let e := binaryFieldLabelEquiv hF w hw n
    let σ := MulAut.congr e.symm (linearLabelAction a)
    ∃ W : Matrix.unitaryGroup (Bits n) ℂ, IsCliffordUnitary W.val ∧
      RealizesAction (standardSystem n) (Unitary.toUnits W) σ ∧
      Commute (Unitary.toUnits W) (collectiveUnit canonicalCubicUnary n canonicalCubicUnary_unitary) := by
  intro e σ
  let s := standardSystem n
  let Q := collectiveUnit canonicalCubicUnary n canonicalCubicUnary_unitary
  let τ := canonicalCubicBinaryAction hF w hw n
  have hpair : ∀ p q, pairingValue (σ p) (σ q) = pairingValue p q :=
    preserves_binary_pauli_pairing_of_preserves_hermitian hF w hw a hA
  have hcongr (γ : MulAut (Labels F n)) (p : BinaryLabel n) :
      e ((MulAut.congr e.symm γ) p) = γ (e p) := by
    change e (e.symm (γ (e p))) = γ (e p)
    rw [e.apply_symm_apply]
  have hτ (p : BinaryLabel n) : e (τ p) = linearLabelAction (scalarLinearAction w) (e p) :=
    hcongr _ _
  have hσ (p : BinaryLabel n) : e (σ p) = linearLabelAction a (e p) := hcongr _ _
  have hf (p : BinaryLabel n) (hp : τ p = p) : p = 1 := by
    apply e.injective
    rw [map_one]
    apply scalarLabel_fixedFree w hw
    rw [← hτ,hp]
  have hcomm : Function.Commute σ τ := by
    intro p
    apply e.injective
    rw [hσ,hτ,hτ,hσ]
    exact linearLabel_commute_scalar a w (e p)
  obtain ⟨U,_,hU⟩ := exists_clifford_realizes_pairing_automorphism σ hpair
  obtain ⟨q,hV,hc⟩ := exists_commuting_correction s (Unitary.toUnits U) Q σ τ hU
    (canonicalCubicBinaryAction_realized hF w hw) hcomm hf
  let V : Matrix.unitaryGroup (Bits n) ℂ := ⟨s.representative q,s.unitary q⟩
  let W := V*U
  have hW : Unitary.toUnits W = s.representative q * Unitary.toUnits U := Units.ext rfl
  have hWσ : RealizesAction s (Unitary.toUnits W) σ := hW.symm ▸ hV
  have hWQ : Commute (project (Unitary.toUnits W)) (project Q) := hW.symm ▸ hc
  exact ⟨W,clifford_of_realizes_standard W σ hWσ,hWσ,
    commute_of_projective_commute (Unitary.toUnits W) Q hWQ
      (collectiveMatrix_trace_ne_zero canonicalCubicUnary n canonicalCubicUnary_trace)⟩

/-- The actual Clifford intertwines the ordinary representation exactly,
by the uniqueness of the perfect lift. -/
theorem exists_cubic_clifford_of_coordinate_automorphism
    (hF : Nat.card F = 4) (hn : 4 ≤ n) (w : Fˣ) (hw : w ≠ 1)
    (T : StandardSU F n ≃* SUid (unitaryInvolution F 2 1) n)
    (ρ : StandardSU F n →* AmbientGroup n)
    (hρ : ∀ g, RealizesAction (standardSystem n) (ρ g) (canonicalWeilBinaryAction hF w hw T g))
    (hρQ : ∀ g, Commute (project (ρ g))
      (project (collectiveUnit canonicalCubicUnary n canonicalCubicUnary_unitary)))
    (β : MulAut (StandardSU F n)) (A : GL (Fin n) F)
    (hA : conjTr (unitaryInvolution F 2 1) A.val * A.val = 1)
    (hβ : ∀ g, (T (β g)).val = A * (T g).val * A⁻¹) :
    ∃ W : Matrix.unitaryGroup (Bits n) ℂ, IsCliffordUnitary W.val ∧
      Commute W.val (tensorPower canonicalCubicUnary n) ∧
      ∀ g, conjugationHom (Unitary.toUnits W) (ρ g) = ρ (β g) := by
  let s := standardSystem n
  let Q := collectiveUnit canonicalCubicUnary n canonicalCubicUnary_unitary
  let e := binaryFieldLabelEquiv hF w hw n
  let τ := canonicalCubicBinaryAction hF w hw n
  let ℓ := generalLinearWeilBinaryAction hF w hw n
  let σ := ℓ A
  let a := (Matrix.GeneralLinearGroup.toLin A).toLinearEquiv
  have hpair : ∀ p q, pairingValue (σ p) (σ q) = pairingValue p q :=
    preserves_binary_pauli_pairing_of_preserves_hermitian hF w hw a
      (linearAction_of_unitary_preserves_stdHermitian hF A hA)
  have hcongr (γ : MulAut (Labels F n)) (p : BinaryLabel n) :
      e ((MulAut.congr e.symm γ) p) = γ (e p) := by
    change e (e.symm (γ (e p))) = γ (e p)
    rw [e.apply_symm_apply]
  have hτ (p : BinaryLabel n) : e (τ p) = linearLabelAction (scalarLinearAction w) (e p) :=
    hcongr _ _
  have hσ (p : BinaryLabel n) : e (σ p) = linearLabelAction a (e p) := hcongr _ _
  have hf (p : BinaryLabel n) (hp : τ p = p) : p = 1 := by
    apply e.injective
    rw [map_one]
    apply scalarLabel_fixedFree w hw
    rw [← hτ,hp]
  have hcomm : Function.Commute σ τ := by
    intro p
    apply e.injective
    rw [hσ,hτ,hτ,hσ]
    exact linearLabel_commute_scalar a w (e p)
  have hQ := canonicalCubicBinaryAction_realized (n := n) hF w hw
  obtain ⟨U,_,hU⟩ := exists_clifford_realizes_pairing_automorphism σ hpair
  obtain ⟨q,hV,hc⟩ := exists_commuting_correction s (Unitary.toUnits U) Q σ τ hU hQ hcomm hf
  let V : Matrix.unitaryGroup (Bits n) ℂ := ⟨s.representative q,s.unitary q⟩
  let W := V*U
  have hW : Unitary.toUnits W = s.representative q * Unitary.toUnits U := Units.ext rfl
  have hWσ : RealizesAction s (Unitary.toUnits W) σ := hW.symm ▸ hV
  have hWQ : Commute (project (Unitary.toUnits W)) (project Q) := hW.symm ▸ hc
  have hWQexact := commute_of_projective_commute (Unitary.toUnits W) Q hWQ
    (collectiveMatrix_trace_ne_zero canonicalCubicUnary n canonicalCubicUnary_trace)
  refine ⟨W,clifford_of_realizes_standard W σ hWσ,congrArg Units.val hWQexact.eq,fun g => ?_⟩
  have hproj (x : StandardSU F n) :
      project (conjugationHom (Unitary.toUnits W) (ρ x)) = project (ρ (β x)) := by
    have ha : σ * canonicalWeilBinaryAction hF w hw T x * σ⁻¹ =
        canonicalWeilBinaryAction hF w hw T (β x) := by
      rw [canonicalWeilBinaryAction_eq_generalLinear,canonicalWeilBinaryAction_eq_generalLinear]
      change ℓ A * ℓ (T x).val * (ℓ A)⁻¹ = ℓ (T (β x)).val
      rw [hβ,map_mul,map_mul,map_inv]
    apply commuting_lift_unique s _ _ Q _ τ ?_ (hρ (β x)) hQ ?_ (hρQ (β x)) hf
    · rw [← ha]
      exact realizes_mul s (realizes_mul s hWσ (hρ x)) (realizes_inv s hWσ)
    · change Commute (project (Unitary.toUnits W * ρ x * (Unitary.toUnits W)⁻¹)) (project Q)
      simp only [map_mul,map_inv]
      exact (hWQ.mul_left (hρQ x)).mul_left hWQ.inv_left
  exact DFunLike.congr_fun (lift_eq_of_projective_eq hF hn
    ((conjugationHom (Unitary.toUnits W)).comp ρ) (ρ.comp β.toMonoidHom) hproj) g

private theorem orthonormalBasisChange_unitary (P R : GL (Fin n) F)
    (hP : conjTr (unitaryInvolution F 2 1) P.val * P.val = antidiag n)
    (hR : conjTr (unitaryInvolution F 2 1) R.val * R.val = antidiag n) :
    conjTr (unitaryInvolution F 2 1) (P*R⁻¹).val * (P*R⁻¹).val = 1 := by
  let σ := unitaryInvolution F 2 1
  have hr : R.val * (R⁻¹ : GL (Fin n) F).val = 1 := by
    rw [← Units.val_mul,mul_inv_cancel,Units.val_one]
  change conjTr σ (P*R⁻¹).val * (P*R⁻¹).val = 1
  rw [Units.val_mul,conjTr_mul]
  calc
    _ = conjTr σ (R⁻¹ : GL (Fin n) F).val * (conjTr σ P.val * P.val) * (R⁻¹ : GL (Fin n) F).val := by
      simp only [Matrix.mul_assoc]
    _ = conjTr σ (R⁻¹ : GL (Fin n) F).val * (conjTr σ R.val * R.val) * (R⁻¹ : GL (Fin n) F).val := by
      rw [hP, hR]
    _ = conjTr σ (R.val * (R⁻¹ : GL (Fin n) F).val) * (R.val * (R⁻¹ : GL (Fin n) F).val) := by
      rw [conjTr_mul]
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [hr,conjTr_one,Matrix.one_mul]

/-- Replace the natural orthonormal basis by a physical Clifford while
retaining the original cyclic symmetry and the actual ordinary core. -/
theorem exists_cubic_clifford_rebase (hF : Nat.card F = 4) (hn : 4 ≤ n)
    (w : Fˣ) (hw : w ≠ 1) (P R : GL (Fin n) F)
    (hP : conjTr (unitaryInvolution F 2 1) P.val * P.val = antidiag n)
    (hR : conjTr (unitaryInvolution F 2 1) R.val * R.val = antidiag n)
    (ρ : StandardSU F n →* AmbientGroup n)
    (hρ : ∀ g, RealizesAction (standardSystem n) (ρ g)
      (canonicalWeilBinaryAction hF w hw (conjEquiv R hR) g))
    (hρQ : ∀ g, Commute (project (ρ g))
      (project (collectiveUnit canonicalCubicUnary n canonicalCubicUnary_unitary))) :
    ∃ W : Matrix.unitaryGroup (Bits n) ℂ, IsCliffordUnitary W.val ∧
      Commute W.val (tensorPower canonicalCubicUnary n) ∧
      ∀ g, conjugationHom (Unitary.toUnits W) (ρ g) =
        ρ ((conjEquiv R hR).symm ((conjEquiv P hP) g)) := by
  let e := conjEquiv R hR
  let f := conjEquiv P hP
  let β : MulAut (StandardSU F n) := f.trans e.symm
  have hb (g : StandardSU F n) : (e (β g)).val = (P*R⁻¹) * (e g).val * (P*R⁻¹)⁻¹ := by
    change (e (e.symm (f g))).val = _
    rw [e.apply_symm_apply]
    change P*g.val*P⁻¹ = (P*R⁻¹) * (R*g.val*R⁻¹) * (P*R⁻¹)⁻¹
    group
  exact exists_cubic_clifford_of_coordinate_automorphism hF hn w hw e ρ hρ hρQ β
    (P*R⁻¹) (orthonormalBasisChange_unitary P R hP hR) hb

end
end AdditiveDichotomyRebuild.NativeCyclicChargeNormalizer
