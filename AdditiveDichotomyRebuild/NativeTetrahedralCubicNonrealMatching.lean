import AdditiveDichotomyRebuild.NativeCyclicWeilNonrealCoreMatch
import AdditiveDichotomyRebuild.NativeCanonicalWeilChargeDual

/-! Ordinary recognition of the nonreal charge on any finite original
source. The source need not have the same physical width as the
canonical consecutive representation. -/
namespace AdditiveDichotomyRebuild.NativeCyclicWeilFusion

open GateSemantics ProjectiveTower Matrix Module Representation
open NativeCanonicalWeilCenter NativeCyclicChargeNormalizer NativeCanonicalWeilOrbits
open NativeCanonicalPauliFrame NativePauliNormalizerTrace NativeExtraspecialOperatorBasis
open NativeFiniteFourthMomentAlmostSimple NativeDihedralSocleExtraction NativeMultiplicityMoments
open CFSG.LieType.Universal.Unitary CFSG.LieType.BorelTits
open scoped Matrix

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {n : ℕ}

private def transposeChargeUnit {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : MatUnit ι) : MatUnit ι where
  val := C.val.transpose
  inv := C.inv.transpose
  val_inv := by rw [←Matrix.transpose_mul,C.inv_val,Matrix.transpose_one]
  inv_val := by rw [←Matrix.transpose_mul,C.val_inv,Matrix.transpose_one]

/-- Rebase the actual nonreal Jordan operator comparison into a true
ordinary charge equivalence, using the canonical field twist for the
contragredient option. -/
theorem moment_two_given_charge_equiv
    (hF : Nat.card F = 4) {Γ : Type} [Group Γ] [Fintype Γ] {d : ℕ}
    (he : Even n) (A : Γ →* Matrix.unitaryGroup (Fin d) ℂ)
    (M : CyclicMomentTwoSocle A n)
    (u : StandardSU F n →* WidthResidual Γ) (hu : Function.Surjective u)
    (ζ : ℂ) (hζ : ζ^3=1) (hζ₀ : ζ≠1)
    (w : Fˣ) (hw : w≠1) (T : StandardSU F n ≃* SUid (unitaryInvolution F 2 1) n)
    (ρ : StandardSU F n →* AmbientGroup n)
    (hρ : ∀ g, Commute (cubicChargeUnit n) (ρ g))
    (hρU : FiniteMomentCommutant.IsUnitary ρ)
    (hAct : ∀ g, RealizesAction (standardSystem n) (ρ g) (canonicalWeilBinaryAction hF w hw T g)) :
    ∃ β : MulAut (StandardSU F n), Nonempty
      (Representation.Equiv (MultiplicityBellForms.representation
        (A.comp ((WidthResidual Γ).subtype.comp u)))
        (actualCubicChargeAction (ρ.comp β.toMonoidHom) (fun g => hρ (β g)) ζ)) := by
  classical
  let K := cubicChargeIndex n ζ
  let CSpace := cubicChargeEigenspace n ζ
  let Y := actualChargeMatrixHom ρ hρ ζ
  let X := matrixUnits (A.comp ((WidthResidual Γ).subtype.comp u))
  obtain ⟨α,b,D,hJ⟩ := moment_two_given_charge_jordan hF he A M u hu ζ hζ hζ₀
    w hw T ρ hρ hAct
  have hCard : Fintype.card K = Fintype.card (Fin d) := by
    rw [← Module.finrank_fintype_fun_eq_card ℂ (η := K),Module.finrank_eq_card_basis b]
  let e := Fintype.equivOfCardEq hCard
  let R := Matrix.reindexAlgEquiv ℂ ℂ e
  let Q := jordanTargetCoordinates b
  obtain ⟨V,hV⟩ := matrix_algEquiv_is_inner (Q.trans R.symm)
  let X' := (Units.map R.symm.toMonoidHom).comp X
  let Z := Units.map R.symm.toMonoidHom D
  have hFrom (g : StandardSU F n) :
      R.symm (D.val*(A (u g).val).val*D.inv)=(Z*X' g*Z⁻¹).val := by
    change R.symm (D.val*(A (u g).val).val*D.inv) =
      R.symm D.val * R.symm (A (u g).val).val * R.symm D.inv
    rw [map_mul,map_mul]
  have hTo (x : Mat K) : R.symm (Q x)=V.val*x*V.inv := hV x
  have hRT (x : Mat (Fin d)) : R.symm x.transpose=(R.symm x).transpose := by
    ext i j
    rfl
  have hComp : ∃ β : MulAut (StandardSU F n), ∃ C : MatUnit K,
      ∀ g, C*X' g*C⁻¹ = Y (β g) := by
    rcases hJ with h | h
    · refine ⟨α,V⁻¹*Z,fun g => ?_⟩
      have he := congrArg R.symm (h g)
      change R.symm (Q (Y (α g)).val)=R.symm (D.val*(A (u g).val).val*D.inv) at he
      rw [hTo,hFrom] at he
      have hh : V*Y (α g)*V⁻¹=Z*X' g*Z⁻¹ := Units.ext he
      rw [show Y (α g)=V⁻¹*(Z*X' g*Z⁻¹)*V by rw [←hh]; group]
      group
    · obtain ⟨B,hB⟩ := canonical_charge_dual_is_field_twist hF (by have := M.rank_ge; omega)
        w hw T ρ hρ hρU hAct ζ hζ
      let β := T.trans ((coordinateFieldAutomorphism hF).trans T.symm)
      let Vt := transposeChargeUnit V
      refine ⟨α.trans β,B⁻¹*Vt*Z,fun g => ?_⟩
      have h₁ := congrArg R.symm (h g⁻¹)
      change R.symm (Q (Y (α g⁻¹)).val)=
        R.symm (D.val*(A (u g⁻¹⁻¹).val).val*D.inv).transpose at h₁
      rw [inv_inv,hTo,hRT,hFrom,α.map_inv g] at h₁
      have ht := congrArg Matrix.transpose h₁
      have hh : Vt⁻¹*transposeChargeUnit (Y ((α g)⁻¹))*Vt=Z*X' g*Z⁻¹ := by
        apply Units.ext
        change V.inv.transpose * (Y ((α g)⁻¹)).val.transpose * V.val.transpose =
          (Z*X' g*Z⁻¹).val
        simpa only [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.mul_assoc] using ht
      have hd' : transposeChargeUnit (Y ((α g)⁻¹))=B*Y (β (α g))*B⁻¹ :=
        Units.ext (hB (α g))
      rw [hd'] at hh
      change (B⁻¹*Vt*Z)*X' g*(B⁻¹*Vt*Z)⁻¹=Y (β (α g))
      rw [show Y (β (α g))=B⁻¹*Vt*(Z*X' g*Z⁻¹)*Vt⁻¹*B by rw [←hh]; group]
      group
  obtain ⟨β,C,hC⟩ := hComp
  let P : (Fin d→ℂ) ≃ₗ[ℂ] (K→ℂ) :=
    { toFun := fun x i => x (e i)
      invFun := fun y i => y (e.symm i)
      left_inv := fun _ => funext fun _ => congrArg _ (e.apply_symm_apply _)
      right_inv := fun _ => funext fun _ => congrArg _ (e.symm_apply_apply _)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  let S := (Matrix.GeneralLinearGroup.toLin C).toLinearEquiv
  let H := (Module.finBasis ℂ CSpace).equivFun
  let J := (P.trans S).trans H.symm
  refine ⟨β,⟨Representation.Equiv.mk J (fun g => ?_)⟩⟩
  apply LinearMap.ext
  intro x
  apply H.injective
  have hh : C*X' g=Y (β g)*C := by
    calc
      _ = (C*X' g*C⁻¹)*C := by simp [mul_assoc]
      _ = _ := by rw [hC]
  have hp : P ((X g).val.mulVec x) = (X' g).val.mulVec (P x) := by
    ext i
    change (∑ j : Fin d, (X g).val (e i) j*x j) =
      ∑ j : K, (X g).val (e i) (e j)*x (e j)
    exact (TensorFrameReflection.sum_equiv e (fun j => (X g).val (e i) j*x j)).symm
  have hH (v : CSpace) :
      H (actualCubicChargeAction ρ hρ ζ (β g) v) = (Y (β g)).val.mulVec (H v) := by
    have hY : (Y (β g)).val =
        LinearMap.toMatrix (Module.finBasis ℂ CSpace) (Module.finBasis ℂ CSpace)
          (actualCubicChargeAction ρ hρ ζ (β g)) := by
      dsimp only [Y]
      rw [actualChargeMatrixHom_apply,cubicChargeRestrictionUnit_val]
      rfl
    rw [hY]
    exact (LinearMap.toMatrix_mulVec_repr (Module.finBasis ℂ CSpace) (Module.finBasis ℂ CSpace)
      (actualCubicChargeAction ρ hρ ζ (β g)) v).symm
  change H (J ((X g).val.mulVec x)) =
    H (actualCubicChargeAction ρ hρ ζ (β g) (J x))
  rw [hH]
  change H (H.symm (C.val.mulVec (P ((X g).val.mulVec x)))) =
    (Y (β g)).val.mulVec (H (H.symm (C.val.mulVec (P x))))
  rw [H.apply_symm_apply,H.apply_symm_apply,hp,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec]
  exact congrArg (fun X : MatUnit K => X.val.mulVec (P x)) hh

end
end AdditiveDichotomyRebuild.NativeCyclicWeilFusion
