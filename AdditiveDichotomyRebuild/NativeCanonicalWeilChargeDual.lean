import AdditiveDichotomyRebuild.NativeCanonicalWeilGivenCharge
import AdditiveDichotomyRebuild.NativeCyclicWeilFieldChange

/-! Spin and the actual field intertwiner together preserve each charge.
Their invariant pairing identifies that charge's dual with its field twist. -/
namespace AdditiveDichotomyRebuild.NativeCyclicChargeNormalizer

open Matrix Module GateSemantics ProjectiveTower Representation
open NativeCanonicalWeilCenter NativeCanonicalWeilTypes NativeCanonicalWeilOrbits
open NativeCanonicalPauliFrame NativePauliNormalizerTrace NativeExtraspecialOperatorBasis
open NativeFiniteFourthMomentAlmostSimple NativeMultiplicityMoments
open CFSG.LieType.Universal.Unitary CFSG.LieType.BorelTits
open scoped Matrix MatrixGroups BigOperators

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

private theorem star_mulVec_for_dual {ι : Type*} [Fintype ι] (M : Mat ι) (x : ι→ℂ) :
    (fun i => star ((M*ᵥx) i))=M.map (starRingEnd ℂ)*ᵥ(fun i => star (x i)) := by
  funext i
  simp only [Matrix.mulVec,dotProduct,Matrix.map_apply,star_sum,star_mul',starRingEnd_apply]

variable {F : Type} [Field F] [Finite F] [CharP F 2] {n : ℕ}

/-- In the given charge coordinates, the contragredient of the
canonical lift is conjugate to its field twist by one matrix. -/
theorem canonical_charge_dual_is_field_twist
    (hF : Nat.card F=4) (hn : 4≤n) (w : Fˣ) (hw : w≠1)
    (T : StandardSU F n≃*SUid (unitaryInvolution F 2 1) n)
    (ρ : StandardSU F n→*AmbientGroup n) (hρ : ∀ g, Commute (cubicChargeUnit n) (ρ g))
    (hU : FiniteMomentCommutant.IsUnitary ρ)
    (hA : ∀ g, RealizesAction (standardSystem n) (ρ g) (canonicalWeilBinaryAction hF w hw T g))
    (ζ : ℂ) (hζ : ζ^3=1) :
    let β := T.trans ((coordinateFieldAutomorphism hF).trans T.symm)
    let R := actualChargeMatrixHom ρ hρ ζ
    ∃ C : MatUnit (cubicChargeIndex n ζ), ∀ g,
      (R g⁻¹).val.transpose=(C.val*(R (β g)).val)*C.inv := by
  intro β R
  obtain ⟨W,hW,hWR⟩ := exists_cubic_field_intertwiner hF hn w hw T ρ hA hρ
  let V := cubicChargeEigenspace n ζ
  let Q := cubicChargeUnit n
  let D := collectiveOperator canonicalCubicUnary n
  let L := Matrix.toLinAlgEquiv' (R:=ℂ) (n:=Bits n)
  let K := (spinAction n).comp (L W.val)
  have hWQ : Q*W*Q=W := by
    have he : W*Q*W⁻¹=Q⁻¹ := hW
    calc
      Q*W*Q=Q*(W*Q*W⁻¹)*W := by group
      _ = W := by rw [he,mul_inv_cancel,one_mul]
  have hζ₀ : ζ≠0 := by
    intro h
    rw [h] at hζ
    norm_num at hζ
  have hζbar : star ζ=ζ⁻¹ := by
    have hnζ := Complex.norm_eq_one_of_pow_eq_one hζ (by decide : (3:ℕ)≠0)
    rw [Complex.star_def,←Complex.inv_eq_conj hnζ]
  have hKmem (x : V) : K x.val∈V := by
    have hx : D x.val=ζ•x.val := Module.End.mem_eigenspace_iff.mp x.property
    have hm := congrArg (fun A : AmbientGroup n => L A.val x.val) hWQ
    rw [Units.val_mul,Units.val_mul,map_mul,map_mul] at hm
    change D (L W.val (D x.val))=L W.val x.val at hm
    rw [hx,map_smul,map_smul] at hm
    have hy : L W.val x.val∈D.eigenspace ζ⁻¹ := by
      apply Module.End.mem_eigenspace_iff.mpr
      have he := congrArg (ζ⁻¹ • ·) hm
      simpa only [smul_smul,inv_mul_cancel₀ hζ₀,one_smul] using he
    have hk := spinAction_collective_mem_eigenspace canonicalCubicUnary canonicalCubicUnary_unitary
      canonicalCubicUnary_det hy
    rw [←hζbar,star_star] at hk
    exact hk
  have hKinj : Function.Injective K := by
    have hSpinInj : Function.Injective (spinAction n) := by
      intro x y he
      have hh := congrArg (spinAction n) he
      rw [spinAction_sq,spinAction_sq] at hh
      have h₀ : (-1:ℂ)^n≠0 := pow_ne_zero _ (by norm_num)
      have h := congrArg ((((-1:ℂ)^n)⁻¹) • ·) hh
      simpa only [smul_smul,inv_mul_cancel₀ h₀,one_smul] using h
    intro x y he
    apply (Matrix.GeneralLinearGroup.toLin W).toLinearEquiv.injective
    change spinAction n (L W.val x) = spinAction n (L W.val y) at he
    exact hSpinInj he
  have hKρ (g : StandardSU F n) (x : Bits n→ℂ) :
      K (L (ρ g).val x)=L (ρ (β g)).val (K x) := by
    have he : W*ρ g=ρ (β g)*W := by
      have hh : W*ρ g*W⁻¹=ρ (β g) := hWR g
      rw [←hh,mul_assoc,inv_mul_cancel,mul_one]
    have hWg := congrArg (fun A : AmbientGroup n => L A.val x) he
    rw [Units.val_mul,Units.val_mul,map_mul,map_mul] at hWg
    have hSpinAll : (spinOnUnits n).comp ρ = ρ := by
      apply lift_eq_of_projective_eq hF hn
      intro k
      exact canonicalNaturalLift_spin_projective hF w hw (T k).val (ρ k) (hA k) (hρ k)
    have hSpin : spinOnUnits n (ρ (β g))=ρ (β g) := DFunLike.congr_fun hSpinAll (β g)
    change spinAction n (L W.val (L (ρ g).val x))=
      L (ρ (β g)).val (spinAction n (L W.val x))
    rw [show L W.val (L (ρ g).val x)=L (ρ (β g)).val (L W.val x) from hWg]
    exact spinAction_commutes_of_fixed (ρ (β g)) hSpin _
  let B : LinearMap.BilinForm ℂ V :=
    { toFun := fun x =>
        { toFun := fun y => (fun i => star (K x.val i))⬝ᵥy.val
          map_add' y z := dotProduct_add _ _ _
          map_smul' c y := dotProduct_smul _ _ _ }
      map_add' x y := by
        apply LinearMap.ext
        intro z
        change (fun i => star (K (x.val+y.val) i))⬝ᵥz.val=_
        rw [map_add]
        simp only [Pi.add_apply,star_add]
        exact add_dotProduct _ _ _
      map_smul' c x := by
        apply LinearMap.ext
        intro y
        change (fun i => star (K (c•x.val) i))⬝ᵥy.val=_
        rw [map_smulₛₗ]
        simp only [Pi.smul_apply,smul_eq_mul,star_mul',starRingEnd_apply,star_star]
        change (c • (fun i => star (K x.val i))) ⬝ᵥ y.val =
          c • ((fun i => star (K x.val i)) ⬝ᵥ y.val)
        exact smul_dotProduct _ _ _ }
  have hLeft : B.SeparatingLeft := by
    intro x hx
    by_contra! h₀
    let y : V := ⟨K x.val,hKmem x⟩
    have h₁ : y.val≠0 := by
      intro hy
      apply h₀
      exact Subtype.ext (hKinj (hy.trans (map_zero K).symm))
    obtain ⟨i,hi⟩ : ∃ i, y.val i≠0 := by
      by_contra! h
      exact h₁ (funext h)
    have hz := hx y
    change ∑ j : Bits n,star (y.val j)*y.val j=0 at hz
    have he : (∑ j : Bits n, (Complex.normSq (y.val j):ℂ))=0 := by
      have hnorm (z : ℂ) : star z * z = (Complex.normSq z : ℂ) := by
        rw [mul_comm,Complex.star_def,Complex.mul_conj]
      simpa only [starRingEnd_apply,hnorm] using hz
    have hsum : ∑ j : Bits n, Complex.normSq (y.val j)=0 := by exact_mod_cast he
    have hp : 0<Complex.normSq (y.val i) := Complex.normSq_pos.mpr hi
    have hle := Finset.single_le_sum (fun j _ => Complex.normSq_nonneg (y.val j)) (Finset.mem_univ i)
    linarith
  have hB : B.Nondegenerate := LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft hLeft
  let b := Module.finBasis ℂ V
  let H := LinearMap.BilinForm.toMatrix b B
  have hH : IsUnit H := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr
    ((LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).mp hB))
  let C := hH.unit
  have hC : C.val=H := hH.unit_spec
  refine ⟨C,fun g => ?_⟩
  let A := actualCubicChargeAction ρ hρ ζ
  have hInv : B.comp (A g) (A (β g))=B := by
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    let M : QubitMatrix n := (ρ (β g)).val
    change (fun i => star (K (L (ρ g).val x.val) i))⬝ᵥ(M*ᵥy.val)=
      (fun i => star (K x.val i))⬝ᵥy.val
    rw [hKρ]
    change (fun i => star ((M*ᵥK x.val) i))⬝ᵥ(M*ᵥy.val)=_
    rw [star_mulVec_for_dual]
    let v := fun i => star (K x.val i)
    change ((M.map (starRingEnd ℂ))*ᵥv)⬝ᵥ(M*ᵥy.val)=v⬝ᵥy.val
    rw [dotProduct_comm ((M.map (starRingEnd ℂ))*ᵥv),←Matrix.dotProduct_transpose_mulVec,
      Matrix.mulVec_mulVec]
    change v⬝ᵥ((Mᴴ*M)*ᵥy.val)=_
    rw [show Mᴴ*M=1 from hU (β g),Matrix.one_mulVec]
  have hR (k : StandardSU F n) : (R k).val=LinearMap.toMatrix b b (A k) := by
    rw [actualChargeMatrixHom_apply,cubicChargeRestrictionUnit_val]
    rfl
  have hMat : (R g).val.transpose*C.val*(R (β g)).val=C.val := by
    rw [hC,hR,hR]
    have hh := congrArg (LinearMap.BilinForm.toMatrix b) hInv
    rw [LinearMap.BilinForm.toMatrix_comp b b] at hh
    exact hh
  have hcancel : (R g⁻¹).val.transpose*(R g).val.transpose=1 := by
    rw [←Matrix.transpose_mul,←Units.val_mul,←map_mul,mul_inv_cancel,map_one,Units.val_one,Matrix.transpose_one]
  calc
    (R g⁻¹).val.transpose = (R g⁻¹).val.transpose*C.val*C.inv := by
      rw [Matrix.mul_assoc,C.val_inv,Matrix.mul_one]
    _ = (R g⁻¹).val.transpose*((R g).val.transpose*C.val*(R (β g)).val)*C.inv := by rw [hMat]
    _ = _ := by simp only [←Matrix.mul_assoc,hcancel,Matrix.one_mul]


private def transposeMatrixUnit {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : MatUnit ι) : MatUnit ι where
  val := C.val.transpose
  inv := C.inv.transpose
  val_inv := by rw [←Matrix.transpose_mul,C.inv_val,Matrix.transpose_one]
  inv_val := by rw [←Matrix.transpose_mul,C.val_inv,Matrix.transpose_one]

/-- Rebase the two Jordan alternatives in the caller's actual charge.
The transpose alternative changes the parameterization by the field involution. -/
theorem actual_charge_match_of_jordan_coordinates
    (hF : Nat.card F=4) (hn : 4≤n) (w : Fˣ) (hw : w≠1)
    (T : StandardSU F n≃*SUid (unitaryInvolution F 2 1) n)
    (σ ρ : StandardSU F n→*AmbientGroup n)
    (hσ : ∀ g, Commute (cubicChargeUnit n) (σ g))
    (hρ : ∀ g, Commute (cubicChargeUnit n) (ρ g))
    (hρU : FiniteMomentCommutant.IsUnitary ρ)
    (hρA : ∀ g, RealizesAction (standardSystem n) (ρ g) (canonicalWeilBinaryAction hF w hw T g))
    (ζ : ℂ) (hζ : ζ^3=1) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : StandardSU F n→*Matrix.unitaryGroup ι ℂ)
    (E : Representation.Equiv (actualCubicChargeAction σ hσ ζ) (MultiplicityBellForms.representation A))
    (b : Basis ι ℂ (cubicChargeIndex n ζ→ℂ)) (D : MatUnit ι) (α : MulAut (StandardSU F n))
    (hComp : (∀ g, jordanTargetCoordinates b (actualChargeMatrixHom ρ hρ ζ (α g)).val=
        D.val*(A g).val*D.inv) ∨
      (∀ g, jordanTargetCoordinates b (actualChargeMatrixHom ρ hρ ζ (α g)).val=
        (D.val*(A g⁻¹).val*D.inv).transpose)) :
    ∃ β : MulAut (StandardSU F n), ∃ C : MatUnit (cubicChargeIndex n ζ), ∀ g,
      C*actualChargeMatrixHom σ hσ ζ g*C⁻¹=actualChargeMatrixHom ρ hρ ζ (β g) := by
  classical
  let k := cubicChargeIndex n ζ
  let U₀ := cubicChargeEigenspace n ζ
  let X := actualChargeMatrixHom σ hσ ζ
  let Y := actualChargeMatrixHom ρ hρ ζ
  let L := LinearMap.toMatrixAlgEquiv (Module.finBasis ℂ U₀)
  let M := Matrix.toLinAlgEquiv' (R:=ℂ) (n:=ι)
  let P := L.symm.trans ((E.toLinearEquiv.conjAlgEquiv ℂ).trans M.symm)
  let Q := jordanTargetCoordinates b
  have hCard : Fintype.card k=Fintype.card ι := by
    have he := E.toLinearEquiv.finrank_eq
    change Module.finrank ℂ U₀ = Module.finrank ℂ (ι → ℂ) at he
    rw [Module.finrank_fintype_fun_eq_card] at he
    simpa only [k,cubicChargeIndex,Fintype.card_fin] using he
  let R := Matrix.reindexAlgEquiv ℂ ℂ (Fintype.equivOfCardEq hCard)
  obtain ⟨U,hU⟩ := matrix_algEquiv_is_inner (P.trans R.symm)
  obtain ⟨V,hV⟩ := matrix_algEquiv_is_inner (Q.trans R.symm)
  let Z := Units.map R.symm.toMonoidHom D*U
  have hP (g : StandardSU F n) : P (X g).val=(A g).val := by
    apply M.injective
    change M (M.symm (E.toLinearEquiv.conjAlgEquiv ℂ (L.symm (X g).val)))=M (A g).val
    rw [M.apply_symm_apply]
    have hX : L.symm (X g).val=actualCubicChargeAction σ hσ ζ g := by
      change L.symm (cubicChargeRestrictionUnit n ζ (cubicChargeCentralizingUnit (σ g) (hσ g))).val = _
      rw [cubicChargeRestrictionUnit_val]
      exact L.symm.apply_symm_apply _
    rw [hX,LinearEquiv.conjAlgEquiv_apply]
    apply LinearMap.ext
    intro x
    have he := LinearMap.congr_fun (E.toIntertwiningMap.isIntertwining' g) (E.toLinearEquiv.symm x)
    change E.toLinearEquiv (actualCubicChargeAction σ hσ ζ g (E.toLinearEquiv.symm x))=
      (MultiplicityBellForms.representation A g) (E.toLinearEquiv (E.toLinearEquiv.symm x)) at he
    rw [E.toLinearEquiv.apply_symm_apply] at he
    exact he
  have hFrom (g : StandardSU F n) :
      R.symm (D.val*(A g).val*D.inv)=(Z*X g*Z⁻¹).val := by
    rw [map_mul,map_mul,←hP g]
    have hh := hU (X g).val
    change R.symm (P (X g).val)=U.val*(X g).val*U.inv at hh
    rw [hh]
    change R.symm D.val*(U.val*(X g).val*U.inv)*R.symm D.inv=
      (R.symm D.val*U.val)*(X g).val*(U.inv*R.symm D.inv)
    simp only [Matrix.mul_assoc]
  have hTo (x : Mat k) : R.symm (Q x)=V.val*x*V.inv := hV x
  have hRT (x : Mat ι) : R.symm x.transpose=(R.symm x).transpose := by
    ext i j
    rfl
  rcases hComp with h | h
  · refine ⟨α,V⁻¹*Z,fun g => ?_⟩
    change (V⁻¹*Z)*X g*(V⁻¹*Z)⁻¹=Y (α g)
    have he := congrArg R.symm (h g)
    change R.symm (Q (Y (α g)).val)=R.symm (D.val*(A g).val*D.inv) at he
    rw [hTo,hFrom] at he
    have heu : V*Y (α g)*V⁻¹=Z*X g*Z⁻¹ := Units.ext he
    rw [show Y (α g)=V⁻¹*(Z*X g*Z⁻¹)*V by rw [←heu]; group]
    group
  · obtain ⟨B,hB⟩ := canonical_charge_dual_is_field_twist hF hn w hw T ρ hρ hρU hρA ζ hζ
    let β := T.trans ((coordinateFieldAutomorphism hF).trans T.symm)
    let Vt := transposeMatrixUnit V
    refine ⟨α.trans β,B⁻¹*Vt*Z,fun g => ?_⟩
    have he := congrArg R.symm (h g⁻¹)
    change R.symm (Q (Y (α g⁻¹)).val)=R.symm (D.val*(A g⁻¹⁻¹).val*D.inv).transpose at he
    rw [inv_inv,hTo,hRT,hFrom,map_inv,map_inv] at he
    have ht := congrArg Matrix.transpose he
    have hu : Vt⁻¹*transposeMatrixUnit (Y (α g)⁻¹)*Vt=Z*X g*Z⁻¹ := by
      apply Units.ext
      change V.inv.transpose * (Y (α g)⁻¹).val.transpose * V.val.transpose = (Z*X g*Z⁻¹).val
      simpa only [map_inv,Units.val_mul,Matrix.coe_units_inv,Matrix.transpose_mul,Matrix.transpose_transpose,
        Matrix.mul_assoc] using ht
    have hd : (Y (α g)⁻¹).val.transpose=B.val*(Y (β (α g))).val*B.inv := by
      simpa only [Y,β,map_inv,Matrix.coe_units_inv] using hB (α g)
    have hd' : transposeMatrixUnit (Y (α g)⁻¹)=B*Y (β (α g))*B⁻¹ := Units.ext hd
    rw [hd'] at hu
    change (B⁻¹*Vt*Z)*X g*(B⁻¹*Vt*Z)⁻¹=Y (β (α g))
    rw [show Y (β (α g))=B⁻¹*Vt*(Z*X g*Z⁻¹)*Vt⁻¹*B by rw [←hu]; group]
    group

end
end AdditiveDichotomyRebuild.NativeCyclicChargeNormalizer
