import AdditiveDichotomyRebuild.NativeCyclicWeilFieldChange
import AdditiveDichotomyRebuild.NativeCyclicWeilCenterFixedAutomorphism

/-! The identity Weil charge is invariant under every actual unitary
automorphism, also when the ordinary group's scalar center is trivial. -/
namespace AdditiveDichotomyRebuild.NativeCyclicChargeNormalizer

open GateSemantics ProjectiveTower Matrix Module Representation
open NativeCanonicalWeilTypes NativeCanonicalWeilCenter NativeCanonicalWeilOrbits
open NativeCanonicalPauliFrame NativePauliNormalizerTrace
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective
open CFSG.ClassicalGroups.UnitaryFlag CFSG.LocalAnalysis.ComponentInitial.UnitaryHigher
open CFSG.LieType.Universal.Unitary CFSG.LieType.BorelTits CFSG.Open
open scoped Matrix MatrixGroups

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {F : Type} [Field F] [Finite F] [CharP F 2] {n : ℕ}

private theorem fourField_automorphism_dichotomy (hF : Nat.card F=4)
    (w : Fˣ) (hw : w≠1) (φ : F ≃+* F) :
    φ=1 ∨ φ=unitaryInvolution F 2 1 := by
  let f := Units.map φ.toMonoidHom
  have h3 : Nat.card Fˣ=3 := by rw [Nat.card_units,hF]
  have hOrder : orderOf w=3 := by
    have hd := orderOf_dvd_natCard w
    rw [h3] at hd
    exact ((Nat.dvd_prime Nat.prime_three).mp hd).resolve_left (fun h =>
      hw (orderOf_eq_one_iff.mp h))
  have hPrim : IsPrimitiveRoot w 3 := by
    refine ⟨?_,fun l h => ?_⟩
    · simpa only [hOrder] using pow_orderOf_eq_one w
    · rwa [←hOrder,orderOf_dvd_iff_pow_eq_one]
  let e : Fin 3 → Fˣ := fun i => w^i.val
  have hInj : Function.Injective e :=
    fun i j h => Fin.ext (hPrim.pow_inj i.isLt j.isLt h)
  have hSurj : Function.Surjective e :=
    ((Nat.bijective_iff_injective_and_card e).mpr ⟨hInj,by simp [h3]⟩).surjective
  obtain ⟨i,hi⟩ := hSurj (f w)
  fin_cases i
  · exfalso
    apply hw
    apply Units.ext
    apply φ.injective
    have hv := congrArg Units.val hi
    have hφ (a : F) : φ.toMonoidHom a = φ a := rfl
    have hv' : (1 : F) = φ (w : F) := by
      simpa only [e,f,pow_zero,Units.val_one,Units.coe_map,hφ] using hv
    exact hv'.symm.trans (map_one φ).symm
  · left
    apply fourField_aut_eq_one_of_fix hF w hw φ
    simpa [e,f] using (congrArg Units.val hi).symm
  · right
    let bar := unitaryInvolution F 2 1
    have he : φ (w:F)=bar (w:F) := by
      rw [unitaryInvolution_apply]
      simpa [e,f] using (congrArg Units.val hi).symm
    have hFix : (φ.trans bar.symm) (w:F)=w := by
      change bar.symm (φ (w:F))=w
      rw [he,bar.symm_apply_apply]
    have hEq := fourField_aut_eq_one_of_fix hF w hw (φ.trans bar.symm) hFix
    apply RingEquiv.ext
    intro a
    apply bar.symm.injective
    exact (congrArg (fun γ : F≃+*F => γ a) hEq).trans (bar.symm_apply_apply a).symm

private theorem identityGramSU_eq_gram (hF : Nat.card F=4) :
    SUid (unitaryInvolution F 2 1) n =
      gramSU (fourField hF) (1 : Matrix (Fin n) (Fin n) F) := by
  have hm (A : Matrix (Fin n) (Fin n) F) :
      A.map (unitaryInvolution F 2 1)=A.map (fourField hF).bar := by
    ext i j
    rw [Matrix.map_apply,Matrix.map_apply,unitaryInvolution_apply,(fourField hF).bar_apply]
  ext g
  rw [mem_SUid,mem_gramSU,conjTr,hm]
  simp only [Matrix.mul_one]
  exact and_comm

private theorem identityGram_scalars_eq_center (hF : Nat.card F=4) (hn : 4≤n) :
    let h := fourField hF
    let H := gramSU h (1 : Matrix (Fin n) (Fin n) F)
    normOneScalars h H n=Subgroup.center H := by
  intro h H
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hF' : Nat.card F=(2^1)^2 := hF
  have hnq : (n,2^1)≠(3,2) := fun e => by have := congrArg Prod.fst e; omega
  let E : H ≃* StatedSU n 2 F :=
    MulEquiv.subgroupCongr ((identityGramSU_eq_gram hF).symm.trans (SUid_eq_statedSU hF' n))
  have hCenter : Subgroup.center (StatedSU n 2 F) =
      (StatedScalars (Fin n) F).subgroupOf (StatedSU n 2 F) :=
    (isQuasisimple_statedSU_of_card hF' (by omega : 3≤n) hnq).2
  refine le_antisymm (normOneScalars_le_center h H n) (fun z hz => ?_)
  have hEz := Subgroup.mem_map_of_mem E.toMonoidHom hz
  rw [CFSG.LieType.Universal.Unitary.map_center_mulEquiv E,hCenter] at hEz
  obtain ⟨u,hu⟩ : ∃ u : Fˣ, Matrix.GeneralLinearGroup.scalar (Fin n) u=z.val := hEz
  have h3 : Nat.card Fˣ=3 := by rw [Nat.card_units,hF]
  have hPow : u^3=1 := by rw [←h3,pow_card_eq_one']
  have hNorm : h.norm (u:F)=1 := by
    change (u:F)*h.bar (u:F)=1
    rw [h.bar_apply,←pow_succ']
    exact congrArg Units.val hPow
  have hdet : Matrix.GeneralLinearGroup.det z.val=1 := by
    have hm := (mem_gramSU.mp z.property).2
    exact Units.ext hm
  rw [←hu,Matrix.GeneralLinearGroup.det_scalar,Fintype.card_fin] at hdet
  exact ⟨u,hNorm,hdet,hu.symm⟩

private theorem identityCoordinateUnitaryPart (hF : Nat.card F=4) (hn : 4≤n)
    (w : Fˣ) (hw : w≠1) (α : MulAut (SUid (unitaryInvolution F 2 1) n)) :
    ∃ A : GL (Fin n) F,
      conjTr (unitaryInvolution F 2 1) A.val * A.val=1 ∧
      ((∀ g, (α g).val=A*g.val*A⁻¹) ∨
       (∀ g, (α g).val=A*(coordinateFieldAutomorphism hF g).val*A⁻¹)) := by
  let h := fourField hF
  let H := gramSU h (1 : Matrix (Fin n) (Fin n) F)
  let E : SUid (unitaryInvolution F 2 1) n ≃* H := MulEquiv.subgroupCongr (identityGramSU_eq_gram hF)
  let β : MulAut H := E.symm.trans (α.trans E)
  let J : GL (Fin n) F := 1
  have hJ : IsPrimeFormGram J := by
    constructor
    · change (1 : Matrix (Fin n) (Fin n) F).transpose=1
      exact Matrix.transpose_one
    · intro i j
      change (1 : Matrix (Fin n) (Fin n) F) i j ∈ _
      rw [Matrix.one_apply]
      split_ifs
      · exact one_mem _
      · exact zero_mem _
  obtain ⟨R,hR⟩ := exists_wittMatrix (show Nat.card F=(2^1)^2 from hF) n
  letI := standardSU_isPerfect hF hn
  letI : Group.IsPerfect H := Group.IsPerfect.ofSurjective
    (f:=((conjEquiv R hR).trans E).toMonoidHom) ((conjEquiv R hR).trans E).surjective
  obtain ⟨φ,A,hA⟩ := primeForm_automorphism_is_semilinear h hn hJ
    (identityGram_scalars_eq_center hF hn) β
  have hUA : conjTr (unitaryInvolution F 2 1) A.val.val*A.val.val=1 := by
    have hu := mem_primeFormUnitary.mp A.property
    change ((A.val : Matrix (Fin n) (Fin n) F).map h.bar)ᵀ*1*A.val.val=1 at hu
    rw [Matrix.mul_one] at hu
    have he : ((A.val : Matrix (Fin n) (Fin n) F).map h.bar)ᵀ =
        conjTr (unitaryInvolution F 2 1) A.val.val := by
      ext i j
      rw [Matrix.transpose_apply,Matrix.map_apply,conjTr,Matrix.transpose_apply,Matrix.map_apply,
        h.bar_apply,unitaryInvolution_apply]
    rwa [he] at hu
  have hAction (g : SUid (unitaryInvolution F 2 1) n) :
      (α g).val=A.val*glAut φ g.val*A.val⁻¹ := by
    have he := congrArg (fun f : MulAut H => (f (E g)).val) hA
    simp only [β,MulEquiv.trans_apply,MulEquiv.symm_apply_apply,MulAut.mul_apply] at he
    exact he
  refine ⟨A.val,hUA,?_⟩
  rcases fourField_automorphism_dichotomy hF w hw φ with rfl | rfl
  · left
    intro g
    simpa using hAction g
  · right
    exact hAction

/-- Realize every actual standard SU automorphism by a cubic
normalizing physical matrix, including the centerless ranks. -/
theorem exists_cubic_normalizing_intertwiner_of_automorphism_all_ranks
    (hF : Nat.card F=4) (hn : 4≤n) (w : Fˣ) (hw : w≠1)
    (R : GL (Fin n) F) (hR : conjTr (unitaryInvolution F 2 1) R.val*R.val=antidiag n)
    (ρ : StandardSU F n→*AmbientGroup n)
    (hAct : ∀ g, RealizesAction (standardSystem n) (ρ g)
      (canonicalWeilBinaryAction hF w hw (conjEquiv R hR) g))
    (hQ : ∀ g, Commute (cubicChargeUnit n) (ρ g)) (α : MulAut (StandardSU F n)) :
    ∃ W : AmbientGroup n,
      (conjugationHom W (cubicChargeUnit n)=cubicChargeUnit n ∨
       conjugationHom W (cubicChargeUnit n)=(cubicChargeUnit n)⁻¹) ∧
      ∀ g, conjugationHom W (ρ g)=ρ (α g) := by
  let T := conjEquiv R hR
  let Q := cubicChargeUnit n
  let β := T.trans ((coordinateFieldAutomorphism hF).trans T.symm)
  let α₀ := T.symm.trans (α.trans T)
  have hβ : Function.Involutive β := by
    intro g
    apply T.injective
    simp only [β,MulEquiv.trans_apply,MulEquiv.apply_symm_apply]
    exact (coordinateFieldAutomorphism hF).left_inv (T g)
  have hInner (δ : MulAut (StandardSU F n)) (A : GL (Fin n) F)
      (hA : conjTr (unitaryInvolution F 2 1) A.val*A.val=1)
      (hδ : ∀ g, (T (δ g)).val=A*(T g).val*A⁻¹) :
      ∃ W : AmbientGroup n, conjugationHom W Q=Q ∧
        ∀ g, conjugationHom W (ρ g)=ρ (δ g) := by
    obtain ⟨W,_,hWQ,hW⟩ := exists_cubic_clifford_of_coordinate_automorphism
      hF hn w hw T ρ hAct (fun g => ((hQ g).map project).symm) δ A hA hδ
    refine ⟨Unitary.toUnits W,?_,hW⟩
    have h : Commute (Unitary.toUnits W) Q := Units.ext hWQ.eq
    change Unitary.toUnits W*Q*(Unitary.toUnits W)⁻¹=Q
    rw [h.eq,mul_assoc,mul_inv_cancel,mul_one]
  obtain ⟨A,hA,hα⟩ := identityCoordinateUnitaryPart hF hn w hw α₀
  have hTα (g : StandardSU F n) : α₀ (T g)=T (α g) := by
    simp only [α₀,MulEquiv.trans_apply,MulEquiv.symm_apply_apply]
  rcases hα with h | h
  · obtain ⟨U,hU,hUact⟩ := hInner α A hA (fun g => hTα g ▸ h (T g))
    exact ⟨U,Or.inl hU,hUact⟩
  · let δ := β.trans α
    have hδ (g : StandardSU F n) : (T (δ g)).val=A*(T g).val*A⁻¹ := by
      change (T (α (β g))).val=_
      rw [←hTα,h]
      have he : coordinateFieldAutomorphism hF (T (β g))=T g := by
        have hh := congrArg T (hβ g)
        simpa only [β,MulEquiv.trans_apply,MulEquiv.apply_symm_apply] using hh
      rw [he]
    obtain ⟨U,hU,hUact⟩ := hInner δ A hA hδ
    obtain ⟨V,hV,hVact⟩ := exists_cubic_field_intertwiner hF hn w hw T ρ hAct hQ
    have hComp (x : AmbientGroup n) :
        conjugationHom (U*V) x=conjugationHom U (conjugationHom V x) := by
      change U*V*x*(U*V)⁻¹=U*(V*x*V⁻¹)*U⁻¹
      group
    refine ⟨U*V,Or.inr ?_,fun g => ?_⟩
    · change conjugationHom (U*V) Q=Q⁻¹
      rw [hComp,hV,map_inv,hU]
    · rw [hComp,hVact,hUact]
      change ρ (α (β (β g)))=ρ (α g)
      rw [hβ]

/-- The same ordinary identity charge comparison at every logical rank. -/
theorem canonical_identity_charge_equiv_of_automorphism_all_ranks
    (hF : Nat.card F = 4) (hn : 4 ≤ n) (w : Fˣ) (hw : w ≠ 1)
    (R : GL (Fin n) F) (hR : conjTr (unitaryInvolution F 2 1) R.val * R.val = antidiag n)
    (ρ : StandardSU F n →* AmbientGroup n)
    (hAct : ∀ g, RealizesAction (standardSystem n) (ρ g)
      (canonicalWeilBinaryAction hF w hw (conjEquiv R hR) g))
    (hQ : ∀ g, Commute (collectiveUnit canonicalCubicUnary n canonicalCubicUnary_unitary) (ρ g))
    (α : MulAut (StandardSU F n)) :
    Nonempty (Representation.Equiv (actualCubicChargeAction ρ hQ 1)
      (actualCubicChargeAction (ρ.comp α.toMonoidHom) (fun g => hQ (α g)) 1)) := by
  obtain ⟨W,hW,hρ⟩ := exists_cubic_normalizing_intertwiner_of_automorphism_all_ranks
    hF hn w hw R hR ρ hAct hQ α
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
