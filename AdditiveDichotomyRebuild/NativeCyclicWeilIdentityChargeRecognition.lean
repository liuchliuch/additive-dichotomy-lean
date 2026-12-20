import AdditiveDichotomyRebuild.NativeCyclicWeilFinalRecognition
import AdditiveDichotomyRebuild.NativeCanonicalWeilChargeDual
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentPSUIdentityOrdinary

/-! The square-root normalization is exact on the perfect physical core.
Its symmetric moment-three recognition therefore restricts back to the
original identity charge on that same core. -/
namespace AdditiveDichotomyRebuild.NativeCyclicWeilFusion

open Module Matrix GateSemantics ProjectiveTower Representation
open SourceFormNormalization hiding Mat MatUnit
open NativeDihedralSocleExtraction NativeCyclicChargeNormalizer NativeMultiplicityMoments
open NativeCanonicalWeilCenter NativeCanonicalWeilTypes NativeCanonicalWeilOrbits
open NativeCanonicalPauliFrame NativePauliNormalizerTrace NativeExtraspecialOperatorBasis
open NativeFiniteFourthMomentAlmostSimple NativeResidualAlmostSimple
open CFSG.Quasithin CFSG.ClassicalGroups.UnitaryFlag CFSG.LocalAnalysis.ComponentInitial
open CFSG.LieType.Universal.Unitary CFSG.LieType.BorelTits
open scoped Matrix MatrixGroups

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2650000

/-- A perfect residual cover carries root coordinate one through the
form extension, hence its ordinary matrices are unchanged. -/
theorem normalized_form_residual_cover {Γ : Type} {H ι : Type*} [Group Γ] [Fintype Γ]
    [Group H] [Group.IsPerfect H] [Fintype ι] [DecidableEq ι]
    (s : SourceData Γ ι) (u : H→*WidthResidual Γ) (hu : Function.Surjective u) :
    ∃ v : H→*WidthResidual (Extension s), Function.Surjective v ∧
      ∀ g, imageRepresentation s (imageProjection s (v g).val)=s.representation (u g).val := by
  let ν := SourceFormNormalization.projection s
  let δ := (WidthResidual Γ).subtype.comp u
  let χ := SourceFormNormalization.multiplier s
  have hχ (g : H) : χ (δ g)=1 :=
    MonoidHom.mem_ker.mp (Abelianization.commutator_subset_ker (χ.comp δ)
      Group.IsPerfect.mem_commutator)
  let δ₀ : H→*Extension s :=
    { toFun := fun g => ⟨(δ g,1),by change (1:ℂˣ)^2=χ (δ g); rw [hχ,one_pow]⟩
      map_one' := Subtype.ext (Prod.ext (map_one δ) rfl)
      map_mul' g j := Subtype.ext (Prod.ext (map_mul δ g j) (one_mul 1).symm) }
  have hνδ : ν.comp δ₀=δ := rfl
  have hνC : ν.ker≤Subgroup.center (Extension s) := by
    intro g hg
    exact Subgroup.mem_center_iff.mpr fun j => (projection_kernel_central s g hg j).symm
  have hR : (WidthResidual (Extension s)).map ν=WidthResidual Γ := by
    rw [WidthResidual,map_perfectCore,Subgroup.map_top_of_surjective ν (projection_surjective s)]
  have hδ : δ₀.range.map ν=WidthResidual Γ := by
    rw [←MonoidHom.range_comp,hνδ,MonoidHom.range_comp,MonoidHom.range_eq_top.mpr hu,
      Subgroup.map_top,Subgroup.range_subtype]
  letI : Group.IsPerfect δ₀.range :=
    Group.IsPerfect.ofSurjective (f:=δ₀.rangeRestrict) δ₀.rangeRestrict_surjective
  have hEq : δ₀.range=WidthResidual (Extension s) :=
    perfect_subgroups_eq_of_same_central_image ν hνC _ _ (hδ.trans hR.symm)
  let v := δ₀.codRestrict (WidthResidual (Extension s)) (fun g => hEq ▸ ⟨g,rfl⟩)
  refine ⟨v,fun x => ?_,fun g => ?_⟩
  · have hx : x.val∈δ₀.range := hEq.symm ▸ x.property
    obtain ⟨g,hg⟩ := hx
    exact ⟨g,Subtype.ext hg⟩
  · rw [imageRepresentation_imageProjection]
    change FormConventionBridge.scalarMatrixUnit (ι:=ι) ((1:ℂˣ)⁻¹)*s.representation (u g).val=
      s.representation (u g).val
    rw [inv_one,FiniteFormExtension.scalarUnit_one,one_mul]

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]

/-- Symmetric moment-three recognition over a given standard cover,
for any original finite source and its literal residual representation. -/
theorem moment_three_given_charge_jordan
    {Γ : Type} [Group Γ] [Fintype Γ] (hF : Nat.card F=4) {n d : ℕ}
    (he : Even n) (A : Γ→*Matrix.unitaryGroup (Fin d) ℂ) (M : CyclicMomentThreeSocle A n)
    (u : StandardSU F n→*WidthResidual Γ) (hu : Function.Surjective u)
    (w : Fˣ) (hw : w≠1)
    (W : StandardSU F n≃*SUid (unitaryInvolution F 2 1) n)
    (ρ : StandardSU F n→*AmbientGroup n) (hρ : ∀ g, Commute (cubicChargeUnit n) (ρ g))
    (hAct : ∀ g, RealizesAction (standardSystem n) (ρ g) (canonicalWeilBinaryAction hF w hw W g)) :
    ∃ (α : MulAut (StandardSU F n)) (c : Basis (Fin d) ℂ (cubicChargeIndex n 1→ℂ))
      (D : MatUnit (Fin d)), ∀ g,
      jordanTargetCoordinates c (actualChargeMatrixHom ρ hρ 1 (α g)).val=
        D.val*(A (u g).val).val*D.inv := by
  classical
  have he₀ := he
  obtain ⟨r,hr⟩ := he
  have hnEq : n=2*r+0 := by omega
  cases hnEq
  let n := 2*r+0
  let H := StandardSU F n
  let h : UnitaryFieldData 2 1 F := fourField hF
  let s := M.source
  let L := Image s
  let η := normalizedFormUnitary s
  let B := M.image.projectiveGroup
  have hn := M.rank_ge
  have hd : 3≤Fintype.card (Fin d) := by rw [Fintype.card_fin]; have := M.degree_ge; omega
  letI : Nonempty (Fin d) := Fintype.card_pos_iff.mp (by omega)
  letI : Group.IsPerfect H := standardSU_isPerfect hF (by omega : 4≤2*r+0)
  obtain ⟨v,hv,hAv⟩ := normalized_form_residual_cover s u hu
  let γ := (imageProjection s).comp ((WidthResidual (Extension s)).subtype.comp v)
  have hγ := projective_range_of_residual_cover_of_almostSimple (imageProjection s) (imageProjection_surjective s)
    B hn M.lieModel v hv
  obtain ⟨ℓ,hℓ,hℓsurj⟩ := factor_given_perfect_cover_into_socleLift B γ hγ
  have hγA (g : H) : (η (γ g)).val=(A (u g).val).val := by
    have hg := congrArg Units.val (hAv g)
    rw [M.source_eq] at hg
    exact hg
  obtain ⟨e⟩ := psu_two_hypPSU_over_given_field (r:=r) (ε:=0) h hn M.lieModel
  obtain ⟨T,ηRoot,hT,hηRoot,hInner,_⟩ := psu_two_actual_line_transvections_for_unitary_model B
    (MulEquiv.refl _) (by omega : 1≤r) (by decide : (0:ℕ)≤1) hn M.lieModel h e
  let p : Placement 4 n := Fin.castLEEmb (by omega)
  obtain ⟨J,«Π»,U,hU,hC,b,c,D,S,hJ,hSA,hS,_,hMatch⟩ :=
    psu_two_moment_three_even_canonical_socle η (normalizedFormUnitary_injective s) hd M.tensor
      M.preserves M.moment B (MulEquiv.refl _) h (by decide : (0:ℕ)≤1) hn he₀ M.lieModel hF w hw p
      e T ηRoot (fun t => (hT t).1) (fun t => (hT t).2.1) (fun t => (hT t).2.2) hηRoot hInner
  let q := e.toMonoidHom.comp ((socleLiftProjection B).comp ℓ)
  have hq : Function.Surjective q := e.surjective.comp hℓsurj
  have hs (g : H) (z : hypSU h r 0) (hz : hypProj h r 0 z=q g) :
      project ((S.comp γ) g)=cubicChargeProjectiveAction 1 «Π» U hU hC z := by
    have hh : (ℓ g).val=γ g := DFunLike.congr_fun hℓ g
    change project (S (γ g)) = _
    rw [←hh]
    exact hMatch (ℓ g) z hz
  obtain ⟨α,hα⟩ := given_standardSU_charge_reparameterization h hn he₀ hF w hw 1 J hJ «Π» U hU hC hSA
    W ρ hρ hAct q hq (S.comp γ) hs
  obtain ⟨C₀,hC₀⟩ := matrix_algEquiv_is_inner (jordanTargetCoordinates b)
  refine ⟨α,c,D*C₀,fun g => ?_⟩
  have hEq : S (γ g)=actualChargeMatrixHom ρ hρ 1 (α g) := DFunLike.congr_fun hα g
  rw [←hEq,hS,hγA,hC₀]
  change D.val*(C₀.val*(A (u g).val).val*C₀.inv)*D.inv=
    (D.val*C₀.val)*(A (u g).val).val*(C₀.inv*D.inv)
  simp only [Matrix.mul_assoc]

/-- An ordinary Jordan similarity gives an equivalence between the
original residual action and the given literal canonical charge. -/
theorem moment_three_given_charge_equiv
    {Γ : Type} [Group Γ] [Fintype Γ] (hF : Nat.card F=4) {n d : ℕ}
    (he : Even n) (A : Γ→*Matrix.unitaryGroup (Fin d) ℂ) (M : CyclicMomentThreeSocle A n)
    (u : StandardSU F n→*WidthResidual Γ) (hu : Function.Surjective u)
    (w : Fˣ) (hw : w≠1) (W : StandardSU F n≃*SUid (unitaryInvolution F 2 1) n)
    (ρ : StandardSU F n→*AmbientGroup n) (hρ : ∀ g, Commute (cubicChargeUnit n) (ρ g))
    (hAct : ∀ g, RealizesAction (standardSystem n) (ρ g) (canonicalWeilBinaryAction hF w hw W g)) :
    ∃ β : MulAut (StandardSU F n), Nonempty (Representation.Equiv
      (MultiplicityBellForms.representation (A.comp ((WidthResidual Γ).subtype.comp u)))
      (actualCubicChargeAction (ρ.comp β.toMonoidHom) (fun g => hρ (β g)) 1)) := by
  obtain ⟨β,c,D,hComp⟩ := moment_three_given_charge_jordan hF he A M u hu w hw W ρ hρ hAct
  let V := cubicChargeEigenspace n 1
  let k := cubicChargeIndex n 1
  let b := Module.finBasis ℂ V
  let B := actualCubicChargeAction (ρ.comp β.toMonoidHom) (fun g => hρ (β g)) 1
  let M₀ (g : StandardSU F n) := (actualChargeMatrixHom ρ hρ 1 (β g)).val
  let C := b.equivFun.trans c.equivFun
  let D₀ := (Matrix.GeneralLinearGroup.toLin D).toLinearEquiv
  let e := D₀.trans C.symm
  have he₀ (x : Fin d→ℂ) : C (e x)=D.val*ᵥx := by
    show C (C.symm (D₀ x))=D.val*ᵥx
    rw [C.apply_symm_apply]
    rfl
  have hb (g : StandardSU F n) (x : V) : M₀ g*ᵥb.equivFun x=b.equivFun (B g x) := by
    have hm : M₀ g=LinearMap.toMatrix b b (B g) := by
      dsimp only [M₀]
      rw [actualChargeMatrixHom_apply,cubicChargeRestrictionUnit_val]
      rfl
    rw [hm]
    exact LinearMap.toMatrix_mulVec_repr b b (B g) x
  have hc (N : Mat k) (x : k→ℂ) :
      jordanTargetCoordinates c N*ᵥc.equivFun x=c.equivFun (N*ᵥx) :=
    LinearMap.toMatrix_mulVec_repr c c ((Matrix.toLinAlgEquiv') N) x
  have hCoordinates (g : StandardSU F n) (x : V) :
      C (B g x)=jordanTargetCoordinates c (M₀ g)*ᵥC x := by
    change c.equivFun (b.equivFun (B g x))=
      jordanTargetCoordinates c (M₀ g)*ᵥc.equivFun (b.equivFun x)
    rw [←hb,hc]
  refine ⟨β,⟨Representation.Equiv.mk e (fun g => ?_)⟩⟩
  apply LinearMap.ext
  intro x
  apply C.injective
  change C (e ((A (u g).val).val*ᵥx))=C (B g (e x))
  rw [he₀,hCoordinates,he₀,hComp]
  simp only [Matrix.mulVec_mulVec,Matrix.mul_assoc,D.inv_val,Matrix.mul_one]

/-- The original physical identity charge has the exact ordinary
Weil matrix action after one reparameterization of its actual SU cover. -/
theorem native_moment_three_reindexed_cubic_match
    (hF : Nat.card F=4) (G : GateLibrary) {n d : ℕ} [Fintype (widthGroup G n)]
    (he : Even n) (A : widthGroup G n→*Matrix.unitaryGroup (Fin d) ℂ)
    (M : CyclicMomentThreeSocle A n) (u : StandardSU F n→*WidthResidual (widthGroup G n))
    (hu : Function.Surjective u) (hQ : ∀ g : widthGroup G n, Commute (cubicChargeUnit n) g.val)
    (E : Representation.Equiv (actualCubicChargeAction (widthGroup G n).subtype hQ 1)
      (MultiplicityBellForms.representation A))
    (w : Fˣ) (hw : w≠1) (R : GL (Fin n) F)
    (hR : conjTr (unitaryInvolution F 2 1) R.val*R.val=antidiag n)
    (ρ : StandardSU F n→*AmbientGroup n) (hρ : ∀ g, Commute (cubicChargeUnit n) (ρ g))
    (hρU : FiniteMomentCommutant.IsUnitary ρ)
    (hAct : ∀ g, RealizesAction (standardSystem n) (ρ g)
      (canonicalWeilBinaryAction hF w hw (conjEquiv R hR) g)) :
    ReindexedCubicChargeMatch (nativeAmbientResidualCover u) ρ (fun g => hQ (u g).val) hρ 1 := by
  let H := StandardSU F n
  let W := conjEquiv R hR
  obtain ⟨α,c,D,hComp⟩ := moment_three_given_charge_jordan hF he A M u hu w hw W ρ hρ hAct
  let σ := nativeAmbientResidualCover u
  let hσ (g : H) : Commute (cubicChargeUnit n) (σ g) := hQ (u g).val
  let A₀ := A.comp ((WidthResidual (widthGroup G n)).subtype.comp u)
  let E₀ : Representation.Equiv (actualCubicChargeAction σ hσ 1) (MultiplicityBellForms.representation A₀) :=
    Representation.Equiv.mk E.toLinearEquiv (fun g => E.toIntertwiningMap.isIntertwining' (u g).val)
  obtain ⟨β,C,hC⟩ := actual_charge_match_of_jordan_coordinates hF (by have := M.rank_ge; omega) w hw W σ ρ hσ hρ hρU hAct
    1 (by norm_num) A₀ E₀ c D α (Or.inl hComp)
  obtain ⟨Q,hQ'⟩ := ordinary_charge_match_reindexed σ ρ hσ hρ 1 C β hC
  exact ⟨β,Q,hQ'⟩

end
end AdditiveDichotomyRebuild.NativeCyclicWeilFusion
