import AdditiveDichotomyRebuild.NativeFiniteFourthMomentPSpEvenRootProjection

/-! At even rank two, a pair of field parameters on a single
transverse root replaces the three-direction commutator calculation. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open CFSG.ClassicalGroups.Alternating CFSG.LocalAnalysis.ComponentInitial
open CFSG.Open CFSG.RankThree.Classical CFSG.RankThree.PartOne.KCSpFull
open CFSG.ClassicalInvolution.Models.SymplecticPairs (gram)
open NativeExtraspecialOperatorBasis
open LinearMap (BilinForm GeneralLinearGroup)
open scoped commutatorElement Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

section Geometry

variable {F V : Type*} [Field F] [Fintype F] [CharP F 2] [AddCommGroup V] [Module F V]
variable {B : BilinForm F V} (hB : B.IsAlt) {e u x : V}

include F in
private theorem even_vector_double (z : V) : z+z=0 := by
  rw [←two_smul F z,CharTwo.two_eq_zero,zero_smul]

private theorem root_siegel_involution {v : V} (hv : B e v=0) (t : F) :
    siegel B hB e v t ^ 2 = 1 := by
  rw [pow_two,siegel_mul hB hv hv,even_vector_double (F := F),hB.self_eq_zero,add_zero,
    ←two_mul,CharTwo.two_eq_zero,zero_mul,siegel_zero]

private theorem two_field_parameters (hF : 4 ≤ Fintype.card F) :
    ∃ c : F, c ≠ 0 ∧ c ≠ 1 := by
  classical
  by_contra! h
  let f (x : F) : Bool := decide (x = 0)
  have hi : Function.Injective f := by
    intro x y hxy
    by_cases hx : x=0
    · have hy : y=0 := by simpa [f,hx,eq_comm] using hxy
      exact hx.trans hy.symm
    · have hy : y ≠ 0 := by simpa [f,hx,eq_comm] using hxy
      exact (h x hx).trans (h y hy).symm
  have hle := Fintype.card_le_of_injective f hi
  rw [Fintype.card_bool] at hle
  omega

private theorem fixed_axis_commutator
    (heu : B e u=0) (hex : B e x=0) (hxu : B x u=1)
    {s : F} (hs : s ≠ 0) :
    ⁅symplecticTransvection B hB u s⁻¹,siegel B hB e (s • x) 0⁆ =
      siegel B hB e u s := by
  let w := s • x
  let T := symplecticTransvection B hB u s⁻¹
  have hTe : (T : V →ₗ[F] V) e = e := by
    rw [show (T : V →ₗ[F] V) e = _ from symplecticTransvection_apply hB u s⁻¹ e,
      heu,mul_zero,zero_smul,add_zero]
  have hwU : B w u=s := by simp [w,map_smul,LinearMap.smul_apply,hxu]
  have hTw : (T : V →ₗ[F] V) w = w+u := by
    rw [show (T : V →ₗ[F] V) w = _ from symplecticTransvection_apply hB u s⁻¹ w,
      hwU,inv_mul_cancel₀ hs,one_smul]
  have hew : B e w=0 := by simp [w,map_smul,hex]
  have hew' : B e (w+u)=0 := by rw [map_add,hew,heu,add_zero]
  have hww : B w (w+u)=s := by rw [map_add,hB.self_eq_zero,zero_add,hwU]
  have hi : (siegel B hB e w 0)⁻¹ = siegel B hB e w 0 :=
    inv_eq_of_mul_eq_one_right
      (by simpa only [pow_two] using root_siegel_involution hB hew 0)
  have hconv : T * siegel B hB e w 0 * T⁻¹ =
      siegel B hB e (w+u) 0 := by
    rw [siegel_conj hB (symplecticTransvection_mem_bilinIsometryGroup hB u _)]
    rw [hTe,hTw]
  change ⁅T,siegel B hB e w 0⁆ = _
  rw [commutatorElement_def,hconv,hi,siegel_mul hB hew' hew,hww,
    zero_add,add_right_comm,even_vector_double (F := F),zero_add]
  simp only [zero_add]

/-- Over an even field of at least four elements, an actual relative
root and the point radical contain the whole axis center in their
derived 2-group. Only one transverse symplectic pair is needed. -/
theorem even_long_root_in_rank_two_derived_two_group
    (hF : 4 ≤ Fintype.card F) (heu : B e u=0) (hex : B e x=0) (hxu : B x u=1) :
    ∃ P : Subgroup (GeneralLinearGroup F V), IsPGroup 2 P ∧ P ≤ bilinIsometryGroup B ∧
      ∀ t : F, ∃ z : commutator P, (z.val : GeneralLinearGroup F V) =
        symplecticTransvection B hB e t := by
  let R := pointRadical B hB e
  have hR : IsPGroup 2 R := by
    intro g
    obtain ⟨w,c,hw,hg⟩ := mem_pointRadical.mp g.property
    refine ⟨1,Subtype.ext ?_⟩
    change g.val ^ (2^1) = 1
    rw [pow_one,←hg,root_siegel_involution hB hw]
  let T0 : Multiplicative F →* GeneralLinearGroup F V :=
    { toFun := fun a => symplecticTransvection B hB u a.toAdd
      map_one' := symplecticTransvection_zero hB u
      map_mul' := fun a b => (symplecticTransvection_mul hB u a.toAdd b.toAdd).symm }
  let T := T0.range
  have hT : IsPGroup 2 T := by
    apply IsPGroup.of_surjective _ T0.rangeRestrict T0.rangeRestrict_surjective
    intro z
    refine ⟨1,?_⟩
    change (2:ℕ) • z.toAdd = (0:F)
    rw [←Nat.cast_smul_eq_nsmul F,CharP.cast_eq_zero F 2,zero_smul]
  have hI : T ≤ bilinIsometryGroup B := by
    rintro _ ⟨s,rfl⟩
    exact symplecticTransvection_mem_bilinIsometryGroup hB u s.toAdd
  have hTR : T ≤ Subgroup.normalizer R := by
    apply Subgroup.le_normalizer_iff.mpr
    rintro _ ⟨s,rfl⟩ r hr
    have hfix : ((T0 s : GeneralLinearGroup F V) : V →ₗ[F] V) e=e := by
      change (symplecticTransvection B hB u s.toAdd : V →ₗ[F] V) e=e
      rw [symplecticTransvection_apply,heu,mul_zero,zero_smul,add_zero]
    simpa only [hfix,R] using conj_mem_pointRadical hB (hI ⟨s,rfl⟩) hr
  let P := T ⊔ R
  have hP : IsPGroup 2 P := hT.to_sup_of_normal_right' hR hTR
  refine ⟨P,hP,sup_le hI (pointRadical_le_bilinIsometryGroup hB e),?_⟩
  intro t
  by_cases ht : t=0
  · subst t
    exact ⟨1,(symplecticTransvection_zero hB e).symm⟩
  obtain ⟨c,hc,hc1⟩ := two_field_parameters hF
  let s := c*t
  let r := (c+1)*t
  have hs : s ≠ 0 := mul_ne_zero hc ht
  have hr : r ≠ 0 := mul_ne_zero (by
    intro h
    exact hc1 ((eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq 1))) ht
  have hsr : s+r=t := by
    change c*t+(c+1)*t=t
    rw [add_mul,one_mul,←add_assoc,←two_mul,CharTwo.two_eq_zero,zero_mul,zero_add]
  have hTP : T ≤ P := le_sup_left
  have hRP : R ≤ P := le_sup_right
  let A (d : F) : P := ⟨T0 (Multiplicative.ofAdd d⁻¹),hTP ⟨_,rfl⟩⟩
  let B' (d : F) : P := ⟨siegel B hB e (d • x) 0,hRP
    (siegel_mem_pointRadical hB (by simp [map_smul,hex]) 0)⟩
  have hcomm (a b : P) : ⁅a,b⁆ ∈ commutator P :=
    Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)
  refine ⟨⟨⁅A s,B' s⁆*⁅A r,B' r⁆,mul_mem (hcomm _ _) (hcomm _ _)⟩,?_⟩
  change ⁅symplecticTransvection B hB u s⁻¹,siegel B hB e (s • x) 0⁆ *
    ⁅symplecticTransvection B hB u r⁻¹,siegel B hB e (r • x) 0⁆ = _
  rw [fixed_axis_commutator hB heu hex hxu hs,fixed_axis_commutator hB heu hex hxu hr,
    siegel_mul hB heu heu,even_vector_double (F := F),hB.self_eq_zero,add_zero,hsr]
  apply Units.ext
  apply LinearMap.ext
  intro w
  rw [siegel_apply hB (map_zero (B e)),symplecticTransvection_apply]
  simp

end Geometry

/-- The literal rank-two even point projector has nonzero trace-free
part in every faithful odd-dimensional action. -/
theorem exists_psp_four_even_rootAverage_not_scalar {G ι : Type*} {F : Type}
    [Group G] [Fintype ι] [DecidableEq ι] [Field F] [Fintype F] [CharP F 2]
    (hF : 4 ≤ Fintype.card F)
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (β : StatedSp 2 F →* G) (hβ : Function.Injective β)
    (hOdd : Odd (Fintype.card ι)) :
    ∃ w : LongRootSpace 2 F, w ≠ 0 ∧
      ∀ c : ℂ, rootAverage ρ β w ≠ c • (1 : Mat ι) := by
  classical
  let e : LongRootSpace 2 F := Pi.single (Sum.inl 0) 1
  let u : LongRootSpace 2 F := Pi.single (Sum.inl 1) 1
  let x : LongRootSpace 2 F := Pi.single (Sum.inr 1) 1
  have he : e ≠ 0 := by
    intro h
    exact (one_ne_zero : (1 : F) ≠ 0) (by simpa [e] using congrFun h (Sum.inl 0))
  let B := spForm 2 F
  have heu : B e u = 0 := by
    change spForm 2 F (Pi.single (Sum.inl 0) 1) (Pi.single (Sum.inl 1) 1) = 0
    rw [spForm_apply,_root_.single_dotProduct,Matrix.mulVec_single]
    simp [gram]
  have hex : B e x = 0 := by
    change spForm 2 F (Pi.single (Sum.inl 0) 1) (Pi.single (Sum.inr 1) 1) = 0
    rw [spForm_apply,_root_.single_dotProduct,Matrix.mulVec_single]
    simp [gram,Matrix.one_apply]
  have hxu : B x u = 1 := by
    change spForm 2 F (Pi.single (Sum.inr 1) 1) (Pi.single (Sum.inl 1) 1) = 1
    rw [spForm_apply,_root_.single_dotProduct,Matrix.mulVec_single]
    simp [gram,Matrix.one_apply,CharTwo.neg_eq]
  obtain ⟨P,hP,hPI,hZ⟩ := even_long_root_in_rank_two_derived_two_group
    (spForm_isAlt (r:=2) (K:=F)) hF heu hex hxu
  have : Finite P := Finite.of_injective
    (fun g : P => Matrix.GeneralLinearGroup.toLin.symm g.val)
    (Matrix.GeneralLinearGroup.toLin.symm.injective.comp Subtype.val_injective)
  have hle : P ≤ (spLin 2 F).range := by
    rw [range_spLin,← CFSG.RankThree.PartOne.KCSpIsotypic.bilinIsometryGroup_eq_sesqUnitaryGroup]
    exact hPI
  let E := MonoidHom.ofInjective (f := spLin 2 F) spLin_injective
  let f := E.symm.toMonoidHom.comp (Subgroup.inclusion hle)
  have hroot (t : F) : ∃ z : commutator P, f z.val=spTransvection e t := by
    obtain ⟨z,hz⟩ := hZ t
    refine ⟨z,spLin_injective ?_⟩
    have hv : spLin 2 F (f z.val) = (z.val : LinearMap.GeneralLinearGroup F (LongRootSpace 2 F)) :=
      congrArg Subtype.val (E.apply_symm_apply (Subgroup.inclusion hle z.val))
    rw [hv,spLin_spTransvection]
    exact hz
  exact ⟨e,he,even_rootAverage_not_scalar_of_derived_two_group ρ hρ β hβ hOdd e he hP f hroot⟩

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
