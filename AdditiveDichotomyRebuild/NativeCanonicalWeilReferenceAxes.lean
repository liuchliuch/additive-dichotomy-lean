import AdditiveDichotomyRebuild.NativeCanonicalWeilProjectiveAction
import CFSG.LocalAnalysis.ComponentInitial.UnitaryTransvectionGeneration

/-! A pinned orthonormal basis identifies the three reference natural
transvections with actual coordinate swaps. -/
namespace AdditiveDichotomyRebuild.NativeCyclicChargeNormalizer

open Module Matrix NativeFiniteFourthMomentAlmostSimple
open CFSG.ClassicalGroups.UnitaryFlag CFSG.LinearGroups CFSG.LieType.Universal.Unitary
open CFSG.LieType.BorelTits
open CFSG.LocalAnalysis.ComponentInitial CFSG.LocalAnalysis.ComponentInitial.UnitaryHigher
open scoped BigOperators Matrix MatrixGroups Pointwise
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 300000

variable {F : Type} [Field F] [Finite F] [CharP F 2] {r ε : ℕ} (h : UnitaryFieldData 2 1 F)
local notation "n" => (2*r+ε)
local notation "V" => HypIndex r ε → F
local notation "B" => hypForm h r ε
local notation "X" => UnitaryLines h r ε

/-- Literal orthonormal coordinates for the actual hyperbolic model. -/
theorem exists_hyp_orthonormal_coordinates :
    ∃ (e : Basis (Fin n) F V) (J : hypSU h r ε→*SUid (unitaryInvolution F 2 1) n),
      Function.Surjective J ∧
      (∀ z : hypSU h r ε, z ∈ hypScalars h r ε → ∃ c : Fˣ, (J z).val.val=(c:F)•1) ∧
      (∀ i j, B (e i) (e j)=if i=j then 1 else 0) ∧
      ∀ g v, e.equivFun (g • v)=(J g).val.val *ᵥ e.equivFun v := by
  classical
  obtain ⟨b,hb⟩ := h.exists_orthonormal_basis (hypForm_isSymm (r:=r) (ε:=ε) h)
    (hypForm_separatingLeft (r:=r) (ε:=ε) h)
  let c := finCongr (finrank_hypIndex_fun (K:=F) (r:=r) (ε:=ε))
  let e := b.reindex c
  have he (i j : Fin n) : B (e i) (e j)=if i=j then 1 else 0 := by
    simp [e,hb,c.symm.injective.eq_iff]
  let a := Matrix.GeneralLinearGroup.toLin' e
  let f : hypSU h r ε →* GL (Fin n) F := a.symm.toMonoidHom.comp
    (Matrix.GeneralLinearGroup.toLin.toMonoidHom.comp (hypSU h r ε).subtype)
  have hbar : h.barEquiv=unitaryInvolution F 2 1 := by
    ext x
    exact ((UnitaryFieldData.barEquiv_apply h x).trans (h.bar_apply x)).trans
      (unitaryInvolution_apply F 2 1 x).symm
  have hf (g : hypSU h r ε) : f g ∈ SUid (unitaryInvolution F 2 1) n := by
    rw [←hbar,←toLin'_mem_sesqSpecialUnitaryGroup_iff h e he]
    change a (a.symm (Matrix.GeneralLinearGroup.toLin g.val)) ∈ sesqSpecialUnitaryGroup B
    rw [MulEquiv.apply_symm_apply]
    exact (toLin_mem_sesqSpecialUnitaryGroup_iff h (hypGram r ε F) g.val).mpr g.property
  let J := f.codRestrict _ hf
  have hJ (g : hypSU h r ε) (v : V) : e.equivFun (g • v)=(J g).val.val *ᵥ e.equivFun v := by
    have hg := equivFun_toLin'_apply e (f g) v
    change e.equivFun (((a (a.symm (Matrix.GeneralLinearGroup.toLin g.val)) :
      LinearMap.GeneralLinearGroup F V) : V→ₗ[F] V) v)=_ at hg
    rw [MulEquiv.apply_symm_apply] at hg
    exact hg
  refine ⟨e,J,?_,?_,he,hJ⟩
  · intro g
    let x := Matrix.GeneralLinearGroup.toLin.symm (a g.val)
    have hx : x∈hypSU h r ε := by
      apply (toLin_mem_sesqSpecialUnitaryGroup_iff h (hypGram r ε F) _).mp
      change Matrix.GeneralLinearGroup.toLin
        (Matrix.GeneralLinearGroup.toLin.symm (a g.val)) ∈ sesqSpecialUnitaryGroup B
      rw [MulEquiv.apply_symm_apply,toLin'_mem_sesqSpecialUnitaryGroup_iff h e he,hbar]
      exact g.property
    refine ⟨⟨x,hx⟩,Subtype.ext ?_⟩
    change a.symm (Matrix.GeneralLinearGroup.toLin
      (Matrix.GeneralLinearGroup.toLin.symm (a g.val)))=g.val
    rw [MulEquiv.apply_symm_apply,MulEquiv.symm_apply_apply]
  · intro z hz
    obtain ⟨c,_,_,hz⟩ := mem_normOneScalars.mp hz
    refine ⟨c,Matrix.mulVec_injective (funext fun y => ?_)⟩
    obtain ⟨v,rfl⟩ := e.equivFun.surjective y
    have hzv : z • v=(c:F)•v := by
      change (z.val.val*ᵥv)=(c:F)•v
      rw [hz,Matrix.GeneralLinearGroup.coe_scalar,Matrix.scalar_apply]
      ext i
      rw [Matrix.mulVec_diagonal]
      rfl
    rw [←hJ,hzv,map_smul,Matrix.smul_mulVec,Matrix.one_mulVec]

private theorem orthonormal_basis_left (e : Basis (Fin n) F V)
    (he : ∀ i j, B (e i) (e j)=if i=j then 1 else 0) (i : Fin n) (v : V) : B (e i) v=e.equivFun v i := by
  classical
  conv_lhs => rw [←e.sum_equivFun v]
  simp only [map_sum,map_smul,smul_eq_mul,he,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true]

private theorem basisPair_nonzero (e : Basis (Fin n) F V)
    (he : ∀ i j, B (e i) (e j)=if i=j then 1 else 0) {i j : Fin n} (hij : i≠j) : e i+e j≠0 := by
  intro hz
  have ht := congrArg (B (e i)) hz
  simp [map_add,he,hij] at ht

private theorem basisPair_isotropic (e : Basis (Fin n) F V)
    (he : ∀ i j, B (e i) (e j)=if i=j then 1 else 0) {i j : Fin n} (hij : i≠j) :
    B (e i+e j) (e i+e j)=0 := by
  let _ : CharP F 2 := h.charP
  have hsum : (1 : F) + 1 = 0 := CharTwo.add_self_eq_zero (1 : F)
  simpa [map_add,LinearMap.add_apply,he,hij,hij.symm] using hsum

/-- The literal isotropic line given by adding two distinct orthonormal vectors. -/
def coordinatePairLine (e : Basis (Fin n) F V)
    (he : ∀ i j, B (e i) (e j)=if i=j then 1 else 0) {i j : Fin n} (hij : i≠j) : X :=
  ⟨F ∙ (e i+e j),span_mem_hypIsotropicLines h
    (basisPair_nonzero h e he hij) (basisPair_isotropic h e he hij)⟩

/-- The transvection on a coordinate-pair line is precisely the
corresponding coordinate swap over the four-field. -/
theorem coordinatePairLine_transvection_matrix (hn : 3≤n) (e : Basis (Fin n) F V)
    (he : ∀ i j, B (e i) (e j)=if i=j then 1 else 0)
    (J : hypSU h r ε→*SUid (unitaryInvolution F 2 1) n)
    (hJ : ∀ g v, e.equivFun (g • v)=(J g).val.val *ᵥ e.equivFun v)
    {i j : Fin n} (hij : i≠j) :
    (J (hypUnitaryLineTransvection h hn (coordinatePairLine h e he hij))).val.val =
      ((Equiv.swap i j)⁻¹).permMatrix F := by
  classical
  let _ : CharP F 2 := h.charP
  let L := coordinatePairLine h e he hij
  let T := hypUnitaryLineTransvection h hn L
  have hT := hypUnitaryLineTransvection_eq h hn L (e i+e j)
    (basisPair_nonzero h e he hij) (basisPair_isotropic h e he hij) rfl
  apply Matrix.mulVec_injective
  funext v
  obtain ⟨x,rfl⟩ := e.equivFun.surjective v
  rw [←hJ T,show T=hypUnitaryVectorTransvection h hn (e i+e j)
    (basisPair_nonzero h e he hij) (basisPair_isotropic h e he hij) from hT,
    hypUnitaryVectorTransvection_action,Matrix.permMatrix_mulVec,Equiv.swap_inv]
  have hp : B (e i+e j) x=e.equivFun x i+e.equivFun x j := by
    rw [LinearMap.map_add₂,orthonormal_basis_left h e he i,orthonormal_basis_left h e he j]
  have hc (l k : Fin n) : e.equivFun (e l) k=if k=l then 1 else 0 := by
    simp [Basis.equivFun_apply,Finsupp.single_apply,eq_comm]
  funext k
  rw [hp]
  simp only [map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,hc,Function.comp_apply]
  by_cases hki : k=i
  · subst k
    simp only [ite_true,if_neg hij,add_zero,mul_one,Equiv.swap_apply_left]
    rw [←add_assoc,CharTwo.add_self_eq_zero,zero_add]
  · by_cases hkj : k=j
    · subst k
      simp only [if_neg hij.symm,ite_true,zero_add,mul_one,Equiv.swap_apply_right]
      rw [add_left_comm,CharTwo.add_self_eq_zero,add_zero]
    · simp [hki,hkj,Equiv.swap_apply_of_ne_of_ne]

/-- Coordinate-pair lines have the direct orthogonality test on their
four coordinate indices. -/
theorem coordinatePairLine_orth_iff (e : Basis (Fin n) F V)
    (he : ∀ i j, B (e i) (e j)=if i=j then 1 else 0) {i j k l : Fin n}
    (hij : i≠j) (hkl : k≠l) :
    LineOrth h (coordinatePairLine h e he hij) (coordinatePairLine h e he hkl) ↔
      ((if i=k then 1 else 0)+(if i=l then 1 else 0)+
       ((if j=k then 1 else 0)+(if j=l then 1 else 0)):F)=0 := by
  change SubOrtho B (F ∙ (e i+e j)) (F ∙ (e k+e l)) ↔ _
  refine (orth_span_iff (e i+e j) (e k+e l)).trans ?_
  simp only [map_add,LinearMap.add_apply,he]
  constructor <;> intro hzero <;> linear_combination hzero

end
end AdditiveDichotomyRebuild.NativeCyclicChargeNormalizer
