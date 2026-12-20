import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSUOddHigherLineRoots
import CFSG.LinearAlgebra.LinearGroups.UnitaryBasics

/-! The actual projective root subgroup in the unitary line model. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple.PSUOddHigher

open Matrix Module CFSG.LinearGroups
open CFSG.ClassicalGroups.UnitaryFlag CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.UnitaryHigher
open scoped Matrix Pointwise
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

variable {p f r ε : ℕ} {F : Type} [Field F] (h : UnitaryFieldData p f F)
local notation "I" => hypIsotropicLines h r ε
local notation "V" => (HypIndex r ε → F)
local notation "B" => hypForm h r ε

/-- The actual special-unitary transvection with trace-zero parameter. -/
def hypUnitaryRoot {v : V} (hv : B v v=0) (c : h.traceZero) : hypSU h r ε :=
  ⟨Matrix.GeneralLinearGroup.toLin.symm (hermTransvectionGL B hv c.val), by
    apply (toLin_mem_sesqSpecialUnitaryGroup_iff h (hypGram r ε F) _).mp
    rw [MulEquiv.apply_symm_apply]
    exact (hermitian_unitary_transvection h (hypForm_isSymm h) hv).2.1 c.val c.property⟩

theorem hypUnitaryRoot_action {v : V} (hv : B v v=0) (c : h.traceZero) (x : V) :
    hypUnitaryRoot h hv c • x = x+((c:F)*B v x) • v := by
  change mulVecLin ((hypUnitaryRoot h hv c).val.val) x=_
  rw [← Matrix.GeneralLinearGroup.coe_toLin]
  change ((Matrix.GeneralLinearGroup.toLin
    (Matrix.GeneralLinearGroup.toLin.symm (hermTransvectionGL B hv c.val)) :
      LinearMap.GeneralLinearGroup F V) : Module.End F V) x=_
  rw [MulEquiv.apply_symm_apply,coe_hermTransvectionGL,hermTransvection_apply]

theorem hypSU_eq_of_vector_action {g u : hypSU h r ε}
    (he : ∀ x : V, g • x = u • x) : g=u := by
  apply Subtype.ext
  apply Matrix.GeneralLinearGroup.toLin.injective
  apply Units.ext
  exact LinearMap.ext he

theorem hypUnitaryRoot_zero {v : V} (hv : B v v=0) :
    hypUnitaryRoot h hv 0=1 := by
  apply hypSU_eq_of_vector_action h
  intro x
  rw [hypUnitaryRoot_action]
  simp

theorem hypUnitaryRoot_mul {v : V} (hv : B v v=0) (c d : h.traceZero) :
    hypUnitaryRoot h hv c*hypUnitaryRoot h hv d=hypUnitaryRoot h hv (c+d) := by
  apply Subtype.ext
  apply Matrix.GeneralLinearGroup.toLin.injective
  change Matrix.GeneralLinearGroup.toLin (_*_) = Matrix.GeneralLinearGroup.toLin _
  simp only [map_mul,hypUnitaryRoot,Subgroup.coe_mk,MulEquiv.apply_symm_apply]
  exact hermTransvectionGL_mul B hv c.val d.val

def hypUnitaryRootHom {v : V} (hv : B v v=0) :
    Multiplicative h.traceZero →* hypSU h r ε where
  toFun c := hypUnitaryRoot h hv c.toAdd
  map_one' := hypUnitaryRoot_zero h hv
  map_mul' c d := (hypUnitaryRoot_mul h hv c.toAdd d.toAdd).symm

theorem norm_smul_traceZero (a : F) (c : h.traceZero) :
    h.norm a*(c:F) ∈ h.traceZero := by
  have hc := (h.mem_traceZero).mp c.property
  apply (h.mem_traceZero).mpr
  rw [UnitaryFieldData.trace,map_mul,(h.mem_fixedField).mp (h.norm_mem_fixedField a),← mul_add]
  exact mul_eq_zero_of_right _ hc

theorem hypUnitaryRoot_scale {v : V} (hv : B v v=0) (a : F) (c : h.traceZero) :
    hypUnitaryRoot h (v := a • v) (by simp [hv]) c =
      hypUnitaryRoot h hv ⟨h.norm a*(c:F),norm_smul_traceZero h a c⟩ := by
  apply hypSU_eq_of_vector_action h
  intro x
  rw [hypUnitaryRoot_action,hypUnitaryRoot_action,LinearMap.map_smulₛₗ,LinearMap.smul_apply,
    smul_eq_mul,smul_smul]
  congr 2
  dsimp [UnitaryFieldData.norm]
  ring

theorem hypUnitaryRoot_conjugation {v : V} (hv : B v v=0) (g : hypSU h r ε) (c : h.traceZero) :
    g*hypUnitaryRoot h hv c*g⁻¹ =
      hypUnitaryRoot h (v := g • v) (by rw [hypForm_smul_smul,hv]) c := by
  apply hypSU_eq_of_vector_action h
  intro x
  rw [mul_smul,mul_smul,hypUnitaryRoot_action,hypUnitaryRoot_action]
  have hf := hypForm_smul_smul h g v (g⁻¹ • x)
  rw [smul_inv_smul] at hf
  change g.val.val *ᵥ (g⁻¹ • x+((c:F)*B v (g⁻¹ • x)) • v) = _
  rw [Matrix.mulVec_add,Matrix.mulVec_smul,hf]
  change g • (g⁻¹ • x)+((c:F)*B v (g⁻¹ • x)) • (g • v)=_
  rw [smul_inv_smul]

theorem hypProjectiveUnitaryRoot_ne_one {v : V} (hv₀ : v≠0) (hv : B v v=0)
    (c : h.traceZero) (hc : (c:F)≠0) :
    hypProj h r ε (hypUnitaryRoot h hv c)≠1 := by
  intro he
  obtain ⟨a,ha,hdet,hscalar⟩ := (QuotientGroup.eq_one_iff _).mp he
  have hs (x : V) : hypUnitaryRoot h hv c • x = a • x := by
    change (hypUnitaryRoot h hv c).val.val *ᵥ x=_
    rw [hscalar,Matrix.GeneralLinearGroup.coe_scalar]
    exact Matrix.diagonal_const_mulVec (a : F) x
  have ha₁ : a=1 := by
    apply Units.ext
    change (a : F) = 1
    apply smul_left_injective F hv₀
    change a • v = (1 : F) • v
    rw [← hs,hypUnitaryRoot_action,hv,mul_zero,zero_smul,add_zero,one_smul]
  obtain ⟨x,hx⟩ : ∃ x : V, B v x≠0 := by
    by_contra! hzero
    exact hv₀ ((hypForm_separatingLeft h) v hzero)
  have hh := hs x
  rw [ha₁,one_smul,hypUnitaryRoot_action] at hh
  exact (mul_ne_zero hc hx) ((smul_eq_zero.mp ((add_eq_left.mp hh))).resolve_right hv₀)

/-- The geometric root set is the range of its explicit ordinary root group. -/
theorem range_hypProjectiveUnitaryRoot {L : I} {v : V}
    (hv₀ : v≠0) (hv : B v v=0) (hL : (L : Submodule F V)=F ∙ v) :
    Set.range (fun c : h.traceZero => hypProj h r ε (hypUnitaryRoot h hv c)) =
      lineRootElements h L := by
  apply Set.Subset.antisymm
  · rintro _ ⟨c,rfl⟩
    exact ⟨hypUnitaryRoot h hv c,v,c.val,hv₀,hL,c.property,hypUnitaryRoot_action h hv c,rfl⟩
  · rintro _ ⟨g,w,c,hw₀,hW,hc,hg,rfl⟩
    have hw : w∈F ∙ v := (hW.symm.trans hL) ▸ Submodule.mem_span_singleton_self w
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hw
    have hEq : g=hypUnitaryRoot h (v := a • v) (by simp [hv]) ⟨c,hc⟩ := by
      apply hypSU_eq_of_vector_action h
      intro x
      rw [hg,hypUnitaryRoot_action]
    rw [hEq,hypUnitaryRoot_scale h hv a ⟨c,hc⟩]
    exact ⟨_,rfl⟩

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple.PSUOddHigher
