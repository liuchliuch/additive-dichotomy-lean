import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSUExtraspecial
import CFSG.LocalAnalysis.ComponentInitial.UnitaryHigherPrimeFormTransport

/-! The unique transvection on an isotropic line in the actual unitary
model over four elements. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open Matrix Module CFSG.LinearGroups
open CFSG.ClassicalGroups.UnitaryFlag CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.UnitaryHigher
open CFSG.LocalAnalysis.GorensteinLyons CFSG.LocalAnalysis.GorensteinLyons.FourUnitary
open CFSG.LocalAnalysis.GorensteinLyons.FourUnitary.AxisFlag
open scoped MatrixGroups Pointwise
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {K : Type} [Field K] {r ε : ℕ}
variable (h : UnitaryFieldData 2 1 K)

private theorem hypUnitary_transvection_mem {v : HypIndex r ε → K}
    (hn : 3 ≤ 2*r+ε) (hv0 : v ≠ 0) (hv : hypForm h r ε v v = 0) :
    Matrix.GeneralLinearGroup.toLin.symm (hermTransvectionGL (hypForm h r ε) hv 1) ∈
      hypSU h r ε := by
  have hd : 3 ≤ finrank K (HypIndex r ε → K) := by
    simp only [Module.finrank_fintype_fun_eq_card,Fintype.card_sum,Fintype.card_fin]
    omega
  obtain ⟨-, _, _, _, _, _, _, _, _, _, hmem, -⟩ :=
    four_element_unitary_axis_flag_kernel_and_regular_orbit h
      (hypForm_isSymm h) (hypForm_separatingLeft h) hd hv0 hv
  apply (toLin_mem_sesqSpecialUnitaryGroup_iff h (hypGram r ε K) _).mp
  rw [MulEquiv.apply_symm_apply]
  exact hmem (transvectionGL_mem_axisKernel (hypForm_isSymm h) hv)

def hypUnitaryVectorTransvection (hn : 3 ≤ 2*r+ε)
    (v : HypIndex r ε → K) (hv0 : v ≠ 0) (hv : hypForm h r ε v v = 0) : hypSU h r ε :=
  ⟨_, hypUnitary_transvection_mem h hn hv0 hv⟩

theorem hypUnitaryVectorTransvection_action (hn : 3 ≤ 2*r+ε)
    (v : HypIndex r ε → K) (hv0 : v ≠ 0) (hv : hypForm h r ε v v = 0)
    (x : HypIndex r ε → K) :
    hypUnitaryVectorTransvection h hn v hv0 hv • x = x + hypForm h r ε v x • v := by
  change mulVecLin (((hypUnitaryVectorTransvection h hn v hv0 hv).val :
    GL (HypIndex r ε) K) : Matrix (HypIndex r ε) (HypIndex r ε) K) x = _
  rw [← Matrix.GeneralLinearGroup.coe_toLin]
  change ((Matrix.GeneralLinearGroup.toLin
    (Matrix.GeneralLinearGroup.toLin.symm (hermTransvectionGL (hypForm h r ε) hv 1)) :
      LinearMap.GeneralLinearGroup K (HypIndex r ε → K)) : Module.End K (HypIndex r ε → K)) x = _
  rw [MulEquiv.apply_symm_apply,coe_hermTransvectionGL,transvection_one_apply]

theorem hypUnitaryVectorTransvection_order (hn : 3 ≤ 2*r+ε)
    (v : HypIndex r ε → K) (hv0 : v ≠ 0) (hv : hypForm h r ε v v = 0) :
    orderOf (hypUnitaryVectorTransvection h hn v hv0 hv) = 2 := by
  rw [Subgroup.orderOf_mk]
  change orderOf (Matrix.GeneralLinearGroup.toLin.symm
    (hermTransvectionGL (hypForm h r ε) hv 1)) = _
  rw [MulEquiv.orderOf_eq]
  exact orderOf_transvectionGL (hypForm_separatingLeft h) hv0 hv

theorem hypUnitary_eq_of_action {g u : hypSU h r ε}
    (he : ∀ x : HypIndex r ε → K, g • x = u • x) : g = u := by
  apply Subtype.ext
  apply Matrix.GeneralLinearGroup.toLin.injective
  apply Units.ext
  exact LinearMap.ext he

theorem hypUnitaryVectorTransvection_eq_of_span (hn : 3 ≤ 2*r+ε)
    {v w : HypIndex r ε → K} (hv0 : v ≠ 0) (hv : hypForm h r ε v v = 0)
    (hw0 : w ≠ 0) (hw : hypForm h r ε w w = 0)
    (hspan : K ∙ v = K ∙ w) :
    hypUnitaryVectorTransvection h hn v hv0 hv = hypUnitaryVectorTransvection h hn w hw0 hw := by
  have hmem : v ∈ K ∙ w := hspan ▸ Submodule.mem_span_singleton_self v
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hmem
  have hc : c ≠ 0 := by intro hz; simp [hz] at hv0
  apply hypUnitary_eq_of_action h
  intro x
  rw [hypUnitaryVectorTransvection_action,hypUnitaryVectorTransvection_action,
    LinearMap.map_smulₛₗ,LinearMap.smul_apply,smul_smul]
  change x + ((h.bar c * hypForm h r ε w x) * c) • w = _
  rw [mul_right_comm,bar_mul_self h hc,one_mul]

def hypUnitaryLineTransvection (hn : 3 ≤ 2*r+ε) (L : hypIsotropicLines h r ε) : hypSU h r ε :=
  let hL := exists_eq_span_of_mem_hypIsotropicLines h L.property
  hypUnitaryVectorTransvection h hn (Classical.choose hL)
    (Classical.choose_spec hL).1 (Classical.choose_spec hL).2.1

theorem hypUnitaryLineTransvection_eq (hn : 3 ≤ 2*r+ε) (L : hypIsotropicLines h r ε)
    (v : HypIndex r ε → K) (hv0 : v ≠ 0) (hv : hypForm h r ε v v = 0)
    (hspan : (L : Submodule K (HypIndex r ε → K)) = K ∙ v) :
    hypUnitaryLineTransvection h hn L = hypUnitaryVectorTransvection h hn v hv0 hv := by
  unfold hypUnitaryLineTransvection
  exact hypUnitaryVectorTransvection_eq_of_span h hn _ _ hv0 hv
    ((Classical.choose_spec (exists_eq_span_of_mem_hypIsotropicLines h L.property)).2.2.symm.trans hspan)

theorem hypUnitaryLineTransvection_order (hn : 3 ≤ 2*r+ε) (L : hypIsotropicLines h r ε) :
    orderOf (hypUnitaryLineTransvection h hn L) = 2 := by
  unfold hypUnitaryLineTransvection
  exact hypUnitaryVectorTransvection_order h hn _ _ _

def hypProjectiveLineTransvection (hn : 3 ≤ 2*r+ε) (L : hypIsotropicLines h r ε) :
    hypPSU h r ε := hypProj h r ε (hypUnitaryLineTransvection h hn L)

theorem hypProjectiveLineTransvection_sq (hn : 3 ≤ 2*r+ε) (L : hypIsotropicLines h r ε) :
    (hypProjectiveLineTransvection h hn L)^2 = 1 := by
  have hs : (hypUnitaryLineTransvection h hn L)^2 = 1 := by
    simpa only [hypUnitaryLineTransvection_order h hn L] using
      pow_orderOf_eq_one (hypUnitaryLineTransvection h hn L)
  rw [hypProjectiveLineTransvection,← map_pow,hs,map_one]

theorem hypProjectiveLineTransvection_ne_one (hn : 3 ≤ 2*r+ε) (L : hypIsotropicLines h r ε) :
    hypProjectiveLineTransvection h hn L ≠ 1 := by
  intro hz
  have hm : hypUnitaryLineTransvection h hn L ∈ (hypProj h r ε).ker := hz
  have ho := orderOf_dvd_natCard (⟨_,hm⟩ : (hypProj h r ε).ker)
  rw [Subgroup.orderOf_mk,hypUnitaryLineTransvection_order,ker_hypProj,card_hypScalars h (by omega)] at ho
  exact not_dvd_gcd_pow_add_one h _ ho

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
