import AdditiveDichotomyRebuild.NativeFiniteFourthMomentExtraspecialInvolutionSpace
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Determinant

/-! A determinant-one involution with both signs has trace strictly
between the two scalar endpoint traces and congruent to its degree
modulo four. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open Module
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

private theorem involution_two_eigenspaces_isCompl (D : Module.End ℂ V) (hD : D^2=1) :
    IsCompl (D.eigenspace 1) (D.eigenspace (-1)) := by
  have hD' (x : V) : D (D x)=x := by
    simpa only [pow_two,Module.End.mul_apply,Module.End.one_apply]
      using LinearMap.congr_fun hD x
  refine ⟨?_,?_⟩
  · rw [disjoint_iff_inf_le]
    rintro x ⟨hp,hm⟩
    have hp' : D x=x := by
      simpa only [one_smul] using Module.End.mem_eigenspace_iff.mp hp
    have hm' : D x = -x := by
      simpa only [neg_one_smul] using Module.End.mem_eigenspace_iff.mp hm
    rw [Submodule.mem_bot]
    have hx : (2:ℂ) • x=0 := by
      calc
        (2:ℂ) • x = x+x := two_smul ℂ x
        _ = D x+x := congrArg (fun y => y+x) hp'.symm
        _ = 0 := by rw [hm',neg_add_cancel]
    exact (smul_eq_zero.mp hx).resolve_left (by norm_num)
  · rw [codisjoint_iff_le_sup]
    intro x _
    apply Submodule.mem_sup.mpr
    refine ⟨(1/2:ℂ) • (x+D x),?_,(1/2:ℂ) • (x-D x),?_,?_⟩
    · apply Module.End.mem_eigenspace_iff.mpr
      rw [map_smul,map_add,hD']
      module
    · apply Module.End.mem_eigenspace_iff.mpr
      rw [map_smul,map_sub,hD']
      module
    · module

/-- The intrinsic determinant of an involution records the negative
eigenspace rank. -/
theorem det_involution_eq_neg_one_pow (D : Module.End ℂ V) (hD : D^2=1) :
    D.det = (-1:ℂ)^(finrank ℂ (D.eigenspace (-1))) := by
  let P := D.eigenspace 1
  let Q := D.eigenspace (-1)
  let e := Submodule.prodEquivOfIsCompl P Q (involution_two_eigenspaces_isCompl D hD)
  have hC : e.symm.toLinearMap ∘ₗ D ∘ₗ e.toLinearMap =
      LinearMap.prodMap (1:Module.End ℂ P) ((-1:ℂ) • (1:Module.End ℂ Q)) := by
    apply LinearMap.ext
    intro x
    apply e.injective
    have hp := Module.End.mem_eigenspace_iff.mp x.1.property
    have hq := Module.End.mem_eigenspace_iff.mp x.2.property
    change e (e.symm (D (e x))) = _
    rw [e.apply_symm_apply]
    change D (x.1.val+x.2.val) = x.1.val+(-1:ℂ) • x.2.val
    rw [map_add,hp,hq,one_smul]
  have hdet := congrArg LinearMap.det hC
  have hConjDet : LinearMap.det (e.symm.toLinearMap ∘ₗ D ∘ₗ e.toLinearMap)=D.det := by
    simpa only [LinearEquiv.symm_symm] using LinearMap.det_conj D e.symm
  have hDetP : LinearMap.det (1 : Module.End ℂ P)=1 := LinearMap.det.map_one
  have hDetQ : LinearMap.det (1 : Module.End ℂ Q)=1 := LinearMap.det.map_one
  rw [hConjDet,LinearMap.det_prodMap,hDetP,LinearMap.det_smul,
    hDetQ,mul_one,one_mul] at hdet
  exact hdet

/-- Integral trace and modulo-four deficit for a non-scalar
determinant-one involution. -/
theorem det_one_involution_integral_trace (D : Module.End ℂ V) (hD : D^2=1)
    (hdet : D.det=1) (hp : D ≠ 1) (hm : D ≠ -1) :
    ∃ t : ℤ, LinearMap.trace ℂ V D=(t:ℂ) ∧
      0 < (finrank ℂ V:ℤ)-t ∧ (finrank ℂ V:ℤ)-t < 2*(finrank ℂ V:ℤ) ∧
      (4:ℤ) ∣ (finrank ℂ V:ℤ)-t := by
  let P := D.eigenspace 1
  let Q := D.eigenspace (-1)
  let e := Submodule.prodEquivOfIsCompl P Q (involution_two_eigenspaces_isCompl D hD)
  have hd : finrank ℂ P + finrank ℂ Q=finrank ℂ V := by
    have h := e.finrank_eq
    rwa [Module.finrank_prod] at h
  have hQpos : 0 < finrank ℂ Q := by
    by_contra! h
    have hQ : Q=⊥ := Submodule.finrank_eq_zero.mp (by omega)
    apply hp
    apply LinearMap.ext
    intro x
    let y := e.symm x
    have hy : x=y.1.val+y.2.val := (e.apply_symm_apply x).symm
    have hyQ : y.2.val=0 := by
      exact (Submodule.mem_bot ℂ).mp (hQ.le y.2.property)
    have hyP := Module.End.mem_eigenspace_iff.mp y.1.property
    rw [hy,hyQ,add_zero,hyP,one_smul,Module.End.one_apply]
  have hPpos : 0 < finrank ℂ P := by
    by_contra! h
    have hP : P=⊥ := Submodule.finrank_eq_zero.mp (by omega)
    apply hm
    apply LinearMap.ext
    intro x
    let y := e.symm x
    have hy : x=y.1.val+y.2.val := (e.apply_symm_apply x).symm
    have hyP : y.1.val=0 := by
      exact (Submodule.mem_bot ℂ).mp (hP.le y.1.property)
    have hyQ := Module.End.mem_eigenspace_iff.mp y.2.property
    rw [hy,hyP,zero_add,hyQ,LinearMap.neg_apply,Module.End.one_apply,neg_one_smul]
  have hE : Even (finrank ℂ Q) :=
    (neg_one_pow_eq_one_iff_even (by norm_num : (-1:ℂ) ≠ 1)).mp
      ((det_involution_eq_neg_one_pow D hD).symm.trans hdet)
  let t : ℤ := (finrank ℂ V:ℤ)-2*(finrank ℂ Q:ℤ)
  refine ⟨t,?_,?_,?_,?_⟩
  · simpa only [t,Int.cast_sub,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat]
      using trace_sub_twice_finrank_negative hD
  · dsimp only [t]
    omega
  · dsimp only [t]
    omega
  · obtain ⟨k,hk⟩ := hE
    exact ⟨(k:ℤ),by dsimp only [t]; omega⟩

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
