import AdditiveDichotomyRebuild.NativePauliRankThreeCoreReductionPrimitive
import Mathlib.LinearAlgebra.Projection
import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis

/-! Complementary maximal singular subspaces of odd dimension do not
admit a third common singular complement. -/
namespace AdditiveDichotomyRebuild.NativePauliRankThreeCore

open Module QuadraticMap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]

omit [FiniteDimensional (ZMod 2) V] in
private theorem coe_zero_of_mem_disjoint {U W : Submodule (ZMod 2) V}
    (h : Disjoint U W) {v : V} (hvU : v ∈ U) (hvW : v ∈ W) : v = 0 := by
  have hm : v ∈ U ⊓ W := ⟨hvU,hvW⟩
  rwa [h.eq_bot,Submodule.mem_bot] at hm

omit [FiniteDimensional (ZMod 2) V] in
private theorem polar_zero_of_totally_singular (A : QuadraticForm (ZMod 2) V)
    {W : Submodule (ZMod 2) V} (hW : ∀ x ∈ W, A x = 0) (x y : W) :
    polarBilin A x.val y.val = 0 := by
  rw [polarBilin_apply_apply,polar,hW _ (W.add_mem x.property y.property),
    hW _ x.property,hW _ y.property]
  simp

omit [FiniteDimensional (ZMod 2) V] in
private theorem proj_snd_surjective_of_compl_left {P W U : Submodule (ZMod 2) V}
    (hPW : IsCompl P W) (hUP : IsCompl U P) :
    Function.Surjective (fun u : U => ((P.prodEquivOfIsCompl W hPW).symm u.val).2) := by
  let e := (P.prodEquivOfIsCompl W hPW).symm
  intro y
  have hy : y.val ∈ U ⊔ P := hUP.sup_eq_top.symm ▸ Submodule.mem_top
  obtain ⟨x,hx,z,hz,hxz⟩ := Submodule.mem_sup.mp hy
  refine ⟨⟨x,hx⟩,?_⟩
  change (e x).2 = y
  have hsum := congrArg e hxz
  rw [map_add] at hsum
  have huz : e z = (⟨z,hz⟩,0) := P.prodEquivOfIsCompl_symm_apply_left W hPW ⟨z,hz⟩
  have huy : e y.val = (0,y) := P.prodEquivOfIsCompl_symm_apply_right W hPW y
  have hh := (congrArg Prod.snd hsum).trans (congrArg Prod.snd huy)
  simpa [huz] using hh

/-- A third singular subspace complementary to each of two complementary
singular subspaces induces a nondegenerate alternating form on itself.
Consequently the third subspace has even dimension. -/
theorem even_finrank_of_three_pairwise_complementary_singular
    (A : QuadraticForm (ZMod 2) V) (hA : (polarBilin A).Nondegenerate)
    {P W U : Submodule (ZMod 2) V}
    (hPW : IsCompl P W) (hUP : IsCompl U P) (hUW : IsCompl U W)
    (hP : ∀ x ∈ P, A x = 0) (hW : ∀ x ∈ W, A x = 0)
    (hU : ∀ x ∈ U, A x = 0) : Even (finrank (ZMod 2) U) := by
  let e := (P.prodEquivOfIsCompl W hPW).symm
  let f : U →ₗ[ZMod 2] P := (LinearMap.fst _ _ _).comp (e.toLinearMap.comp U.subtype)
  let g : U →ₗ[ZMod 2] W := (LinearMap.snd _ _ _).comp (e.toLinearMap.comp U.subtype)
  let b : LinearMap.BilinForm (ZMod 2) U :=
    (polarBilin A).compl₁₂ (P.subtype.comp f) (W.subtype.comp g)
  have hsum (x : U) : (f x).val + (g x).val = x.val := e.symm_apply_apply x.val
  have hbAlt : b.IsAlt := by
    intro x
    change polarBilin A (f x).val (g x).val = 0
    rw [polarBilin_apply_apply,polar,hsum,hU _ x.property,
      hP _ (f x).property,hW _ (g x).property]
    simp
  have hg : Function.Surjective g := proj_snd_surjective_of_compl_left hPW hUP
  have hLeft (x : U) (hx : ∀ y, b x y = 0) : x = 0 := by
    have hfW (v : W) : polarBilin A (f x).val v.val = 0 := by
      obtain ⟨y,rfl⟩ := hg v
      exact hx y
    have hfP (v : P) : polarBilin A (f x).val v.val = 0 :=
      polar_zero_of_totally_singular A hP (f x) v
    have hfV (v : V) : polarBilin A (f x).val v = 0 := by
      have hv : v ∈ P ⊔ W := hPW.sup_eq_top.symm ▸ Submodule.mem_top
      obtain ⟨p,hp,w,hw,rfl⟩ := Submodule.mem_sup.mp hv
      rw [map_add,hfP (⟨p,hp⟩ : P),hfW (⟨w,hw⟩ : W),add_zero]
    have hf0 : f x = 0 := Subtype.ext (hA.1 _ hfV)
    have hxW : x.val ∈ W := by
      rw [← hsum x,hf0]
      simp
    exact Subtype.ext (coe_zero_of_mem_disjoint hUW.disjoint x.property hxW)
  have hbND : b.Nondegenerate := ⟨hLeft,fun x hx => hLeft x fun y => by
    rw [← hbAlt.neg_eq,hx,neg_zero]⟩
  exact LinearMap.BilinForm.IsAlt.even_finrank hbAlt hbND

/-- The union of two complementary singular half-spaces in dimension
at least four omits an actual nonzero singular vector. -/
theorem exists_singular_outside_two_singular_blocks
    (A : QuadraticForm (ZMod 2) V) {P W : Submodule (ZMod 2) V}
    (hPW : IsCompl P W) (hP : ∀ x ∈ P, A x = 0) (hW : ∀ x ∈ W, A x = 0)
    (hp : 0 < finrank (ZMod 2) P) (hw : 2 ≤ finrank (ZMod 2) W) :
    ∃ x : V, x ≠ 0 ∧ A x = 0 ∧ x ∉ P ∧ x ∉ W := by
  obtain ⟨p,hp'⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hp
  let f : W →ₗ[ZMod 2] ZMod 2 := (polarBilin A p.val).comp W.subtype
  have hdim := f.finrank_range_add_finrank_ker
  have hle : finrank (ZMod 2) f.range ≤ 1 := by simpa using Submodule.finrank_le f.range
  have hker : 0 < finrank (ZMod 2) f.ker := by omega
  obtain ⟨w,hw'⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hker
  have hp0 : p.val ≠ 0 := fun h => hp' (Subtype.ext h)
  have hw0 : w.val.val ≠ 0 := fun h => hw' (Subtype.ext (Subtype.ext h))
  have hpw : polarBilin A p.val w.val.val = 0 := w.property
  let x : V := p.val + w.val.val
  have hxP : x ∉ P := by
    intro hx
    have hwP : w.val.val ∈ P := (Submodule.add_mem_iff_right P p.property).mp hx
    exact hw0 (coe_zero_of_mem_disjoint hPW.disjoint hwP w.val.property)
  have hxW : x ∉ W := by
    intro hx
    have hpW : p.val ∈ W := (Submodule.add_mem_iff_left W w.val.property).mp hx
    exact hp0 (coe_zero_of_mem_disjoint hPW.disjoint p.property hpW)
  refine ⟨x,fun h => hxP (h ▸ P.zero_mem),?_,hxP,hxW⟩
  rw [polarBilin_apply_apply,polar,hP _ p.property,hW _ w.val.property,
    sub_zero,sub_zero] at hpw
  exact hpw

end
end AdditiveDichotomyRebuild.NativePauliRankThreeCore
