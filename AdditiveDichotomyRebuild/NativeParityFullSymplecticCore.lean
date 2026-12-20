import AdditiveDichotomyRebuild.NativeParitySubdirectUnitary
import CFSG.Fischer.Classification.Recognition.SymOOrth

/-! The natural full binary symplectic quotient supplies both
irreducibility and an actual nonabelian simple core. -/
namespace AdditiveDichotomyRebuild.NativeParitySubdirect

open NativeBinaryGLCocycle NativeParitySymplecticRefinements
open CFSG.ClassicalGroups.Alternating CFSG.LocalAnalysis.ComponentInitial
open CFSG.HardMathSupport.Timmesfeld.OrthogonalGeneration (zero_or_one_zmod)
open Representation QuadraticMap

noncomputable section
set_option backward.isDefEq.respectTransparency false

private abbrev symplecticPairing (d : ℕ) := polarBilin (hyperbolicForm d)

private def fullTransvection {d : ℕ} (x : HyperbolicSpace d) : hyperbolicSymplectic d :=
  ⟨(symplecticTransvection (symplecticPairing d) (polar_hyperbolicForm_alternating d) x 1).toLinearEquiv,
    fun a b => by
      simp only [← polarBilin_apply_apply]
      exact mem_bilinIsometryGroup.mp (symplecticTransvection_mem_bilinIsometryGroup
        (polar_hyperbolicForm_alternating d) x 1) a b⟩

private theorem fullTransvection_apply {d : ℕ} (x y : HyperbolicSpace d) :
    (fullTransvection x).val y = y + symplecticPairing d y x • x := by
  change ((symplecticTransvection (symplecticPairing d) (polar_hyperbolicForm_alternating d) x 1 :
    HyperbolicSpace d →ₗ[ZMod 2] HyperbolicSpace d) y) = _
  simp only [symplecticTransvection_apply,one_mul]

theorem labelRepresentation_fullSymplectic_irreducible (d : ℕ) (hd : 0 < d) :
    IsIrreducible (labelRepresentation (hyperbolicSymplectic d)) := by
  classical
  let i : Fin d := ⟨0,hd⟩
  let x : HyperbolicSpace d := (Pi.single i 1,0)
  have hx : x ≠ 0 := by
    intro he
    have h := congrArg (fun y : HyperbolicSpace d => y.1 i) he
    simp [x] at h
  have hne : (⊥ : Subrepresentation (labelRepresentation (hyperbolicSymplectic d))) ≠ ⊤ := by
    intro h
    have hxt : x ∈ (⊤ : Subrepresentation (labelRepresentation (hyperbolicSymplectic d))) := trivial
    exact hx (show x ∈ (⊥ : Subrepresentation (labelRepresentation (hyperbolicSymplectic d))) from h.symm ▸ hxt)
  refine { exists_pair_ne := ⟨⊥,⊤,hne⟩, eq_bot_or_eq_top := ?_ }
  intro W
  by_cases hW : W = ⊥
  · exact Or.inl hW
  right
  apply top_unique
  obtain ⟨w,hw,hwne⟩ : ∃ w, w ∈ W ∧ w ≠ 0 := by
    by_contra! h
    exact hW (le_bot_iff.mp (fun x hx => h x hx))
  have h1 (x : HyperbolicSpace d) (hx : symplecticPairing d w x = 1) : x ∈ W := by
    have ht := W.apply_mem_toSubmodule (fullTransvection x) hw
    change (fullTransvection x).val w ∈ W at ht
    rw [fullTransvection_apply,hx,one_smul] at ht
    change x ∈ W.toSubmodule
    simpa only [add_comm w x,add_sub_cancel_right] using W.toSubmodule.sub_mem ht hw
  obtain ⟨v,hv⟩ : ∃ v, symplecticPairing d w v = 1 := by
    by_contra! h
    exact hwne ((polar_hyperbolicForm_nondegenerate d).1 w (fun v =>
      (zero_or_one_zmod _).resolve_right (h v)))
  intro x _
  rcases zero_or_one_zmod (symplecticPairing d w x) with h | h
  · have hvx : symplecticPairing d w (v+x) = 1 := by rw [map_add,hv,h,add_zero]
    change x ∈ W.toSubmodule
    simpa only [add_sub_cancel_left] using W.toSubmodule.sub_mem (h1 _ hvx) (h1 v hv)
  · exact h1 x h

theorem fullSymplectic_simple (d : ℕ) (hd : 3 ≤ d) :
    IsSimpleGroup (hyperbolicSymplectic d) := by
  let B := symplecticPairing d
  have hr : Module.finrank (ZMod 2) (HyperbolicSpace d) = 2*d := by
    rw [Module.finrank_prod]
    simp [BinarySpace,two_mul]
  have hs := CFSG.Fischer.Classification.Recognition.SymO.isSimpleGroup_isometryGroup B
    (polar_hyperbolicForm_alternating d) (polar_hyperbolicForm_nondegenerate d) hr hd
  exact hs

theorem fullSymplectic_noncommutative {d : ℕ} (hd : 0 < d) :
    ¬ IsMulCommutative (hyperbolicSymplectic d) := by
  classical
  let B := symplecticPairing d
  let i : Fin d := ⟨0,hd⟩
  let x : HyperbolicSpace d := (Pi.single i 1,0)
  have hx : x ≠ 0 := by
    intro he
    have h := congrArg (fun y : HyperbolicSpace d => y.1 i) he
    simp [x] at h
  obtain ⟨y,hy⟩ : ∃ y, B x y = 1 := by
    by_contra! h
    exact hx ((polar_hyperbolicForm_nondegenerate d).1 x (fun y =>
      (zero_or_one_zmod _).resolve_right (h y)))
  have hAlt : B.IsAlt := polar_hyperbolicForm_alternating d
  have hy' : B y x = 1 :=
    (FiniteBinarySymplecticBasis.symmetric_of_alternating B hAlt x y).symm.trans hy
  intro hc
  have hh := congrArg (fun q : hyperbolicSymplectic d => q.val x)
    ((isMulCommutative_iff.mp hc) (fullTransvection x) (fullTransvection y))
  change (fullTransvection x).val ((fullTransvection y).val x) =
    (fullTransvection y).val ((fullTransvection x).val x) at hh
  have hxx : B x x = 0 := hAlt.self_eq_zero x
  have hxyx : B (x+y) x = 1 := by
    rw [map_add,LinearMap.add_apply,hxx,hy',zero_add]
  have hTy : (fullTransvection y).val x = x+y := by
    rw [fullTransvection_apply,show symplecticPairing d x y = 1 from hy,one_smul]
  have hTx : (fullTransvection x).val x = x := by
    rw [fullTransvection_apply,show symplecticPairing d x x = 0 from hxx,zero_smul,add_zero]
  rw [hTy,hTx,fullTransvection_apply x,show symplecticPairing d (x+y) x = 1 from hxyx,
    one_smul,hTy,add_right_comm,CFSG.GroupTheory.GLnTwoSplitting.two_add_self,zero_add] at hh
  exact hx (add_right_cancel (by simpa using hh.symm : x+y = 0+y))

theorem fullSymplectic_hasSimpleCore (d : ℕ) (hd : 3 ≤ d) :
    HasSimpleCore (hyperbolicSymplectic d) := by
  let _ := fullSymplectic_simple d hd
  have hT (q : hyperbolicSymplectic d ⧸ (⊤ : Subgroup (hyperbolicSymplectic d))) : q = 1 := by
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective (⊤ : Subgroup (hyperbolicSymplectic d)) q
    exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_top _)
  let _ : Subsingleton (hyperbolicSymplectic d ⧸ (⊤ : Subgroup (hyperbolicSymplectic d))) :=
    ⟨fun a b => (hT a).trans (hT b).symm⟩
  refine ⟨⊤,inferInstance,(Subgroup.topEquiv (G := hyperbolicSymplectic d)).isSimpleGroup,?_,inferInstance⟩
  intro h
  apply fullSymplectic_noncommutative (by omega : 0 < d)
  apply isMulCommutative_iff.mpr
  intro x y
  let e := Subgroup.topEquiv (G := hyperbolicSymplectic d)
  simpa only [map_mul,MulEquiv.apply_symm_apply] using
    congrArg e ((isMulCommutative_iff.mp h) (e.symm x) (e.symm y))

end
end AdditiveDichotomyRebuild.NativeParitySubdirect
