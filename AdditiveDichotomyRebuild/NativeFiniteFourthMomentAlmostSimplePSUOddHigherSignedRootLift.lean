import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSUOddHigherSignedRoots
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSUOddHigherSignedActual
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSUCover

/-! Canonical lifts of the two geometric root generators under the actual finite group. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple.PSUOddHigher

open NativeResidualAlmostSimple NativeCoprimeCentralRootLift
open CFSG.ClassicalGroups.UnitaryFlag CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.UnitaryHigher
open Module Matrix
open scoped Pointwise
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3100000

variable {F : Type} [Field F] (h : UnitaryFieldData 3 1 F) {r ε : ℕ}
local notation "I" => hypIsotropicLines h r ε
local notation "V" => (HypIndex r ε → F)
local notation "Q" => hypPSU h r ε

private def normalSubgroupAction {P X : Type*} [Group P] [Group X]
    (D : Subgroup P) [D.Normal] (u : D ≃* X) : P →* MulAut X where
  toFun x := u.symm.trans ((MulAut.conjNormal (H := D) x).trans u)
  map_one' := by
    apply MulEquiv.ext
    intro x
    rw [map_one]
    simp
  map_mul' x y := by
    apply MulEquiv.ext
    intro z
    rw [map_mul]
    simp only [MulEquiv.trans_apply,MulAut.mul_apply,MulEquiv.symm_apply_apply]

/-- Root pairs in the actual socle have unique literal order-three lifts.
An inner projective conjugation is realized by an element of the same ambient source. -/
theorem exists_actual_psu_three_root_lifts_with_inner {G : Type*} [Group G] [Finite G]
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    (u : A.simpleSubgroup ≃* Q) (hc : Nat.Coprime 3 (Nat.card (socleLiftProjection A).ker))
    (hr : 1 ≤ r) (hε : ε≤1) (hn : 3≤2*r+ε)
    (v : I → V) (hv₀ : ∀ L, v L≠0)
    (hv : ∀ L, hypForm h r ε (v L) (v L)=0)
    (hvL : ∀ L : I, (L : Submodule F V)=F ∙ v L)
    (ζ : h.traceZero) (hζ : (ζ:F)≠0) :
    letI : A.simpleSubgroup.Normal := A.minimalNormal.1
    letI : (socleLift A).Normal := inferInstance
    let q := fun L : I => hypProj h r ε (hypUnitaryRoot h (hv L) ζ)
    ∃ (α : G →* MulAut Q) (t : I → socleLift A),
      (∀ L, (t L)^3=1 ∧ u (socleLiftProjection A (t L))=q L) ∧
      (∀ g L,
        g*(t L).val*g⁻¹=(t (linePerm h hr hε (α g) L)).val ∨
          g*(t L).val*g⁻¹=(t (linePerm h hr hε (α g) L)).val⁻¹) ∧
      (∀ s : Q, ∃ g : G, α g=MulAut.conj s) ∧
      (∀ (g : G) (x : socleLift A),
        u (socleLiftProjection A (MulAut.conjNormal (H := socleLift A) g x)) =
          α g (u (socleLiftProjection A x))) ∧
      (∀ x : socleLift A, α x.val=MulAut.conj (u (socleLiftProjection A x))) := by
  classical
  let D := A.simpleSubgroup
  let E := socleLift A
  letI : D.Normal := A.minimalNormal.1
  letI : E.Normal := inferInstance
  let p := QuotientGroup.mk' (Subgroup.center G)
  let π := socleLiftProjection A
  let α := (normalSubgroupAction D u).comp p
  let q := fun L : I => hypProj h r ε (hypUnitaryRoot h (hv L) ζ)
  have hp (L : I) : (u.symm (q L))^3=1 := by
    rw [← map_pow,show (q L)^3=1 by
      dsimp only [q]
      rw [← map_pow,hypUnitaryRoot_pow_three h (hv L) ζ,map_one],map_one]
  have hq₀ (L : I) : q L≠1 := hypProjectiveUnitaryRoot_ne_one h (hv₀ L) (hv L) ζ hζ
  have hqL (L : I) : q L∈lineRootElements h L := by
    rw [← range_hypProjectiveUnitaryRoot h (hv₀ L) (hv L) (hvL L)]
    exact ⟨ζ,rfl⟩
  choose t ht using fun L : I => (existsUnique_pow_lift
    (socleLiftProjection_surjective A) (socleLiftProjection_ker_central A)
    Nat.prime_three hc (hp L)).exists
  have hproj (L : I) : u (π (t L))=q L := by rw [(ht L).1,MulEquiv.apply_symm_apply]
  have hact (g : G) (z : E) :
      u (π (MulAut.conjNormal (H := E) g z))=α g (u (π z)) := by
    change u (π (MulAut.conjNormal (H := E) g z)) =
      u (MulAut.conjNormal (H := D) (p g) (u.symm (u (π z))))
    rw [u.symm_apply_apply]
    apply congrArg u
    apply Subtype.ext
    change p (g*z.val*g⁻¹)=p g*p z.val*(p g)⁻¹
    rw [map_mul,map_mul,map_inv]
  have hInner (z : E) : α z.val=MulAut.conj (u (π z)) := by
    apply MulEquiv.ext
    intro x
    change u (MulAut.conjNormal (H := D) (p z.val) (u.symm x))=
      u (π z)*x*(u (π z))⁻¹
    rw [show p z.val=(π z : G ⧸ Subgroup.center G) from rfl]
    have he : MulAut.conjNormal (H := D) ((π z : D) : G ⧸ Subgroup.center G) (u.symm x) =
        π z * u.symm x * (π z)⁻¹ := Subtype.ext rfl
    rw [he,map_mul,map_mul,map_inv,MulEquiv.apply_symm_apply]
  refine ⟨α,t,fun L => ⟨(ht L).2,hproj L⟩,?_,?_,hact,hInner⟩
  · intro g L
    let M := linePerm h hr hε (α g) L
    let z := MulAut.conjNormal (H := E) g (t L)
    have hz : z^3=1 := by dsimp only [z]; rw [← map_pow,(ht L).2,map_one]
    have hzq : u (π z)=α g (q L) := by rw [hact,hproj]
    have hqM : α g (q L)∈lineRootElements h M := by
      rw [← image_lineRootElements h (by decide) hr hε hn]
      exact ⟨q L,hqL L,rfl⟩
    rcases lineRootElements_three h (hv₀ M) (hv M) (hvL M) ζ hζ _ hqM with hh | hh | hh
    · exact False.elim (hq₀ L ((α g).injective (by simpa using hh)))
    · left
      have hEq : π z=π (t M) := u.injective (hzq.trans (hh.trans (hproj M).symm))
      exact congrArg Subtype.val
        (unique_pow_lift (socleLiftProjection_ker_central A) hc hEq hz (ht M).2)
    · right
      have hEq : π z=π ((t M)⁻¹) := u.injective (by rw [hzq,hh,map_inv,map_inv,hproj])
      have hzM : ((t M)⁻¹)^3=1 := by rw [inv_pow,(ht M).2,inv_one]
      exact congrArg Subtype.val (unique_pow_lift (socleLiftProjection_ker_central A) hc hEq hz hzM)
  · intro s
    obtain ⟨z,hz⟩ := socleLiftProjection_surjective A (u.symm s)
    refine ⟨z.val,?_⟩
    rw [hInner,hz,MulEquiv.apply_symm_apply]

/-- The canonical root generators, with inner conjugations realized in the original group. -/
theorem exists_actual_psu_three_root_lifts {G : Type*} [Group G] [Finite G]
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    (u : A.simpleSubgroup ≃* Q) (hc : Nat.Coprime 3 (Nat.card (socleLiftProjection A).ker))
    (hr : 1 ≤ r) (hε : ε≤1) (hn : 3≤2*r+ε)
    (v : I → V) (hv₀ : ∀ L, v L≠0)
    (hv : ∀ L, hypForm h r ε (v L) (v L)=0)
    (hvL : ∀ L : I, (L : Submodule F V)=F ∙ v L)
    (ζ : h.traceZero) (hζ : (ζ:F)≠0) :
    letI : A.simpleSubgroup.Normal := A.minimalNormal.1
    letI : (socleLift A).Normal := inferInstance
    let q := fun L : I => hypProj h r ε (hypUnitaryRoot h (hv L) ζ)
    ∃ (α : G →* MulAut Q) (t : I → socleLift A),
      (∀ L, (t L)^3=1 ∧ u (socleLiftProjection A (t L))=q L) ∧
      (∀ g L,
        g*(t L).val*g⁻¹=(t (linePerm h hr hε (α g) L)).val ∨
          g*(t L).val*g⁻¹=(t (linePerm h hr hε (α g) L)).val⁻¹) ∧
      (∀ s : Q, ∃ g : G, α g=MulAut.conj s) ∧
      (∀ (g : G) (x : socleLift A),
        u (socleLiftProjection A (MulAut.conjNormal (H := socleLift A) g x)) =
          α g (u (socleLiftProjection A x))) := by
  obtain ⟨α,t,ht,hm,hi,ha,hz⟩ := exists_actual_psu_three_root_lifts_with_inner h A u hc hr hε hn
    v hv₀ hv hvL ζ hζ
  exact ⟨α,t,ht,hm,hi,ha⟩

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple.PSUOddHigher
