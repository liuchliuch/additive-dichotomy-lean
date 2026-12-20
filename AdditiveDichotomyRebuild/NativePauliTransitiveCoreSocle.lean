import AdditiveDichotomyRebuild.NativePauliTransitiveCoreRadical
import CFSG.GroupTheory.ABGLocalTools.Constraint
import CFSG.GroupTheory.LocalCores.MinimalNormal

/-! The radical-free step for a transitive binary symplectic group with
an actual rank-two involution. -/
namespace AdditiveDichotomyRebuild.NativePauliTransitiveCore

open Module CFSG.LocalAnalysis.ComponentInitial
open scoped commutatorElement
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

theorem no_normal_solvable_of_no_normal_abelian {G : Type*} [Group G]
    (h : ∀ A : Subgroup G, A.Normal → IsMulCommutative A → A = ⊥)
    (N : Subgroup G) [N.Normal] [Group.IsSolvable N] : N = ⊥ := by
  classical
  by_contra hn
  have he : ∃ n, derivedSeries N n = ⊥ := Group.IsSolvable.solvable
  let m := Nat.find he
  have hm : derivedSeries N m = ⊥ := Nat.find_spec he
  have hm0 : m ≠ 0 := by
    intro hzero
    rw [hzero,derivedSeries_zero] at hm
    have : Nontrivial N := (Subgroup.nontrivial_iff_ne_bot N).mpr hn
    exact top_ne_bot hm
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hm0
  let D := derivedSeries N k
  let A := D.map N.subtype
  have hDne : D ≠ ⊥ := Nat.find_min he (by change k < m; omega)
  have hDc : IsMulCommutative D := by
    apply Subgroup.commutator_self_eq_bot_iff.mp
    rw [hk, derivedSeries_succ] at hm
    exact hm
  let : IsMulCommutative D := hDc
  let : A.Normal := ConjAct.normal_of_characteristic_of_normal
  have hA : IsMulCommutative A := by
    let e := D.equivMapOfInjective N.subtype Subtype.val_injective
    apply IsMulCommutative.of_comm
    intro a b
    obtain ⟨a', rfl⟩ := e.surjective a
    obtain ⟨b', rfl⟩ := e.surjective b
    rw [← map_mul, ← map_mul, isMulCommutative_iff.mp hDc a' b']
  have hh := h A inferInstance hA
  exact hDne ((Subgroup.map_eq_bot_iff_of_injective _ Subtype.val_injective).mp hh)

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
local notation "GL₂" => LinearMap.GeneralLinearGroup (ZMod 2) V
local notation "End₂" => Module.End (ZMod 2) V

/-- The symplectic quotient has trivial solvable radical under the same
physical involution and transitivity hypotheses. -/
theorem solvableRadical_eq_bot_of_rank_two {B : LinearMap.BilinForm (ZMod 2) V}
    (hB : B.IsAlt) (hnd : B.Nondegenerate) {d : ℕ} (hd : 2 < d)
    (hV : finrank (ZMod 2) V = 2*d) (U : Subgroup GL₂) (hU : U ≤ bilinIsometryGroup B)
    (htrans : ∀ x y : V, x ≠ 0 → y ≠ 0 → ∃ g ∈ U, (g : End₂) x = y)
    (g : GL₂) (hg : g ∈ U) (hg₂ : g^2 = 1)
    (hr : finrank (ZMod 2) (g.val - LinearMap.id).range = 2) : CFSG.solvableRadical U = ⊥ := by
  have : Finite End₂ := Module.finite_of_finite (ZMod 2)
  have : Finite U := Subtype.finite
  let : Group.IsSolvable (CFSG.solvableRadical U) := CFSG.ABGLocalTools.solvableRadical_isSolvable
  let : (CFSG.solvableRadical U).Normal := CFSG.ABGLocalTools.solvableRadical_normal
  apply no_normal_solvable_of_no_normal_abelian _ _
  intro A hAn hAc
  let T := A.map U.subtype
  have hTU : T ≤ U := by rintro _ ⟨a,_,rfl⟩; exact a.property
  have hTn : (T.subgroupOf U).Normal := by
    change (Subgroup.comap U.subtype (A.map U.subtype)).Normal
    rw [Subgroup.comap_map_eq_self_of_injective Subtype.val_injective]
    exact hAn
  have hcomm : ∀ a ∈ T, ∀ b ∈ T, a*b=b*a := by
    rintro a ⟨a',ha,rfl⟩ b ⟨b',hb,rfl⟩
    exact congrArg (fun x : A => ((x.val : U) : GL₂)) (isMulCommutative_iff.mp hAc ⟨a',ha⟩ ⟨b',hb⟩)
  have hbot := abelian_normal_eq_bot_of_rank_two hB hnd hd hV hTU hTn hU hcomm htrans g hg hg₂ hr
  exact (Subgroup.map_eq_bot_iff_of_injective _ Subtype.val_injective).mp hbot

end
end AdditiveDichotomyRebuild.NativePauliTransitiveCore
