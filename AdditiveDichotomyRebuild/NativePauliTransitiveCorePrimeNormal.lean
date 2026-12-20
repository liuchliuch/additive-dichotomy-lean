import AdditiveDichotomyRebuild.NativePauliTransitiveCoreNormalSymplectic
import AdditiveDichotomyRebuild.NativePauliTransitiveCoreSocle
import CFSG.LocalAnalysis.SignalizerFunctor.LinearInvariantActions
import CFSG.Quasithin.SteinbergCGA7ListedActorSupport
import Mathlib.GroupTheory.IsPerfect
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple

/-! The smallest nontrivial normal subgroups of the actual prime-width
transitive symplectic action are irreducible over the binary field. -/
namespace AdditiveDichotomyRebuild.NativePauliTransitiveCore

open Module CFSG.LocalAnalysis.ComponentInitial
open scoped commutatorElement

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

private theorem isPerfect_of_minimal_normal {G : Type*} [Group G]
    {N : Subgroup G} (hN : N.Normal) (hna : ¬ IsMulCommutative N)
    (hmin : ∀ A : Subgroup G, A.Normal → A ≤ N → A = ⊥ ∨ A = N) : Group.IsPerfect N := by
  let D := derivedSeries N 1
  let A := D.map N.subtype
  let : N.Normal := hN
  have hAn : A.Normal := ConjAct.normal_of_characteristic_of_normal
  have hle : A ≤ N := by rintro _ ⟨a, _, rfl⟩; exact a.property
  have heq : A = ⁅N, N⁆ := by
    change (derivedSeries N 1).map N.subtype = _
    rw [derivedSeries_succ, derivedSeries_zero, ← _root_.commutator_def, Subgroup.map_subtype_commutator]
  rcases hmin A hAn hle with ha | ha
  · exact (hna (Subgroup.commutator_self_eq_bot_iff.mp (heq.symm.trans ha))).elim
  · exact Subgroup.isPerfect_iff.mpr (heq.symm.trans ha)

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
local notation "GL₂" => LinearMap.GeneralLinearGroup (ZMod 2) V
local notation "End₂" => Module.End (ZMod 2) V

private theorem orbitSpan_finrank_ne_two_of_perfect (T : Subgroup GL₂) [Group.IsPerfect T]
    {x : V} (hx : x ≠ 0) : finrank (ZMod 2) (orbitSpan T x) ≠ 2 := by
  intro hdim
  let W := orbitSpan T x
  let lin := (LinearMap.GeneralLinearGroup.generalLinearEquiv (ZMod 2) V).toMonoidHom.comp T.subtype
  let stable : ∀ t : T, ∀ v ∈ W, lin t v ∈ W :=
    fun t v hv => orbitSpan_stable T x t.val t.property v hv
  let r := CFSG.SignalizerFunctor.Helpers.invariantLinearRestriction lin W stable
  obtain ⟨e⟩ := CFSG.Quasithin.SteinbergCG.nonempty_mulEquiv_perm_three hdim
  let : Group.IsSolvable (Equiv.Perm (Fin 3)) := Equiv.Perm.isSolvable (by simp)
  let : Group.IsSolvable (W ≃ₗ[ZMod 2] W) := Group.isSolvable_of_isSolvable_injective (f := e.toMonoidHom) e.injective
  let : Group.IsPerfect r.range := Group.IsPerfect.range r
  have hs : Subsingleton r.range := not_nontrivial_iff_subsingleton.mp
    (fun h => @Group.IsPerfect.not_isSolvable _ _ h inferInstance inferInstance)
  have hr (t : T) : r t = 1 := congrArg Subtype.val
    (hs.elim (⟨r t, ⟨t,rfl⟩⟩ : r.range) 1)
  have hspan : W ≤ Submodule.span (ZMod 2) {x} := by
    apply Submodule.span_le.mpr
    rintro v ⟨t, rfl⟩
    apply Submodule.subset_span
    have hv := CFSG.SignalizerFunctor.Helpers.invariant_linear_restriction_apply lin W stable t ⟨x, mem_orbitSpan T x⟩
    change ((r t ⟨x, mem_orbitSpan T x⟩ : W) : V) = t.val.val x at hv
    rw [hr t] at hv
    exact Set.mem_singleton_iff.mpr hv.symm
  have h := Submodule.finrank_mono hspan
  rw [finrank_span_singleton hx] at h
  change finrank (ZMod 2) (orbitSpan T x) ≤ 1 at h
  omega

/-- For prime half-dimension greater than two, every nontrivial perfect normal
subgroup acts irreducibly under the physical rank-two involution hypothesis. -/
theorem prime_rank_two_perfect_normal_irreducible {B : LinearMap.BilinForm (ZMod 2) V}
    (hB : B.IsAlt) (hnd : B.Nondegenerate) {d : ℕ} (hp : d.Prime) (hd : 2 < d)
    (hV : finrank (ZMod 2) V = 2*d)
    {U T : Subgroup GL₂} (hTU : T ≤ U) (hTn : (T.subgroupOf U).Normal) (hTne : T ≠ ⊥)
    [Group.IsPerfect T] (hU : U ≤ bilinIsometryGroup B)
    (htrans : ∀ x y : V, x ≠ 0 → y ≠ 0 → ∃ g ∈ U, (g : End₂) x = y)
    (g : GL₂) (hg : g ∈ U) (hg₂ : g^2 = 1)
    (hr : finrank (ZMod 2) (g.val - LinearMap.id).range = 2)
    (W : Submodule (ZMod 2) V) (hW : OrbitStable T W) : W = ⊥ ∨ W = ⊤ := by
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  obtain ⟨x, hxW, hx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  let m := finrank (ZMod 2) (orbitSpan T x)
  have hm : m ∣ 2*d := hV ▸ finrank_orbitSpan_dvd_of_transitive hTU hTn htrans hx
  have he : Even m := by
    by_contra h
    have hab := normal_subgroup_commutative_of_odd_orbitSpan hB hnd hTU hTn hU htrans hx
      (Nat.not_even_iff_odd.mp h)
    exact hTne (abelian_normal_eq_bot_of_rank_two hB hnd hd hV hTU hTn hU hab htrans g hg hg₂ hr)
  obtain ⟨k, hk⟩ := he
  have hmk : m = 2*k := by omega
  rw [hmk, Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)] at hm
  have hmd : m = 2*d := by
    rcases (Nat.dvd_prime hp).mp hm with h1 | h2
    · exact (orbitSpan_finrank_ne_two_of_perfect T hx (by change m = 2; omega)).elim
    · rw [hmk, h2]
  apply Or.inr
  apply Submodule.eq_of_le_of_finrank_le (le_top : W ≤ ⊤)
  rw [finrank_top, hV, ← hmd]
  exact Submodule.finrank_mono (orbitSpan_le hW hxW)

/-- A minimal nontrivial normal subgroup of the actual binary action is
perfect and acts irreducibly. -/
theorem prime_rank_two_minimal_normal_irreducible {B : LinearMap.BilinForm (ZMod 2) V}
    (hB : B.IsAlt) (hnd : B.Nondegenerate) {d : ℕ} (hp : d.Prime) (hd : 2 < d)
    (hV : finrank (ZMod 2) V = 2*d)
    {U : Subgroup GL₂} (hU : U ≤ bilinIsometryGroup B)
    (htrans : ∀ x y : V, x ≠ 0 → y ≠ 0 → ∃ g ∈ U, (g : End₂) x = y)
    (g : GL₂) (hg : g ∈ U) (hg₂ : g^2 = 1)
    (hr : finrank (ZMod 2) (g.val - LinearMap.id).range = 2)
    {N : Subgroup U} (hN : N.Normal) (hNne : N ≠ ⊥)
    (hmin : ∀ A : Subgroup U, A.Normal → A ≤ N → A = ⊥ ∨ A = N) :
    Group.IsPerfect N ∧ ∀ W : Submodule (ZMod 2) V, OrbitStable (N.map U.subtype) W →
      W = ⊥ ∨ W = ⊤ := by
  let T := N.map U.subtype
  have hTU : T ≤ U := by rintro _ ⟨a, _, rfl⟩; exact a.property
  have hTn : (T.subgroupOf U).Normal := by
    change (Subgroup.comap U.subtype (N.map U.subtype)).Normal
    rw [Subgroup.comap_map_eq_self_of_injective Subtype.val_injective]
    exact hN
  have hTne : T ≠ ⊥ := fun h => hNne ((Subgroup.map_eq_bot_iff_of_injective _ Subtype.val_injective).mp h)
  have hnab : ¬ IsMulCommutative N := by
    intro h
    have hcomm : ∀ a ∈ T, ∀ b ∈ T, a*b=b*a := by
      rintro a ⟨a', ha, rfl⟩ b ⟨b', hb, rfl⟩
      exact congrArg (fun x : N => ((x.val : U) : GL₂)) (isMulCommutative_iff.mp h ⟨a',ha⟩ ⟨b',hb⟩)
    exact hTne (abelian_normal_eq_bot_of_rank_two hB hnd hd hV hTU hTn hU hcomm htrans g hg hg₂ hr)
  let hnperf := isPerfect_of_minimal_normal hN hnab hmin
  let : Group.IsPerfect N := hnperf
  let : Group.IsPerfect T := Group.IsPerfect.map U.subtype
  exact ⟨hnperf, prime_rank_two_perfect_normal_irreducible hB hnd hp hd hV hTU hTn hTne hU htrans g hg hg₂ hr⟩

end
end AdditiveDichotomyRebuild.NativePauliTransitiveCore
