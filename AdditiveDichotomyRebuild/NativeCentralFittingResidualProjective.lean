import AdditiveDichotomyRebuild.NativeCentralFittingResidualSolvable
import Mathlib.GroupTheory.IsPerfect

/-! The actual central quotient in the central-prime-core alternative has
trivial solvable radical. Its nontrivial minimal normal subgroups are perfect
and nonabelian; these subgroups are selected internally by finite cardinality. -/
namespace AdditiveDichotomyRebuild.NativeCentralFittingResidualProjective
open NativeCharacteristicPCore NativeCentralFittingResidualSolvable
noncomputable section
set_option maxHeartbeats 1000000
variable {G : Type*} [Group G] [Finite G]
variable (hcores : ∀ p : ℕ, p.Prime → pCore p G ≤ Subgroup.center G)

include hcores in
/-- Pulling a solvable normal subgroup back through the central quotient gives
an extension of solvable groups, so the actual preimage is central. -/
theorem projective_normal_solvable_eq_bot
    (R : Subgroup (G ⧸ Subgroup.center G)) [R.Normal] [Group.IsSolvable R] : R = ⊥ := by
  let q := QuotientGroup.mk' (Subgroup.center G)
  let M := R.comap q
  have hZ : Subgroup.center G ≤ M := by
    intro z hz
    change q z ∈ R
    have hzq : q z = 1 := (QuotientGroup.eq_one_iff z).mpr hz
    rw [hzq]
    exact R.one_mem
  let j : Subgroup.center G →* M := Subgroup.inclusion hZ
  let f : M →* R := q.subgroupComap R
  have hker : f.ker ≤ j.range := by
    intro x hx
    have hxq : q x.val = 1 := congrArg Subtype.val hx
    have hxZ : x.val ∈ Subgroup.center G := (QuotientGroup.eq_one_iff x.val).mp hxq
    exact ⟨⟨x.val,hxZ⟩,Subtype.ext rfl⟩
  have : Group.IsSolvable M := Group.isSolvable_of_ker_le_range j f hker
  have hM : M ≤ Subgroup.center G := normal_solvable_le_center hcores M
  apply (Subgroup.eq_bot_iff_forall R).mpr
  intro r hr
  obtain ⟨g,hg⟩ := QuotientGroup.mk'_surjective (Subgroup.center G) r
  have hgM : g ∈ M := by change q g ∈ R; simpa only [q,hg] using hr
  have hgZ := hM hgM
  rw [← hg]
  exact (QuotientGroup.eq_one_iff g).mpr hgZ

include hcores in
/-- The central quotient is centerless as a consequence of the solvable
normal-subgroup theorem, without any generalized Fitting hypothesis. -/
theorem projective_center_eq_bot :
    Subgroup.center (G ⧸ Subgroup.center G) = ⊥ :=
  projective_normal_solvable_eq_bot hcores _

/-- Every finite nontrivial group has an actual minimal nontrivial normal
subgroup. The minimality quantifies over actual ambient normal subgroups. -/
theorem exists_minimal_normal {Q : Type*} [Group Q] [Finite Q] [Nontrivial Q] :
    ∃ N : Subgroup Q, N.Normal ∧ N ≠ ⊥ ∧
      ∀ K : Subgroup Q, K.Normal → K ≤ N → K = ⊥ ∨ K = N := by
  classical
  let D (n : ℕ) := ∃ N : Subgroup Q, N.Normal ∧ N ≠ ⊥ ∧ Nat.card N = n
  have hex : ∃ n, D n := ⟨Nat.card (⊤ : Subgroup Q),⊤,inferInstance,top_ne_bot,rfl⟩
  obtain ⟨N,hN,hn,hcard⟩ := Nat.find_spec hex
  refine ⟨N,hN,hn,?_⟩
  intro K hK hle
  by_cases hk : K = ⊥
  · exact Or.inl hk
  · apply Or.inr
    apply Subgroup.eq_of_le_of_card_ge hle
    rw [hcard]
    exact Nat.find_min' hex ⟨K,hK,hk,rfl⟩

/-- A minimal nontrivial normal subgroup in a group with no solvable normal
subgroups is internally perfect, not merely assumed to be a simple factor. -/
theorem minimal_normal_perfect {Q : Type*} [Group Q]
    (hsol : ∀ R : Subgroup Q, R.Normal → Group.IsSolvable R → R = ⊥)
    (N : Subgroup Q) [N.Normal] (hn : N ≠ ⊥)
    (hmin : ∀ K : Subgroup Q, K.Normal → K ≤ N → K = ⊥ ∨ K = N) :
    Group.IsPerfect N := by
  let D := (commutator N).map N.subtype
  have hDN : D ≤ N := Subgroup.map_subtype_le _
  rcases hmin D inferInstance hDN with hbot | heq
  · have hc : commutator N = ⊥ := Subgroup.map_subtype_inj.mp (by simpa using hbot)
    have : IsMulCommutative N := (commutator_eq_bot_iff N).mp hc
    exact False.elim (hn (hsol N inferInstance inferInstance))
  · apply Group.isPerfect_def.mpr
    apply Subgroup.map_subtype_inj.mp
    simpa only [Subgroup.map_top,Subgroup.range_subtype] using heq

include hcores in
/-- The residual projective group contains an actual nonabelian perfect
minimal normal subgroup whenever that projective group is nontrivial. -/
theorem exists_projective_perfect_minimal_normal [Nontrivial (G ⧸ Subgroup.center G)] :
    ∃ N : Subgroup (G ⧸ Subgroup.center G), N.Normal ∧ N ≠ ⊥ ∧
      (∀ K : Subgroup (G ⧸ Subgroup.center G), K.Normal → K ≤ N → K = ⊥ ∨ K = N) ∧
      Group.IsPerfect N ∧ ¬ IsMulCommutative N := by
  obtain ⟨N,hN,hn,hmin⟩ := exists_minimal_normal (Q := G ⧸ Subgroup.center G)
  have := hN
  have hsol : ∀ R : Subgroup (G ⧸ Subgroup.center G),
      R.Normal → Group.IsSolvable R → R = ⊥ := by
    intro R hR hs
    have := hR
    have := hs
    exact projective_normal_solvable_eq_bot hcores R
  refine ⟨N,hN,hn,hmin,minimal_normal_perfect hsol N hn hmin,?_⟩
  intro ha
  have := ha
  exact hn (hsol N hN inferInstance)

end
end AdditiveDichotomyRebuild.NativeCentralFittingResidualProjective
