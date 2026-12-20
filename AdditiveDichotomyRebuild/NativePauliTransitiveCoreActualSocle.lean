import AdditiveDichotomyRebuild.NativePauliTransitiveCoreNormalCommutant
import AdditiveDichotomyRebuild.NativePauliTransitiveCorePrime

/-! The unique centerless socle and its faithful conjugation action in
the original fourth-moment-two Pauli quotient at prime width. -/
namespace AdditiveDichotomyRebuild.NativePauliTransitiveCore

open Module GateSemantics NativeParityTranspositionTrace NativeParitySectorWireAction
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameBilinear
open NativeExtraspecialPauliFrameProjective NativePauliNormalizerTrace NativeParityPrimeCore

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

private theorem exists_minimal_normal {G : Type*} [Group G] [Finite G] [Nontrivial G] :
    ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧
      ∀ A : Subgroup G, A.Normal → A ≤ N → A = ⊥ ∨ A = N := by
  classical
  obtain ⟨N, ⟨hN, hne⟩, hmin⟩ :=
    (Set.toFinite {A : Subgroup G | A.Normal ∧ A ≠ ⊥}).exists_minimal
      ⟨⊤, inferInstance, top_ne_bot⟩
  refine ⟨N, hN, hne, fun A hA hAN => ?_⟩
  by_cases h : A = ⊥
  · exact Or.inl h
  · exact Or.inr (le_antisymm hAN (hmin ⟨hA,h⟩ hAN))

private theorem conj_faithful_of_centralizer {G : Type*} [Group G] {N : Subgroup G} [N.Normal]
    (hC : Subgroup.centralizer (N : Set G) = ⊥) :
    Function.Injective (MulAut.conjNormal : G →* MulAut N) := by
  rw [injective_iff_map_eq_one]
  intro g hg
  have hm : g ∈ Subgroup.centralizer (N : Set G) := by
    rw [Subgroup.mem_centralizer_iff]
    intro a ha
    have h := congrArg (fun f : MulAut N => ((f ⟨a,ha⟩ : N) : G)) hg
    simp only [MulAut.conjNormal_apply, MulAut.one_apply] at h
    exact ((mul_inv_eq_iff_eq_mul).mp h).symm
  exact show g ∈ (⊥ : Subgroup G) from hC ▸ hm

variable {P : Type*} [CommGroup P] [Fintype P] [DecidableEq P]
  [Fact (∀ p : P, p*p = 1)] [FiniteDimensional (ZMod 2) (Additive P)]
  {d : ℕ} {e : Bit}
variable (s : System P (parityLabels (d+1) e)) (L : Subgroup (SectorUnitary d e))
    (hN : ∀ g : L, project (Unitary.toUnits g.val) ∈
      Subgroup.normalizer ((labelProjective s).range : Set _))
    (hperm : ∀ τ : Equiv.Perm (Fin (d+1)), parityWirePermutation e τ ∈ L)

local notation "GL₂" => LinearMap.GeneralLinearGroup (ZMod 2) (Additive P)
local notation "End₂" => Module.End (ZMod 2) (Additive P)

include hperm in
/-- The actual Pauli quotient has a unique nontrivial minimal normal subgroup.
It is perfect, absolutely irreducible, and has faithful ambient conjugation. -/
theorem actualPauli_prime_socle [Fintype L] (hp : d.Prime) (hd : 3 < d)
    (hm : FiniteMoment.fourthMoment (fun g : L => g.val.val) = 2) :
    let U := (linearPauliAction s L hN).range
    ∃ N : Subgroup U, ∃ hNormal : N.Normal, N ≠ ⊥ ∧ Group.IsPerfect N ∧
      (∀ A : Subgroup U, A.Normal → A ≤ N → A = ⊥ ∨ A = N) ∧
      (∀ A : Subgroup U, A.Normal → A ≠ ⊥ →
        (∀ B : Subgroup U, B.Normal → B ≤ A → B = ⊥ ∨ B = A) → A = N) ∧
      Submodule.span (ZMod 2) (Set.range (fun a : N => a.val.val.val)) = ⊤ ∧
      Function.Injective (@MulAut.conjNormal U _ N hNormal) := by
  intro U
  let w := swapElement L hperm (by omega)
  let g := linearPauliAction s L hN w
  have hg : g ∈ U := ⟨w,rfl⟩
  have hg₂ : g^2 = 1 := by
    change (linearPauliAction s L hN w)^2 = 1
    rw [← map_pow,swapElement_sq,map_one]
  have hr : finrank (ZMod 2) (g.val - LinearMap.id).range = 2 :=
    rank_pauliAction_swap s L hN hperm (by omega)
  have hg1 : g ≠ 1 := by
    intro h
    have hz : g.val - LinearMap.id = (0 : End₂) := by
      rw [h]
      exact sub_self _
    rw [hz, LinearMap.range_zero, finrank_bot] at hr
    omega
  have : Nontrivial U := nontrivial_of_ne ⟨g,hg⟩ 1 (fun h => hg1 (congrArg Subtype.val h))
  have : Finite U := Finite.of_surjective (linearPauliAction s L hN).rangeRestrict
    (linearPauliAction s L hN).rangeRestrict_surjective
  obtain ⟨N, hn, hne, hmin⟩ := exists_minimal_normal (G := U)
  let : N.Normal := hn
  have ht (x y : Additive P) (hx : x ≠ 0) (hy : y ≠ 0) :
      ∃ a ∈ U, (a : End₂) x = y := by
    obtain ⟨a, ha⟩ := actualPauli_nonzero_transitive_of_moment_two s L hN hm x y hx hy
    exact ⟨a.val, a.property, ha⟩
  have hU := linearPauliAction_range_le s L hN
  have hdim := physical_label_dimension s
  obtain ⟨hpN, hirr⟩ := prime_rank_two_minimal_normal_irreducible (form_alternating s)
    (form_nondegenerate s) hp (by omega) hdim hU ht g hg hg₂ hr hn hne hmin
  let T := N.map U.subtype
  have hTU : T ≤ U := by rintro _ ⟨a, _, rfl⟩; exact a.property
  have hTn : (T.subgroupOf U).Normal := by
    change (Subgroup.comap U.subtype (N.map U.subtype)).Normal
    rw [Subgroup.comap_map_eq_self_of_injective Subtype.val_injective]
    exact hn
  have hodd := hp.odd_of_ne_two (by omega)
  have hC := normal_centralizer_eq_bot_of_rank_two (form_alternating s) (form_nondegenerate s)
    (by omega) hodd hdim hTU hTn hirr hU ht g hg hg₂ hr
  have hCN : Subgroup.centralizer (N : Set U) = ⊥ := by
    apply eq_bot_iff.mpr
    intro a ha
    apply Subtype.ext
    have ha' : a.val ∈ Subgroup.centralizer (T : Set GL₂) := by
      rw [Subgroup.mem_centralizer_iff]
      rintro _ ⟨b, hb, rfl⟩
      exact congrArg Subtype.val ((Subgroup.mem_centralizer_iff.mp ha) b hb)
    rw [hC] at ha'
    exact ha'
  have hspan := (normal_commutant_binary_of_rank_two (form_alternating s) (form_nondegenerate s)
    (by omega) hodd hdim hTU hTn hirr hU ht g hg hg₂ hr).2
  have he : Set.range (fun a : N => a.val.val.val) = Set.range (fun t : T => t.val.val) := by
    ext f
    constructor
    · rintro ⟨a,rfl⟩
      exact ⟨⟨a.val.val,⟨a.val,a.property,rfl⟩⟩,rfl⟩
    · rintro ⟨⟨_,⟨a,ha,rfl⟩⟩,rfl⟩
      exact ⟨⟨a,ha⟩,rfl⟩
  have hspanN : Submodule.span (ZMod 2) (Set.range (fun a : N => a.val.val.val)) = ⊤ := by
    rw [he]
    exact hspan
  refine ⟨N,hn,hne,hpN,hmin,?_,hspanN,conj_faithful_of_centralizer hCN⟩
  intro A hA hAne hAmin
  let : A.Normal := hA
  by_contra hAN
  have hcap := CFSG.LocalCores.inf_eq_bot_of_minimal_normal
    ⟨hA,hAne,hAmin⟩ ⟨hn,hne,hmin⟩ hAN
  have hle : A ≤ Subgroup.centralizer (N : Set U) := by
    intro a ha
    exact Subgroup.mem_centralizer_iff.mpr fun b hb =>
      (CFSG.LocalCores.commute_of_normal_of_inf_eq_bot hcap ha hb).eq.symm
  exact hAne (le_bot_iff.mp (hCN ▸ hle))

end
end AdditiveDichotomyRebuild.NativePauliTransitiveCore
