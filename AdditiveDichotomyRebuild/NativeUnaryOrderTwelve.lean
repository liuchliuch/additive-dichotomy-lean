import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.SpecificGroups.Alternating.KleinFour
import Mathlib.Data.Finite.Perm

/-! The order-twelve alternative with only involutions and elements of order
three is the alternating group on four letters. -/
namespace AdditiveDichotomyRebuild.NativeUnaryRotationOrbitCount

open Subgroup

noncomputable section

variable {G : Type*} [Group G] [Finite G]

private theorem sylowThree_card_of_order_twelve [Fact (Nat.Prime 3)]
    (hn : Nat.card G = 12) (P : Sylow 3 G) : Nat.card P = 3 := by
  have hVal : Nat.factorization 12 3 = 1 := by
    rw [show (12 : ℕ) = 3 * 4 by decide,
      Nat.factorization_mul (by decide : (3 : ℕ) ≠ 0) (by decide : (4 : ℕ) ≠ 0),
      Finsupp.add_apply, Nat.prime_three.factorization, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ (3 : ℕ) ∣ 4)]
  rw [P.card_eq_multiplicity, hn, hVal, pow_one]

/-- The small-order hypothesis rules out a unique Sylow three subgroup. -/
theorem card_sylow_three_eq_four_of_order_twelve
    (hn : Nat.card G = 12) (horder : ∀ g : G, orderOf g ≤ 3) : Nat.card (Sylow 3 G) = 4 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let P : Sylow 3 G := default
  have hP : Nat.card P = 3 := sylowThree_card_of_order_twelve hn P
  have hi : (P : Subgroup G).index = 4 := by
    have h := (P : Subgroup G).index_mul_card
    rw [hP,hn] at h
    omega
  have hd : Nat.card (Sylow 3 G) ∣ 4 := hi ▸ P.card_dvd_index
  have hmod := card_sylow_modEq_one 3 G
  change Nat.card (Sylow 3 G) % 3 = 1 at hmod
  have hle := Nat.le_of_dvd (by decide : 0 < 4) hd
  have hcases : Nat.card (Sylow 3 G) = 1 ∨ Nat.card (Sylow 3 G) = 4 := by omega
  refine hcases.resolve_left fun hs => ?_
  have : Subsingleton (Sylow 3 G) := (Nat.card_eq_one_iff_unique.mp hs).1
  have : (P : Subgroup G).Normal := P.normal_of_subsingleton
  have : IsCyclic P := isCyclic_of_prime_card hP
  let f : G →* MulAut P := MulAut.conjNormal
  have hAut : Nat.card (MulAut P) = 2 := by
    rw [IsCyclic.card_mulAut, hP, Nat.totient_prime Nat.prime_three]
  have : Finite (MulAut P) :=
    Finite.of_injective (fun a : MulAut P => (a : P → P)) DFunLike.coe_injective
  have hfd : f.ker.index ∣ 2 := by
    rw [index_ker, ← hAut]
    exact card_subgroup_dvd_card _
  have hCard := f.ker.index_mul_card
  rw [hn] at hCard
  have hTwo : 2 ∣ Nat.card f.ker := by
    rcases (Nat.dvd_prime Nat.prime_two).mp hfd with he | he <;> rw [he] at hCard <;> omega
  obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card' (G := f.ker) 2 hTwo
  obtain ⟨y,hy⟩ := exists_prime_orderOf_dvd_card' (G := P) 3 (by rw [hP])
  have hconj : (x : G) * (y : G) * (x : G)⁻¹ = (y : G) := by
    have h := congrArg (fun a : MulAut P => (a y : G)) (MonoidHom.mem_ker.mp x.property)
    change (MulAut.conjNormal (H := (P : Subgroup G)) (x : G) y : G) = _ at h
    simpa only [MulAut.conjNormal_apply, MulAut.one_apply] using h
  have hc : Commute (x : G) (y : G) := by
    change (x : G)*(y : G) = (y : G)*(x : G)
    simpa only [mul_assoc,inv_mul_cancel,mul_one] using congrArg (fun z : G => z*(x : G)) hconj
  have hx' := (Subgroup.orderOf_coe x).trans hx
  have hy' := (Subgroup.orderOf_coe y).trans hy
  have hmul := hc.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [hx',hy']; decide)
  rw [hx',hy'] at hmul
  have h := horder ((x : G)*(y : G))
  omega

/-- Sylow conjugation realizes the order-twelve group as the actual
alternating subgroup of the permutations of four points. -/
theorem nonempty_mulEquiv_alternating_four_of_order_twelve
    (hn : Nat.card G = 12) (horder : ∀ g : G, orderOf g ≤ 3) :
    Nonempty (G ≃* alternatingGroup (Fin 4)) := by
  classical
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hSyl := card_sylow_three_eq_four_of_order_twelve hn horder
  have hP (P : Sylow 3 G) : Nat.card P = 3 := sylowThree_card_of_order_twelve hn P
  have hNorm (P : Sylow 3 G) : normalizer (P : Set G) = (P : Subgroup G) := by
    symm
    apply eq_of_le_of_card_ge le_normalizer
    have hi : (normalizer (P : Set G)).index = 4 :=
      P.card_eq_index_normalizer.symm.trans hSyl
    have hc : 4 * Nat.card (normalizer (P : Set G)) = 4 * 3 := by
      simpa only [hi, hn] using (normalizer (P : Set G)).index_mul_card
    have hCard := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4) hc
    exact hCard.le.trans (hP P).ge
  let ρ := MulAction.toPermHom G (Sylow 3 G)
  have hi : Function.Injective ρ := by
    apply (injective_iff_map_eq_one ρ).mpr
    intro g hg
    by_contra hne
    have hmem (P : Sylow 3 G) : g ∈ (P : Subgroup G) := by
      rw [← hNorm P, ← P.stabilizer_eq_normalizer]
      exact congrArg (fun p : Equiv.Perm (Sylow 3 G) => p P) hg
    let : Fintype (Sylow 3 G) := Fintype.ofFinite _
    have hc : Fintype.card (Sylow 3 G) = 4 := by rw [← Nat.card_eq_fintype_card,hSyl]
    obtain ⟨P,Q,hPQ⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card (Sylow 3 G))
    have hz (A : Sylow 3 G) : zpowers g = (A : Subgroup G) := by
      apply eq_of_le_of_card_ge (zpowers_le.mpr (hmem A))
      have hdiv := orderOf_dvd_natCard (⟨g,hmem A⟩ : (A : Subgroup G))
      rw [Subgroup.orderOf_mk, hP A] at hdiv
      rcases (Nat.dvd_prime Nat.prime_three).mp hdiv with ho | ho
      · exact (hne (orderOf_eq_one_iff.mp ho)).elim
      · rw [Nat.card_zpowers,hP A,ho]
    exact hPQ (Sylow.ext ((hz P).symm.trans (hz Q)))
  let : Fintype (Sylow 3 G) := Fintype.ofFinite _
  let e : Sylow 3 G ≃ Fin 4 := Fintype.equivFinOfCardEq (by rw [← Nat.card_eq_fintype_card,hSyl])
  let f := e.permCongrHom.toMonoidHom.comp ρ
  have hf : Function.Injective f := e.permCongrHom.injective.comp hi
  let H := f.range
  let b := MonoidHom.ofInjective hf
  have hH : Nat.card H = 12 := (Nat.card_congr b.toEquiv).symm.trans hn
  have hidx : H.index = 2 := by
    have h := H.index_mul_card
    rw [hH, Nat.card_perm, Nat.card_fin, show Nat.factorial 4 = 24 by decide] at h
    omega
  let : H.Normal := Subgroup.normal_of_index_eq_two hidx
  have hal : alternatingGroup (Fin 4) ≤ H := by
    rw [← Equiv.Perm.closure_three_cycles_eq_alternating]
    apply (Subgroup.closure_le H).mpr
    intro g hg
    change Equiv.Perm.IsThreeCycle g at hg
    let q := QuotientGroup.mk' H
    have h₁ := orderOf_map_dvd q g
    rw [hg.orderOf] at h₁
    have h₂ := orderOf_dvd_natCard (q g)
    change orderOf (q g) ∣ H.index at h₂
    rw [hidx] at h₂
    have hOne : orderOf (q g) = 1 := by
      rcases (Nat.dvd_prime Nat.prime_three).mp h₁ with he | he
      · exact he
      · rw [he] at h₂
        exact ((by decide : ¬ 3 ∣ 2) h₂).elim
    exact (QuotientGroup.eq_one_iff _).mp (orderOf_eq_one_iff.mp hOne)
  have he : alternatingGroup (Fin 4) = H := by
    apply eq_of_le_of_card_ge hal
    rw [hH,alternatingGroup.card_of_card_eq_four (by simp)]
  exact ⟨b.trans (MulEquiv.subgroupCongr he.symm)⟩

end
end AdditiveDichotomyRebuild.NativeUnaryRotationOrbitCount
