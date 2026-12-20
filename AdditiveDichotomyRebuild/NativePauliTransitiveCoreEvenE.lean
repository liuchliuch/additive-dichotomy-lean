import AdditiveDichotomyRebuild.NativePauliTransitiveCorePrimitiveRank
import AdditiveDichotomyRebuild.NativePauliTransitiveCoreEvenSymplectic
import CFSG.Timmesfeld.Orders.ExceptionalUntwisted
import CFSG.LieType.Chevalley.OrdinaryEOuterOrder
import CFSG.LieType.Chevalley.ExceptionalG2F4ModelSchreier

/-! The three ordinary E-type families over even fields cannot occur as
the actual simple socle of the prime-width Pauli quotient. -/
namespace AdditiveDichotomyRebuild.NativePauliTransitiveCore

open Module CFSG.Timmesfeld CFSG.Blueprint CFSG.Open
open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley
open CFSG.LocalAnalysis.ComponentInitial CFSG.ComponentClassification.OuterAutomorphisms
open CFSG.Quasithin.Background.Harris.IrreducibleModulesAndBounds
open GateSemantics NativeParityTranspositionTrace NativeParitySectorWireAction
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameBilinear
open NativeExtraspecialPauliFrameProjective NativePauliNormalizerTrace NativeParityPrimeCore
open scoped BigOperators
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

private theorem prime_gt_primitive_period {q k : ℕ} (hk : 0 < k)
    (h : IsPrimitivePrimeDivisor q k) : k < q := by
  let : Fact q.Prime := ⟨h.prime⟩
  have hq : (2 : ZMod q) ≠ 0 := fun hz =>
    h.ne_two hk ((Nat.prime_dvd_prime_iff_eq h.prime Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 q).mp hz))
  have hdiv := ZMod.orderOf_dvd_card_sub_one hq
  rw [orderOf_two_of_primitive_prime hk h] at hdiv
  have hle := Nat.le_of_dvd (by have := h.prime.two_le; omega : 0 < q-1) hdiv
  omega

private theorem false_of_even_E_order {N V : Type} [Group N] [Finite N]
    [AddCommGroup V] [Module (ZMod 2) V] [Finite V]
    {d f m c u q k : ℕ} (hp : d.Prime) (hd : 3 < d) (hf : 1 ≤ f) (hm : 12 ≤ m)
    (D : Finset ℕ) (hmD : m ∈ D)
    (hdegrees : ∀ j ∈ D, 0 < j ∧ j ≤ m)
    (hprimes : ∀ j ∈ D, j.Prime → 2*j < m)
    (hcut : m ≠ 2*d) (hc : 0 < c) (hc3 : c ≤ 3)
    (hCard : Nat.card N*c = (2^f)^u * ∏ j ∈ D, ((2^f)^j-1))
    (houter : Nat.card (Outer N) ∣ 6*f)
    (hk : 0 < k) (hdk : d ∣ k) (hq : IsPrimitivePrimeDivisor q k)
    (hAut : q ∣ Nat.card (MulAut N))
    (ρ : N →* (V ≃ₗ[ZMod 2] V)) (hρ : Function.Injective ρ)
    (hV : finrank (ZMod 2) V = 2*d) : False := by
  have hfm : 12 ≤ f*m := by
    exact hm.trans (by simpa only [one_mul] using Nat.mul_le_mul_right m hf)
  obtain ⟨r,hr⟩ := exists_isPrimitivePrimeDivisor (k := f*m) (by omega) (by omega)
  let : Fact r.Prime := ⟨hr.prime⟩
  have hr' := prime_gt_primitive_period (by omega) hr
  have hrFactor : r ∣ (2^f)^m-1 := by rw [← pow_mul]; exact hr.dvd
  have hrprod := hrFactor.trans (Finset.dvd_prod_of_mem (fun j => (2^f)^j-1) hmD)
  have hrNc : r ∣ Nat.card N*c := by rw [hCard]; exact dvd_mul_of_dvd_right hrprod _
  have hrN := (hr.prime.dvd_mul.mp hrNc).resolve_right
    (Nat.not_dvd_of_pos_of_lt hc (by omega))
  have hrR : r ∣ Nat.card ρ.range := by
    rw [← Nat.card_congr (MonoidHom.ofInjective hρ).toEquiv]
    exact hrN
  have hdim := orderOf_two_le_finrank_of_dvd_card ρ.range (hr.ne_two (by omega)) hrR
  rw [orderOf_two_of_primitive_prime (by omega) hr,hV] at hdim
  have hm_lt : m < 2*d := lt_of_le_of_ne ((show m ≤ f*m by
    simpa only [one_mul] using Nat.mul_le_mul_right m hf).trans hdim) hcut
  have hf6 : 6*f ≤ f*m := by
    rw [Nat.mul_comm 6 f]
    exact Nat.mul_le_mul_left f (by omega)
  have hfd : f < d := by omega
  have hq' := prime_gt_double_of_primitive_rank_order (hp.odd_of_ne_two (by omega)) hk hdk hq
  have hqO : ¬ q ∣ Nat.card (Outer N) := fun hh =>
    (Nat.not_dvd_of_pos_of_lt (by omega : 0 < 6*f) (by omega : 6*f < q)) (hh.trans houter)
  have hqN := outer_prime_in_group hq.prime hqO hAut
  have hqC := dvd_mul_of_dvd_left hqN c
  rw [hCard] at hqC
  have hqprod := (hq.prime.dvd_mul.mp hqC).resolve_left fun hh =>
    hq.ne_two (by omega) ((Nat.prime_dvd_prime_iff_eq hq.prime Nat.prime_two).mp
      (hq.prime.dvd_of_dvd_pow (hq.prime.dvd_of_dvd_pow hh)))
  obtain ⟨j,hj,hqj⟩ := ((Nat.prime_iff.mp hq.prime).dvd_finsetProd_iff _).mp hqprod
  rw [← pow_mul] at hqj
  have hper := (hq.dvd_sub_one_iff (by omega) (f*j)).mp hqj
  have hdj := (hp.dvd_mul.mp (hdk.trans hper)).resolve_left
    (Nat.not_dvd_of_pos_of_lt hf hfd)
  obtain ⟨hjpos,hjm⟩ := hdegrees j hj
  obtain ⟨k,hk⟩ := hdj
  have hk1 : k = 1 := by
    by_contra h
    have hk2 : 2 ≤ k := by
      have hk0 : k ≠ 0 := by intro he; rw [he,mul_zero] at hk; omega
      omega
    have hge := Nat.mul_le_mul_left d hk2
    rw [← hk] at hge
    omega
  have hje : j = d := by simpa [hk1] using hk
  have hlt := hprimes j hj (hje.symm ▸ hp)
  omega

private theorem denominator_dvd_even_E_numerator {q c u : ℕ}
    (D : Finset ℕ) (hD : 2 ∈ D) (hc : c ∣ q-1) :
    c ∣ q^u * ∏ j ∈ D, (q^j-1) := by
  have hz := hc.trans (Nat.sub_one_dvd_pow_sub_one q 2)
  exact dvd_mul_of_dvd_right
    (hz.trans (Finset.dvd_prod_of_mem (fun j => q^j-1) hD)) _

/-- Uniform concrete order data for the three ordinary even E
families. The maximum torus degree is 12, 18, or 30. -/
theorem even_ordinary_E_binary_order_data {N : Type} [Group N] [Finite N]
    {f : ℕ} {t : StatedLieTag} (ht : t = .E6 ∨ t = .E7 ∨ t = .E8)
    (hmodel : LieModel N t 0 2 f) :
    ∃ m c u : ℕ, ∃ D : Finset ℕ,
      (m = 12 ∨ m = 18 ∨ m = 30) ∧ m ∈ D ∧
      (∀ j ∈ D, 0 < j ∧ j ≤ m) ∧ (∀ j ∈ D, j.Prime → 2*j < m) ∧
      0 < c ∧ c ≤ 3 ∧
      Nat.card N*c = (2^f)^u * ∏ j ∈ D, ((2^f)^j-1) ∧ Nat.card (Outer N) ∣ 6*f := by
  have hf := hmodel.admissible.2.1
  have model := (hmodel.chevalleyExceptionalModel (by
    rcases ht with rfl | rfl | rfl <;> decide)).2
  let q := (2:ℕ)^f
  have outer {τ : Tag} (hτ : τ = .E6 ∨ τ = .E7 ∨ τ = .E8)
      (hm : UntwistedChevalleyModel N τ q) :
      Nat.card (Outer N) ∣ 6*f := by
    obtain ⟨K,hField,hFinite,hK,⟨e⟩⟩ := nonempty_mulEquiv_adjointGroup τ hm
    let : Field K := hField
    let : Finite K := hFinite
    rw [Nat.card_congr (equivalence e).toEquiv]
    rcases hτ with rfl | rfl | rfl
    · exact (ordinary_E_outer_order_Cartan_divisor .E6 (by simp)
        Nat.prime_two hf K hK 3 2 (by simp)).1
    · exact ((ordinary_E_outer_order_Cartan_divisor .E7 (by simp)
        Nat.prime_two hf K hK 2 1 (by simp)).1).trans
          (Nat.mul_dvd_mul_right (by decide : 2*1 ∣ 6) f)
    · exact ((ordinary_E_outer_order_Cartan_divisor .E8 (by simp)
        Nat.prime_two hf K hK 1 1 (by simp)).1).trans
          (Nat.mul_dvd_mul_right (by decide : 1*1 ∣ 6) f)
  rcases ht with rfl | rfl | rfl
  · let D : Finset ℕ := {12,9,8,6,5,2}
    let c := Nat.gcd 3 (q-1)
    have hNum : Nat.card N*c = q^36 * ∏ j ∈ D, (q^j-1) := by
      have hcd := denominator_dvd_even_E_numerator (q := q) (u := 36) D
        (by decide) (Nat.gcd_dvd_right 3 (q-1))
      have hOrder := CFSG.Timmesfeld.ExceptionalOrders.card_of_untwistedChevalleyModel_E6 model
      change Nat.card N = ordE6 q at hOrder
      have hEq : Nat.card N = (q^36 * ∏ j ∈ D, (q^j-1))/c := by
        rw [hOrder,ordE6]
        norm_num [D,c,Finset.prod_insert,Finset.prod_singleton,Nat.mul_assoc]
      rw [hEq,Nat.div_mul_cancel hcd]
    refine ⟨12,c,36,D,Or.inl rfl,by decide,?_,?_,Nat.gcd_pos_of_pos_left _ (by decide),
      Nat.gcd_le_left _ (by decide),hNum,outer (Or.inl rfl) model⟩
    · intro j hj
      simp only [D,Finset.mem_insert,Finset.mem_singleton] at hj
      omega
    · intro j hj hprime
      simp only [D,Finset.mem_insert,Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> first
        | decide
        | exact ((by decide : ¬ Nat.Prime _) hprime).elim
  · let D : Finset ℕ := {18,14,12,10,8,6,2}
    let c := Nat.gcd 2 (q-1)
    have hNum : Nat.card N*c = q^63 * ∏ j ∈ D, (q^j-1) := by
      have hcd := denominator_dvd_even_E_numerator (q := q) (u := 63) D
        (by decide) (Nat.gcd_dvd_right 2 (q-1))
      have hOrder := CFSG.Timmesfeld.ExceptionalOrders.card_of_untwistedChevalleyModel_E7 model
      change Nat.card N = ordE7 q at hOrder
      have hEq : Nat.card N = (q^63 * ∏ j ∈ D, (q^j-1))/c := by
        rw [hOrder,ordE7]
        norm_num [D,c,Finset.prod_insert,Finset.prod_singleton,Nat.mul_assoc]
      rw [hEq,Nat.div_mul_cancel hcd]
    refine ⟨18,c,63,D,Or.inr (Or.inl rfl),by decide,?_,?_,
      Nat.gcd_pos_of_pos_left _ (by decide),((Nat.gcd_le_left _ (by decide : 0 < 2)).trans (by decide)),
      hNum,outer (Or.inr (Or.inl rfl)) model⟩
    · intro j hj
      simp only [D,Finset.mem_insert,Finset.mem_singleton] at hj
      omega
    · intro j hj hprime
      simp only [D,Finset.mem_insert,Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
        | decide
        | exact ((by decide : ¬ Nat.Prime _) hprime).elim
  · let D : Finset ℕ := {30,24,20,18,14,12,8,2}
    have hNum : Nat.card N*1 = q^120 * ∏ j ∈ D, (q^j-1) := by
      have hOrder := CFSG.Timmesfeld.ExceptionalOrders.card_of_untwistedChevalleyModel_E8 model
      change Nat.card N = ordE8 q at hOrder
      rw [mul_one,hOrder,ordE8]
      norm_num [D,Finset.prod_insert,Finset.prod_singleton,Nat.mul_assoc]
    refine ⟨30,1,120,D,Or.inr (Or.inr rfl),by decide,?_,?_,by decide,by decide,
      hNum,outer (Or.inr (Or.inr rfl)) model⟩
    · intro j hj
      simp only [D,Finset.mem_insert,Finset.mem_singleton] at hj
      omega
    · intro j hj hprime
      simp only [D,Finset.mem_insert,Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
        | decide
        | exact ((by decide : ¬ Nat.Prime _) hprime).elim

theorem no_even_ordinary_E_of_rank_primitive_aut
    {N V : Type} [Group N] [Finite N] [AddCommGroup V] [Module (ZMod 2) V] [Finite V]
    {d f r k : ℕ} (hp : d.Prime) (hd : 3 < d) {t : StatedLieTag}
    (ht : t = .E6 ∨ t = .E7 ∨ t = .E8) (hmodel : LieModel N t 0 2 f)
    (hk : 0 < k) (hdk : d ∣ k) (hr : IsPrimitivePrimeDivisor r k)
    (hAut : r ∣ Nat.card (MulAut N))
    (ρ : N →* (V ≃ₗ[ZMod 2] V)) (hρ : Function.Injective ρ)
    (hV : finrank (ZMod 2) V = 2*d) : False := by
  obtain ⟨m,c,u,D,hm,hmD,hDeg,hPrime,hc,hc3,hOrder,hOuter⟩ :=
    even_ordinary_E_binary_order_data ht hmodel
  have hm12 : 12 ≤ m := by rcases hm with rfl | rfl | rfl <;> decide
  have hcCut : m ≠ 2*d := by
    intro h
    rcases hm with rfl | rfl | rfl
    · have he : d = 6 := by omega
      exact (by decide : ¬ Nat.Prime 6) (he ▸ hp)
    · have he : d = 9 := by omega
      exact (by decide : ¬ Nat.Prime 9) (he ▸ hp)
    · have he : d = 15 := by omega
      exact (by decide : ¬ Nat.Prime 15) (he ▸ hp)
  exact false_of_even_E_order hp hd hmodel.admissible.2.1 hm12 D hmD
    hDeg hPrime hcCut hc hc3 hOrder hOuter hk hdk hr hAut ρ hρ hV

variable {P : Type} [CommGroup P] [Fintype P] [DecidableEq P]
  [Fact (∀ p : P, p*p=1)] [FiniteDimensional (ZMod 2) (Additive P)] {d : ℕ} {b : Bit}

/-- Exclude all three ordinary E families in characteristic two for the
actual simple Pauli socle. -/
theorem actualPauli_prime_simple_socle_not_even_E
    (s : System P (parityLabels (d+1) b)) (L : Subgroup (SectorUnitary d b)) [Fintype L]
    (hN : ∀ g : L, project (Unitary.toUnits g.val) ∈
      Subgroup.normalizer ((labelProjective s).range : Set _))
    (hperm : ∀ σ : Equiv.Perm (Fin (d+1)), parityWirePermutation b σ ∈ L)
    (hp : d.Prime) (hd : 3 < d)
    (hm : FiniteMoment.fourthMoment (fun g : L => g.val.val) = 2) :
    let U := (linearPauliAction s L hN).range
    ∃ N : Subgroup U, N.Normal ∧ IsSimpleGroup N ∧ ¬ IsMulCommutative N ∧
      ∀ (t : StatedLieTag) (f : ℕ), t = .E6 ∨ t = .E7 ∨ t = .E8 →
        ¬ LieModel N t 0 2 f := by
  intro U
  obtain ⟨N,hn,hs,hnot,_,hAut⟩ :=
    actualPauli_prime_simple_socle_aut_order s L hN hperm hp hd hm
  refine ⟨N,hn,hs,hnot,?_⟩
  intro t f ht h
  let : Finite U := Finite.of_surjective (linearPauliAction s L hN).rangeRestrict
    (linearPauliAction s L hN).rangeRestrict_surjective
  let ι := LinearMap.GeneralLinearGroup.generalLinearEquiv (ZMod 2) (Additive P)
  let ρ := ι.toMonoidHom.comp (U.subtype.comp N.subtype)
  have hρ : Function.Injective ρ := ι.injective.comp (U.subtype_injective.comp N.subtype_injective)
  obtain ⟨r,hr⟩ := exists_isPrimitivePrimeDivisor (k := 2*d) (by omega) (by omega)
  exact no_even_ordinary_E_of_rank_primitive_aut hp hd ht h (by omega) (dvd_mul_left d 2)
    hr (hr.dvd.trans hAut) ρ hρ (physical_label_dimension s)

end
end AdditiveDichotomyRebuild.NativePauliTransitiveCore
