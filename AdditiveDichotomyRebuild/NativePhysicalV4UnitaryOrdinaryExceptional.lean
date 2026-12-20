import AdditiveDichotomyRebuild.NativePhysicalV4UnitaryDyadicOrder
import AdditiveDichotomyRebuild.NativePauliTransitiveCorePrimitiveRank
import AdditiveDichotomyRebuild.NativePauliTransitiveCoreEvenSymplectic
import CFSG.Timmesfeld.Orders.ExceptionalUntwisted
import CFSG.LieType.Chevalley.OrdinaryEOuterOrder
import CFSG.LieType.Chevalley.ExceptionalG2F4ModelSchreier
import CFSG.LieType.Chevalley.G2FieldFourEvenSimplePairs
import CFSG.LocalAnalysis.ComponentClassification.CatalogueSchreierLinearTwoAllFields
import CFSG.Walter.PSL2Facts.Even

/-! The ordinary exceptional binary periods are incompatible with
dyadic half-dimension in the transitive V4 quotient. -/
namespace AdditiveDichotomyRebuild.NativePhysicalV4Sector

open NativeBinaryGLCocycle NativePauliTransitiveCore
open NativeCentralFittingResidualSocle NativeSocleSimpleFactorsProduct
open Module CFSG.Timmesfeld CFSG.Blueprint CFSG.Open CFSG.Assembly.LowTwoRank
open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.GorensteinWalter
open CFSG.LocalAnalysis.ComponentInitial CFSG.ComponentClassification.OuterAutomorphisms
open CFSG.ComponentClassification.CatalogueSchreierLinearTwo
open scoped BigOperators

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

private theorem denominator_dvd_even_E_numerator {q c u : ℕ}
    (D : Finset ℕ) (hD : 2 ∈ D) (hc : c ∣ q-1) :
    c ∣ q^u * ∏ j ∈ D, (q^j-1) := by
  have hz := hc.trans (Nat.sub_one_dvd_pow_sub_one q 2)
  exact dvd_mul_of_dvd_right
    (hz.trans (Finset.dvd_prod_of_mem (fun j => q^j-1) hD)) _

private theorem card_rank_one_aut {K : Type} [Field K] [Finite K] [CharP K 2]
    {τ : Tag} (i : Fin τ.rank) {f : ℕ} (hK : Nat.card K = 2^f) :
    Nat.card (MulAut (rankOneSubgroup (τ := τ) (K := K) i)) =
      2^f*((2^f)^2-1)*f := by
  have hi : Function.Injective (rankOneRepL τ K i) := fun a b h =>
    rankOneRep_injective_of_charTwo i (congrArg Subtype.val h)
  let e := (CFSG.Walter.psl2MulEquivSL2OfCharTwo (K := K)).trans
    (MulEquiv.ofBijective _ ⟨hi,rankOneRepL_surjective i⟩)
  rw [← Nat.card_congr (MulAut.congr e).toEquiv,
    ← Nat.card_congr (semilinearEquivAut K).toEquiv, SemidirectProduct.card,
    pgl2_card_formula,hK,(card_ringAut_and_isCyclic Nat.prime_two K hK).1]

private theorem outer_F4_divides_rank_one_bound {K : Type} [Field K] [Finite K]
    [CharP K 2] {f : ℕ} (hK : Nat.card K = 2^f) :
    Nat.card (Outer (adjointGroup .F4 K)) ∣ 24*(2^f*((2^f)^2-1)*f)^4 := by
  obtain ⟨-,φ,-,ψ,hψ,-,-⟩ := exceptional_ordinary_intrinsic_simple_pairs .F4 K
  have hker := Subgroup.card_dvd_of_injective ψ hψ
  have hpairs : Nat.card (∀ i : Fin Tag.F4.rank,
      pairAutSubgroup
        ((simplePosSubgroup Tag.F4 K i).subgroupOf (rankOneSubgroup (τ := .F4) (K := K) i))
        ((simpleNegSubgroup Tag.F4 K i).subgroupOf (rankOneSubgroup (τ := .F4) (K := K) i))) ∣
      (2^f*((2^f)^2-1)*f)^4 := by
    have hpow : (∏ _ : Fin Tag.F4.rank, (2^f*((2^f)^2-1)*f)) =
        (2^f*((2^f)^2-1)*f)^4 := by
      rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
      rfl
    rw [Nat.card_pi,← hpow]
    apply Finset.prod_dvd_prod_of_dvd
    intro i hi
    rw [← card_rank_one_aut i hK]
    exact Subgroup.card_subgroup_dvd_card _
  have himage : Nat.card φ.range ∣ 24 := by
    have hi := Subgroup.card_subgroup_dvd_card φ.range
    rw [Nat.card_perm,Nat.card_eq_fintype_card (α := Fin Tag.F4.rank),Fintype.card_fin] at hi
    exact hi
  have hpair : Nat.card (unipotentPairAut .F4 K) ∣ 24*(2^f*((2^f)^2-1)*f)^4 := by
    rw [← φ.ker.card_mul_index,Subgroup.index_ker,mul_comm 24]
    exact Nat.mul_dvd_mul (hker.trans hpairs) himage
  exact (Subgroup.card_dvd_of_surjective
    (unipotentPairAut_outer_surjective (τ := .F4) (K := K))).trans hpair

/-- An ordinary even E-type factor needs a maximal cyclotomic
index with the odd divisor three. -/
theorem no_even_ordinary_E_of_full_dyadic_primitive {N : Type} [Group N] [Finite N]
    {d f r : ℕ} (hd : 16 ≤ d) (hpow : ∃ a : ℕ, d = 2^a) {t : StatedLieTag}
    (ht : t = .E6 ∨ t = .E7 ∨ t = .E8) (hmodel : LieModel N t 0 2 f)
    (hr : IsPrimitivePrimeDivisor r (2*d))
    (hAut : r ∣ Nat.card (MulAut N))
    (ρ : N →* HyperbolicLinear d) (hρ : Function.Injective ρ) : False := by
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
  have hrl := primitive_prime_gt_binary_dimension (by omega : 0 < d) hr
  have hOut {m : ℕ} (hm : 12 ≤ m) (ho : Nat.card (Outer N) ∣ 6*f)
      (hDim : f*m ≤ 2*d) : ¬ r ∣ Nat.card (Outer N) := by
    have hfm : 6*f ≤ f*m := by
      rw [Nat.mul_comm 6 f]
      exact Nat.mul_le_mul_left f (by omega)
    intro h
    exact (Nat.not_dvd_of_pos_of_lt (by omega : 0 < 6*f) (by omega : 6*f < r))
      (h.trans ho)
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
    have hRank := ordinary_cyclotomic_rank_of_full_period (by omega) (by omega : 0 < f)
      (by decide : 8 ≤ 12) (Nat.gcd_pos_of_pos_left _ (by decide))
      ((Nat.gcd_le_left _ (by decide : 0 < 3)).trans (by decide)) D (by decide)
      (by
        intro j hj
        simp only [D,Finset.mem_insert,Finset.mem_singleton] at hj
        omega)
      hNum hr hAut (hOut (by decide : 12 ≤ 12) (outer (.inl rfl) model)) ρ hρ
    exact no_odd_prime_dvd_full_dyadic_period hpow Nat.prime_three (by decide)
      (by decide : 3 ∣ 12) hRank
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
    have hRank := ordinary_cyclotomic_rank_of_full_period (by omega) (by omega : 0 < f)
      (by decide : 8 ≤ 18) (Nat.gcd_pos_of_pos_left _ (by decide))
      ((Nat.gcd_le_left _ (by decide : 0 < 2)).trans (by decide)) D (by decide)
      (by
        intro j hj
        simp only [D,Finset.mem_insert,Finset.mem_singleton] at hj
        omega)
      hNum hr hAut (hOut (by decide : 12 ≤ 18) (outer (.inr (.inl rfl)) model)) ρ hρ
    exact no_odd_prime_dvd_full_dyadic_period hpow Nat.prime_three (by decide)
      (by decide : 3 ∣ 18) hRank
  · let D : Finset ℕ := {30,24,20,18,14,12,8,2}
    have hNum : Nat.card N*1 = q^120 * ∏ j ∈ D, (q^j-1) := by
      have hOrder := CFSG.Timmesfeld.ExceptionalOrders.card_of_untwistedChevalleyModel_E8 model
      change Nat.card N = ordE8 q at hOrder
      rw [mul_one,hOrder,ordE8]
      norm_num [D,Finset.prod_insert,Finset.prod_singleton,Nat.mul_assoc]
    have hRank := ordinary_cyclotomic_rank_of_full_period (by omega) (by omega : 0 < f)
      (by decide : 8 ≤ 30) (by decide)
      (by decide) D (by decide)
      (by
        intro j hj
        simp only [D,Finset.mem_insert,Finset.mem_singleton] at hj
        omega)
      hNum hr hAut (hOut (by decide : 12 ≤ 30) (outer (.inr (.inr rfl)) model)) ρ hρ
    exact no_odd_prime_dvd_full_dyadic_period hpow Nat.prime_three (by decide)
      (by decide : 3 ∣ 30) hRank

/-- The full primitive period cannot occur in an ordinary F₄ factor
at the dyadic logical widths. -/
theorem no_even_F4_of_full_dyadic_primitive {N : Type} [Group N] [Finite N]
    {d f r : ℕ} (hd : 16 ≤ d) (hpow : ∃ a : ℕ, d = 2^a)
    (hmodel : LieModel N .F4 0 2 f) (hr : IsPrimitivePrimeDivisor r (2*d))
    (hAut : r ∣ Nat.card (MulAut N))
    (ρ : N →* HyperbolicLinear d) (hρ : Function.Injective ρ) : False := by
  have hf := hmodel.admissible.2.1
  have hm := (hmodel.chevalleyExceptionalModel (by decide)).2
  have hcard := CFSG.Timmesfeld.ExceptionalOrders.card_of_untwistedChevalleyModel_F4 hm
  obtain ⟨K,hField,hFinite,hK,⟨e⟩⟩ := nonempty_mulEquiv_adjointGroup .F4 hm
  let : Field K := hField
  let : Finite K := hFinite
  let : CharP K 2 := finite_field_prime_power_characteristic Nat.prime_two hf hK
  have ho : Nat.card (Outer N) ∣ 24*(2^f*((2^f)^2-1)*f)^4 := by
    rw [Nat.card_congr (equivalence e).toEquiv]
    exact outer_F4_divides_rank_one_bound hK
  have hrl := primitive_prime_gt_binary_dimension (by omega : 0 < d) hr
  have noPow {n : ℕ} : ¬ r ∣ 2^n := fun h =>
    hr.ne_two (by omega) ((Nat.prime_dvd_prime_iff_eq hr.prime Nat.prime_two).mp
      (hr.prime.dvd_of_dvd_pow h))
  have hOut (hDim : f*12 ≤ 2*d) : ¬ r ∣ Nat.card (Outer N) := by
    intro h
    rcases hr.prime.dvd_mul.mp (h.trans ho) with h24 | hrank
    · exact (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 24) (by omega : 24 < r)) h24
    rcases hr.prime.dvd_mul.mp (hr.prime.dvd_of_dvd_pow hrank) with hpair | hrf
    · rcases hr.prime.dvd_mul.mp hpair with hrf | htwo
      · exact noPow hrf
      rw [← pow_mul] at htwo
      have hper := (hr.dvd_sub_one_iff (by omega) _).mp htwo
      have hl := Nat.le_of_dvd (by omega : 0 < f*2) hper
      omega
    · exact (Nat.not_dvd_of_pos_of_lt (by omega : 0 < f) (by omega : f < r)) hrf
  let D : Finset ℕ := {12,8,6,2}
  have hNum : Nat.card N*1 = (2^f)^24 * ∏ j ∈ D, ((2^f)^j-1) := by
    rw [mul_one,hcard,ordF4]
    norm_num [D,Finset.prod_insert,Finset.prod_singleton,Nat.mul_assoc]
  have hRank := ordinary_cyclotomic_rank_of_full_period (by omega) (by omega : 0 < f)
    (by decide : 8 ≤ 12) (by decide) (by decide) D (by decide)
    (by
      intro j hj
      simp only [D,Finset.mem_insert,Finset.mem_singleton] at hj
      omega)
    hNum hr hAut hOut ρ hρ
  exact no_odd_prime_dvd_full_dyadic_period hpow Nat.prime_three (by decide)
    (by decide : 3 ∣ 12) hRank

/-- Actual intrinsic factors in the dyadic transitive quotient have
none of the four ordinary exceptional models. -/
theorem no_even_ordinary_exceptional_factor_of_transitive_dyadic {d : ℕ} (hd : 16 ≤ d)
    (hpow : ∃ a : ℕ, d = 2^a)
    (Q : Subgroup (HyperbolicLinear d))
    (hTrans : ∀ x y : HyperbolicSpace d, x ≠ 0 → y ≠ 0 → ∃ g : Q, g.val x = y)
    (N : Subgroup Q) [N.Normal] [Group.IsPerfect N] (hmin : MinimalNormal N)
    (i : Factor N) {t : StatedLieTag}
    (ht : t = .F4 ∨ t = .E6 ∨ t = .E7 ∨ t = .E8) (f : ℕ) :
    ¬ LieModel i.val t 0 2 f := by
  intro hm
  let : Finite (HyperbolicLinear d) := Finite.of_injective
    (fun g : HyperbolicLinear d => (g : HyperbolicSpace d → HyperbolicSpace d))
    DFunLike.coe_injective
  obtain ⟨q,hq,g,hg⟩ := exists_primitive_period_element_of_transitive (by omega) Q hTrans
  have hF := factorization_of_perfect_minimal_normal N hmin
  have hA := primitive_period_divides_factor_aut (by omega) hq Q N hF g hg i
  let ρ := Q.subtype.comp (N.subtype.comp i.val.subtype)
  have hρ : Function.Injective ρ :=
    Q.subtype_injective.comp (N.subtype_injective.comp i.val.subtype_injective)
  rcases ht with rfl | ht
  · exact no_even_F4_of_full_dyadic_primitive hd hpow hm hq hA ρ hρ
  · exact no_even_ordinary_E_of_full_dyadic_primitive hd hpow ht hm hq hA ρ hρ

end
end AdditiveDichotomyRebuild.NativePhysicalV4Sector
