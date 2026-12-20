import AdditiveDichotomyRebuild.NativePauliTransitiveCorePrimitiveRank
import AdditiveDichotomyRebuild.NativePauliTransitiveCoreEvenSymplectic
import CFSG.LieType.Chevalley.ExceptionalG2F4ModelSchreier
import CFSG.LieType.Chevalley.G2FieldFourEvenSimplePairs
import CFSG.Timmesfeld.Orders.ExceptionalUntwisted
import CFSG.LocalAnalysis.ComponentClassification.CatalogueSchreierLinearTwoAllFields
import CFSG.Walter.PSL2Facts.Even

/-! The actual prime-width binary Pauli group excludes even F₄ using
intrinsic rank-one pairs to control the necessary outer primes. -/
namespace AdditiveDichotomyRebuild.NativePauliTransitiveCore

open Module CFSG.Timmesfeld CFSG.Blueprint CFSG.Open
open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.GorensteinWalter
open CFSG.LocalAnalysis.ComponentInitial CFSG.ComponentClassification.OuterAutomorphisms
open CFSG.ComponentClassification.CatalogueSchreierLinearTwo
open CFSG.Quasithin.Background.Harris.IrreducibleModulesAndBounds
open GateSemantics NativeParityTranspositionTrace NativeParitySectorWireAction
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameBilinear
open NativeExtraspecialPauliFrameProjective NativePauliNormalizerTrace NativeParityPrimeCore
open scoped BigOperators
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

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

theorem outer_F4_divides_rank_one_bound {K : Type} [Field K] [Finite K]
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

/-- Actual even F₄ order, outer-order divisor and binary degree
constraint, independent of ambient prime rank. -/
theorem even_F4_binary_order_data
    {N V : Type} [Group N] [Finite N] [AddCommGroup V] [Module (ZMod 2) V] [Finite V]
    {d f : ℕ} (hmodel : LieModel N .F4 0 2 f) (hV : finrank (ZMod 2) V = 2*d)
    (ρ : N →* (V ≃ₗ[ZMod 2] V)) (hρ : Function.Injective ρ) :
    Nat.card N = ordF4 (2^f) ∧
      Nat.card (Outer N) ∣ 24*(2^f*((2^f)^2-1)*f)^4 ∧ 12*f ≤ 2*d := by
  have hmod := (hmodel.chevalleyExceptionalModel (by decide)).2
  have hf := hmodel.admissible.2.1
  have hcard := CFSG.Timmesfeld.ExceptionalOrders.card_of_untwistedChevalleyModel_F4 hmod
  obtain ⟨K,hField,hFinite,hK,⟨e⟩⟩ := nonempty_mulEquiv_adjointGroup .F4 hmod
  let : Field K := hField
  let : Finite K := hFinite
  let : CharP K 2 := finite_field_prime_power_characteristic Nat.prime_two hf hK
  have hout : Nat.card (Outer N) ∣ 24*(2^f*((2^f)^2-1)*f)^4 := by
    rw [Nat.card_congr (equivalence e).toEquiv]
    exact outer_F4_divides_rank_one_bound hK
  obtain ⟨r,hr⟩ := exists_isPrimitivePrimeDivisor (k := 12*f) (by omega) (by omega)
  let : Fact r.Prime := ⟨hr.prime⟩
  have hrFactor : r ∣ (2^f)^12-1 := by
    rw [← pow_mul,Nat.mul_comm f 12]
    exact hr.dvd
  have hrN : r ∣ Nat.card N := by
    rw [hcard,ordF4]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hrFactor _) _) _) _
  have hrR : r ∣ Nat.card ρ.range := by
    rw [← Nat.card_congr (MonoidHom.ofInjective hρ).toEquiv]
    exact hrN
  have hLarge := orderOf_two_le_finrank_of_dvd_card ρ.range (hr.ne_two (by omega)) hrR
  rw [orderOf_two_of_primitive_prime (by omega) hr,hV] at hLarge
  exact ⟨hcard,hout,hLarge⟩

theorem no_even_F4_of_rank_primitive_aut
    {N V : Type} [Group N] [Finite N] [AddCommGroup V] [Module (ZMod 2) V] [Finite V]
    {d f q k : ℕ} (hp : d.Prime) (hd : 3 < d) (hmodel : LieModel N .F4 0 2 f)
    (hV : finrank (ZMod 2) V = 2*d)
    (hk : 0 < k) (hdk : d ∣ k) (hq : IsPrimitivePrimeDivisor q k)
    (hAut : q ∣ Nat.card (MulAut N))
    (ρ : N →* (V ≃ₗ[ZMod 2] V)) (hρ : Function.Injective ρ) : False := by
  obtain ⟨hcard,hout,hLarge⟩ := even_F4_binary_order_data hmodel hV ρ hρ
  have hf := hmodel.admissible.2.1
  have hfd : f < d := by omega
  have hd7 : 7 ≤ d := by
    by_contra h
    have : d = 6 := by omega
    subst d
    exact (by decide : ¬ Nat.Prime 6) hp
  have hq' := prime_gt_double_of_primitive_rank_order (hp.odd_of_ne_two (by omega)) hk hdk hq
  have noPow {n : ℕ} : ¬ q ∣ 2^n := fun h =>
    hq.ne_two (by omega) ((Nat.prime_dvd_prime_iff_eq hq.prime Nat.prime_two).mp
      (hq.prime.dvd_of_dvd_pow h))
  have noPeriod {j : ℕ} (hj : 0 < j) (hj' : j ≤ 6) : ¬ q ∣ (2^f)^(2*j)-1 := by
    intro h
    rw [← pow_mul,Nat.mul_left_comm f 2 j] at h
    have hper := (hq.dvd_sub_one_iff (by omega) (2*(f*j))).mp h
    have hdiv : d ∣ f*j := (Nat.coprime_two_right.mpr (hp.odd_of_ne_two (by omega))).dvd_of_dvd_mul_left
      (hdk.trans hper)
    rcases hp.dvd_mul.mp hdiv with he | he
    · exact (Nat.not_dvd_of_pos_of_lt hf hfd) he
    · exact (Nat.not_dvd_of_pos_of_lt hj (by omega)) he
  have hqO : ¬ q ∣ Nat.card (Outer N) := by
    intro h
    rcases hq.prime.dvd_mul.mp (h.trans hout) with h24 | hQ
    · rcases hq.prime.dvd_mul.mp (show q ∣ 2^3*3 from h24) with h2 | h3
      · exact noPow h2
      · exact (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)) h3
    · rcases hq.prime.dvd_mul.mp (hq.prime.dvd_of_dvd_pow hQ) with hqq | hqf
      · rcases hq.prime.dvd_mul.mp hqq with h2 | hq2
        · exact noPow h2
        · exact noPeriod (j := 1) (by decide) (by decide) hq2
      · exact (Nat.not_dvd_of_pos_of_lt hf (by omega)) hqf
  have hqN := outer_prime_in_group hq.prime hqO hAut
  rw [hcard,ordF4] at hqN
  have hi2 := (hq.prime.dvd_mul.mp hqN).resolve_right
    (noPeriod (j := 1) (by decide) (by decide))
  have hi6 := (hq.prime.dvd_mul.mp hi2).resolve_right
    (noPeriod (j := 3) (by decide) (by decide))
  have hi8 := (hq.prime.dvd_mul.mp hi6).resolve_right
    (noPeriod (j := 4) (by decide) (by decide))
  exact noPeriod (j := 6) (by decide) (by decide)
    ((hq.prime.dvd_mul.mp hi8).resolve_left fun h => noPow (hq.prime.dvd_of_dvd_pow h))

variable {P : Type} [CommGroup P] [Fintype P] [DecidableEq P]
  [Fact (∀ p : P, p*p=1)] [FiniteDimensional (ZMod 2) (Additive P)] {d : ℕ} {b : Bit}

/-- The actual simple normal prime-width Pauli group excludes every
ordinary F₄ group in characteristic two. -/
theorem actualPauli_prime_simple_socle_not_even_F4
    (s : System P (parityLabels (d+1) b)) (L : Subgroup (SectorUnitary d b)) [Fintype L]
    (hN : ∀ g : L, project (Unitary.toUnits g.val) ∈
      Subgroup.normalizer ((labelProjective s).range : Set _))
    (hperm : ∀ σ : Equiv.Perm (Fin (d+1)), parityWirePermutation b σ ∈ L)
    (hp : d.Prime) (hd : 3 < d)
    (hm : FiniteMoment.fourthMoment (fun g : L => g.val.val) = 2) :
    let U := (linearPauliAction s L hN).range
    ∃ N : Subgroup U, N.Normal ∧ IsSimpleGroup N ∧ ¬ IsMulCommutative N ∧
      ∀ f : ℕ, ¬ LieModel N .F4 0 2 f := by
  intro U
  obtain ⟨N,hn,hs,hnot,_,hAut⟩ :=
    actualPauli_prime_simple_socle_aut_order s L hN hperm hp hd hm
  refine ⟨N,hn,hs,hnot,?_⟩
  intro f h
  let : Finite U := Finite.of_surjective (linearPauliAction s L hN).rangeRestrict
    (linearPauliAction s L hN).rangeRestrict_surjective
  let ι := LinearMap.GeneralLinearGroup.generalLinearEquiv (ZMod 2) (Additive P)
  let ρ := ι.toMonoidHom.comp (U.subtype.comp N.subtype)
  have hρ : Function.Injective ρ := ι.injective.comp (U.subtype_injective.comp N.subtype_injective)
  obtain ⟨r,hr⟩ := exists_isPrimitivePrimeDivisor (k := 2*d) (by omega) (by omega)
  exact no_even_F4_of_rank_primitive_aut hp hd h (physical_label_dimension s) (by omega)
    (dvd_mul_left d 2) hr (hr.dvd.trans hAut) ρ hρ

end
end AdditiveDichotomyRebuild.NativePauliTransitiveCore
