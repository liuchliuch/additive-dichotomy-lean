import AdditiveDichotomyRebuild.NativePauliTransitiveCorePrimitiveRank
import AdditiveDichotomyRebuild.NativePauliTransitiveCoreTwistedE6Outer
import CFSG.Timmesfeld.Orders.ExceptionalTwisted
import CFSG.LieType.Chevalley.OddExceptionalOuterTwoRank

/-! The actual prime-width Pauli socle excludes the characteristic-two
twisted E₆ family. -/
namespace AdditiveDichotomyRebuild.NativePauliTransitiveCore

open Module CFSG.Timmesfeld CFSG.Blueprint CFSG.Open
open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley
open CFSG.LocalAnalysis.ComponentInitial CFSG.ComponentClassification.OuterAutomorphisms
open CFSG.Quasithin.Background.Harris.IrreducibleModulesAndBounds
open GateSemantics NativeParityTranspositionTrace NativeParitySectorWireAction
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameBilinear
open NativeExtraspecialPauliFrameProjective NativePauliNormalizerTrace NativeParityPrimeCore
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2350000

theorem no_even_twisted_E6_of_rank_primitive_aut
    {N V : Type} [Group N] [Finite N] [AddCommGroup V] [Module (ZMod 2) V] [Finite V]
    {d f p k : ℕ} (hp : d.Prime) (hd : 3 < d) (hmodel : LieModel N .twistedE6 0 2 f)
    (hV : finrank (ZMod 2) V = 2*d)
    (hk : 0 < k) (hdk : d ∣ k) (hp' : IsPrimitivePrimeDivisor p k)
    (hAut : p ∣ Nat.card (MulAut N))
    (ρ : N →* (V ≃ₗ[ZMod 2] V)) (hρ : Function.Injective ρ) : False := by
  have hf := hmodel.admissible.2.1
  have model := (hmodel.chevalleyExceptionalModel (by decide)).2
  let Q := (2 : ℕ)^f
  let W := Q^36*(Q^12-1)*(Q^9+1)*(Q^8-1)*(Q^6-1)*(Q^5+1)*(Q^2-1)
  let c := Nat.gcd 3 (Q+1)
  have toNumerator {r : ℕ} (hr : r ∣ Q^9+1) : r ∣ W := by
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hr _) _) _) _) _
  have hcW : c ∣ W := by
    apply toNumerator
    exact (Nat.gcd_dvd_right 3 (Q+1)).trans (by
      simpa using (by decide : Odd 9).nat_add_dvd_pow_add_pow Q 1)
  have hcard := CFSG.Timmesfeld.ExceptionalOrders.card_of_twistedChevalleyModel_E6_two hf model
  have hNumerator : Nat.card N*c = W := by
    rw [hcard]
    exact Nat.div_mul_cancel hcW
  obtain ⟨r,hr⟩ := exists_isPrimitivePrimeDivisor (k := 18*f) (by omega) (by omega)
  let : Fact r.Prime := ⟨hr.prime⟩
  have hr9 : r ∣ Q^9+1 := by
    change r ∣ (2^f)^9+1
    rw [← pow_mul]
    apply (hr.dvd_add_one_iff (by omega) (f*9)).mpr
    exact ⟨by simpa only [show 2*(f*9) = 18*f by omega] using (dvd_rfl : 18*f ∣ 18*f),
      Nat.not_dvd_of_pos_of_lt (by omega : 0 < f*9) (by omega : f*9 < 18*f)⟩
  have hr0 : (2 : ZMod r) ≠ 0 := fun he =>
    hr.ne_two (by omega) ((Nat.prime_dvd_prime_iff_eq hr.prime Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 r).mp he))
  have horder := orderOf_two_of_primitive_prime (by omega) hr
  have hrSize := ZMod.orderOf_dvd_card_sub_one hr0
  rw [horder] at hrSize
  have hrSize' := Nat.le_of_dvd (by have := hr.prime.two_le; omega : 0 < r-1) hrSize
  have hcpos : 0 < c := Nat.gcd_pos_of_pos_left _ (by decide)
  have hcle : c ≤ 3 := Nat.gcd_le_left _ (by decide)
  have hrN : r ∣ Nat.card N := by
    have hdiv := toNumerator hr9
    rw [← hNumerator] at hdiv
    exact (hr.prime.dvd_mul.mp hdiv).resolve_right (Nat.not_dvd_of_pos_of_lt hcpos (by omega))
  have hRange : r ∣ Nat.card ρ.range := by
    rw [← Nat.card_congr (MonoidHom.ofInjective hρ).toEquiv]
    exact hrN
  have hLarge := orderOf_two_le_finrank_of_dvd_card ρ.range (hr.ne_two (by omega)) hRange
  rw [horder,hV] at hLarge
  have hfd : f < d := by omega
  have hd11 : 11 ≤ d := by
    by_contra h
    have hsmall : d = 9 ∨ d = 10 := by omega
    rcases hsmall with rfl | rfl
    · exact (by decide : ¬ Nat.Prime 9) hp
    · exact (by decide : ¬ Nat.Prime 10) hp
  have hp2 := hp'.ne_two hk
  have hpLarge := prime_gt_double_of_primitive_rank_order (hp.odd_of_ne_two (by omega)) hk hdk hp'
  have hdk' := Nat.le_of_dvd hk hdk
  have hpOut : ¬ p ∣ Nat.card (Outer N) := by
    obtain ⟨K,hField,hFinite,σ,hK,_,⟨e⟩⟩ :=
      exists_mulEquiv_graphFixedRootGroup_card .E6 Nat.prime_two hf model
    let : Field K := hField
    let : Finite K := hFinite
    have hK' : Nat.card K = 2^(2*f) := by
      change Nat.card K = (2^f)^2 at hK
      rw [hK,← pow_mul,Nat.mul_comm f 2]
    let : CharP K 2 := finite_field_prime_power_characteristic Nat.prime_two (by omega) hK'
    rw [Nat.card_congr (equivalence e).toEquiv]
    exact no_large_primitive_prime_outside_twisted_E6 σ hK' (by omega)
      (by omega) hp'
  have hP := outer_prime_in_group hp'.prime hpOut hAut
  have hPN := dvd_mul_of_dvd_left hP c
  rw [hNumerator] at hPN
  have noDegree {j : ℕ} (hj : 0 < j) (hj' : j ≤ 12) (hNot : j ≠ 11) :
      ¬ d ∣ f*j := by
    intro h
    have hjD := (hp.dvd_mul.mp h).resolve_left (Nat.not_dvd_of_pos_of_lt hf hfd)
    have hd12 := (Nat.le_of_dvd hj hjD).trans hj'
    have hdEq : d = 11 := by
      by_contra hh
      have hdEq : d = 12 := by omega
      exact (by decide : ¬ Nat.Prime 12) (hdEq ▸ hp)
    have hjEq : j = 12 := by have := Nat.le_of_dvd hj hjD; omega
    have hImpossible : (11 : ℕ) ∣ 12 := by simpa only [hdEq,hjEq] using hjD
    exact (by decide : ¬ (11:ℕ) ∣ 12) hImpossible
  have noMinus {j : ℕ} (hj : 0 < j) (hj' : j ≤ 12) (hNot : j ≠ 11) :
      ¬ p ∣ Q^j-1 := by
    intro h
    change p ∣ (2^f)^j-1 at h
    rw [← pow_mul] at h
    exact noDegree hj hj' hNot (hdk.trans
      ((hp'.dvd_sub_one_iff (by omega) (f*j)).mp h))
  have noPlus {j : ℕ} (hj : 0 < j) (hj' : j ≤ 12) (hNot : j ≠ 11) :
      ¬ p ∣ Q^j+1 := by
    intro h
    change p ∣ (2^f)^j+1 at h
    rw [← pow_mul] at h
    have hdiv := ((hp'.dvd_add_one_iff (by omega) (f*j)).mp h).1
    exact noDegree hj hj' hNot ((Nat.coprime_two_right.mpr (hp.odd_of_ne_two (by omega))).dvd_of_dvd_mul_left (hdk.trans hdiv))
  change p ∣ Q^36*(Q^12-1)*(Q^9+1)*(Q^8-1)*(Q^6-1)*(Q^5+1)*(Q^2-1) at hPN
  have h2 := (hp'.prime.dvd_mul.mp hPN).resolve_right (noMinus (j := 2) (by decide) (by decide) (by decide))
  have h5 := (hp'.prime.dvd_mul.mp h2).resolve_right (noPlus (j := 5) (by decide) (by decide) (by decide))
  have h6 := (hp'.prime.dvd_mul.mp h5).resolve_right (noMinus (j := 6) (by decide) (by decide) (by decide))
  have h8 := (hp'.prime.dvd_mul.mp h6).resolve_right (noMinus (j := 8) (by decide) (by decide) (by decide))
  have h9 := (hp'.prime.dvd_mul.mp h8).resolve_right (noPlus (j := 9) (by decide) (by decide) (by decide))
  have h12 := (hp'.prime.dvd_mul.mp h9).resolve_right (noMinus (j := 12) (by decide) (by decide) (by decide))
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp'.prime Nat.prime_two).mp
    (hp'.prime.dvd_of_dvd_pow (hp'.prime.dvd_of_dvd_pow h12)))

variable {P : Type} [CommGroup P] [Fintype P] [DecidableEq P]
  [Fact (∀ p : P, p*p=1)] [FiniteDimensional (ZMod 2) (Additive P)] {d : ℕ} {b : Bit}

/-- The actual simple normal Pauli socle cannot be an even-field
twisted E₆ group. -/
theorem actualPauli_prime_simple_socle_not_even_twisted_E6
    (s : System P (parityLabels (d+1) b)) (L : Subgroup (SectorUnitary d b)) [Fintype L]
    (hN : ∀ g : L, project (Unitary.toUnits g.val) ∈
      Subgroup.normalizer ((labelProjective s).range : Set _))
    (hperm : ∀ σ : Equiv.Perm (Fin (d+1)), parityWirePermutation b σ ∈ L)
    (hp : d.Prime) (hd : 3 < d)
    (hm : FiniteMoment.fourthMoment (fun g : L => g.val.val) = 2) :
    let U := (linearPauliAction s L hN).range
    ∃ N : Subgroup U, N.Normal ∧ IsSimpleGroup N ∧ ¬ IsMulCommutative N ∧
      ∀ f : ℕ, ¬ LieModel N .twistedE6 0 2 f := by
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
  exact no_even_twisted_E6_of_rank_primitive_aut hp hd h (physical_label_dimension s) (by omega)
    (dvd_mul_left d 2) hr (hr.dvd.trans hAut) ρ hρ

end
end AdditiveDichotomyRebuild.NativePauliTransitiveCore
