import AdditiveDichotomyRebuild.NativePhysicalV4UnitaryDyadicOrder
import AdditiveDichotomyRebuild.NativePauliTransitiveCorePrimitiveRank
import AdditiveDichotomyRebuild.NativePauliTransitiveCoreEvenLinear
import AdditiveDichotomyRebuild.NativePauliTransitiveCoreEvenSymplectic
import CFSG.Timmesfeld.Orders.Exceptional
import CFSG.LieType.Chevalley.EvenTrialityAutomorphismNormalForm
import AdditiveDichotomyRebuild.NativePauliTransitiveCoreTwistedE6Outer
import CFSG.Timmesfeld.Orders.ExceptionalTwisted
import CFSG.LieType.Chevalley.OddExceptionalOuterTwoRank
import CFSG.LocalAnalysis.ComponentClassification.UnbalancedCatalogLargeReeModel
import CFSG.RankThree.SteinbergR3ELargeReeOrder
import AdditiveDichotomyRebuild.NativePauliTransitiveCoreOddPSL2
import CFSG.LieType.Ree.SuzukiOrder
import CFSG.LieType.Suzuki.SuzukiOuterCyclic

/-! The full dyadic binary period excludes the twisted even-characteristic
families through their actual orders and outer groups. -/
namespace AdditiveDichotomyRebuild.NativePhysicalV4Sector

open NativeBinaryGLCocycle NativePauliTransitiveCore Module
open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.Assembly.LowTwoRank CFSG.Open
open CFSG.LieType.Chevalley CFSG.Timmesfeld CFSG.Timmesfeld.Bang
open CFSG.ComponentClassification.OuterAutomorphisms
open CFSG.ComponentClassification.UnbalancedCatalog
open CFSG.LieType.Ree.ReeTag

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
local instance v4DyadicTwistedPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private theorem card_outer_even_triality {N : Type} [Group N] {f : ℕ}
    (h : ChevalleyExceptionalModel N .trialityD4 2 f) : Nat.card (Outer N) = 3*f := by
  obtain ⟨⟨-,hf,-⟩,K,_,_,hK,σ,hσ,⟨e⟩⟩ := h
  let σ' : K ≃+* K := RingEquiv.ofBijective σ
    ⟨σ.injective, Finite.surjective_of_injective σ.injective⟩
  obtain ⟨-, -, ⟨Θ,-,hsurj,hker,-⟩, -, hc, -, -, ⟨e'⟩⟩ :=
    even_triality_exact_automorphism_normal_form hf K hK σ' hσ
  rw [Nat.card_congr (equivalence (e.trans e')).toEquiv, ← hc]
  change Θ.ker = CFSG.ComponentClassification.OuterAutomorphisms.inner _ at hker
  exact Nat.card_congr
    ((QuotientGroup.quotientMulEquivOfEq hker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective Θ hsurj)).toEquiv

private theorem triality_prime_divides_binary_factor {f r : ℕ} (hr : r.Prime)
    (hr2 : r ≠ 2) (h : r ∣ CFSG.Open.ordTrialityD4 (2^f)) :
    ∃ i : ℕ, (i = 2 ∨ i = 6 ∨ i = 12) ∧ r ∣ 2^(f*i)-1 := by
  let q : ℕ := 2^f
  change r ∣ q^12*(q^8+q^4+1)*(q^6-1)*(q^2-1) at h
  rcases hr.dvd_mul.mp h with h | h
  · rcases hr.dvd_mul.mp h with h | h
    · rcases hr.dvd_mul.mp h with h | h
      · exact False.elim (hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp
          (hr.dvd_of_dvd_pow (hr.dvd_of_dvd_pow h))))
      · have h1 : 1 ≤ q^4 := Nat.one_le_pow _ _ Nat.one_le_two_pow
        have h2 : 1 ≤ q^12 := Nat.one_le_pow _ _ Nat.one_le_two_pow
        have hs : q^12-1 = (q^8+q^4+1)*(q^4-1) := by
          zify [h1,h2]
          ring
        exact ⟨12, Or.inr (Or.inr rfl), by
          rw [pow_mul, ← show q = 2^f from rfl, hs]
          exact dvd_mul_of_dvd_left h _⟩
    · exact ⟨6,Or.inr (Or.inl rfl),by simpa only [q,pow_mul] using h⟩
  · exact ⟨2,Or.inl rfl,by simpa only [q,pow_mul] using h⟩

private theorem card_largeRee_exact {N : Type} [Group N] {f : ℕ}
    (h : ReeTitsModel N .twistedF4 2 f) :
    Nat.card N = CFSG.Open.ordTwistedF4 (2 ^ f) := by
  have hS := large_Ree_model_Schreier N 2 f h
  obtain ⟨-, a, rfl, K, _, _, hK, ⟨e⟩⟩ := h
  let : Fintype K := Fintype.ofFinite K
  let : CharP K F4.prime := charP_of_card_eq_prime_pow (f := 2*a+1) (by
    rw [← Nat.card_eq_fintype_card, hK]
    rfl)
  obtain ⟨E⟩ := hS.2.2.2.2.2 a K rfl hK ⟨e⟩
  have hord := (CFSG.RankThree.LargeReeOrder.large_Ree_exact_native_order_and_prime_factor_exhaustion
    a K hK).1
  rw [Nat.card_congr E.toEquiv, hord, CFSG.Open.ordTwistedF4]
  set q := 2 ^ (2*a+1)
  have h1 : 1 ≤ q := Nat.one_le_two_pow
  have h2 : q ≤ q^2 := Nat.le_self_pow (by decide) q
  have h3 : q^2 ≤ q^4 := Nat.pow_le_pow_right (by omega) (by decide)
  have h4 : 1 ≤ q^4 := Nat.one_le_pow _ _ (by omega)
  zify [h1,h2,h3,h4]
  ring

private theorem primitive_index_dvd_of_largeRee_order {r e f : ℕ} (he : 0 < e)
    (hr : IsPrimitivePrimeDivisor r e)
    (h : r ∣ CFSG.Open.ordTwistedF4 (2^f)) : e ∣ 12*f := by
  let q : ℕ := 2^f
  change r ∣ q^12*(q^6+1)*(q^4-1)*(q^3+1)*(q-1) at h
  have hsub (j : ℕ) (hb : j ∣ 12) (h : r ∣ q^j-1) : e ∣ 12*f := by
    have hd := (hr.dvd_sub_one_iff he (f*j)).mp (by simpa only [q,pow_mul] using h)
    exact hd.trans (by simpa only [mul_comm f 12] using Nat.mul_dvd_mul_left f hb)
  have hadd (j : ℕ) (hb : 2*j ∣ 12) (h : r ∣ q^j+1) : e ∣ 12*f := by
    have hd := ((hr.dvd_add_one_iff he (f*j)).mp (by simpa only [q,pow_mul] using h)).1
    exact hd.trans (by
      simpa only [Nat.mul_left_comm 2 f j, ← Nat.mul_assoc, mul_comm f 12] using
        Nat.mul_dvd_mul_left f hb)
  rcases hr.prime.dvd_mul.mp h with h | h
  · rcases hr.prime.dvd_mul.mp h with h | h
    · rcases hr.prime.dvd_mul.mp h with h | h
      · rcases hr.prime.dvd_mul.mp h with h | h
        · exact False.elim (hr.ne_two he ((Nat.prime_dvd_prime_iff_eq hr.prime Nat.prime_two).mp
            (hr.prime.dvd_of_dvd_pow (hr.prime.dvd_of_dvd_pow h))))
        · exact hadd 6 (by decide) h
      · exact hsub 4 (by decide) h
    · exact hadd 3 (by decide) h
  · exact hsub 1 (by decide) (by simpa only [pow_one] using h)

/-- Dyadic widths exclude triality: the maximal actual binary period
is twelve times the field exponent. -/
theorem no_even_triality_of_full_dyadic_primitive {N : Type} [Group N] [Finite N]
    {d f q : ℕ} (hd : 16 ≤ d) (hpow : ∃ a : ℕ, d = 2^a)
    (h : ChevalleyExceptionalModel N .trialityD4 2 f)
    (hq : IsPrimitivePrimeDivisor q (2*d)) (hAut : q ∣ Nat.card (MulAut N))
    (ρ : N →* HyperbolicLinear d) (hρ : Function.Injective ρ) : False := by
  have hf := h.1.2.1
  have hcard : Nat.card N = ordTrialityD4 (2^f) := card_chevalleyExceptionalModel_two h
  let Q := (2:ℕ)^f
  have h1 : 1 ≤ Q^4 := Nat.one_le_pow _ _ Nat.one_le_two_pow
  have h2 : 1 ≤ Q^12 := Nat.one_le_pow _ _ Nat.one_le_two_pow
  have hFact : Q^12-1 = (Q^8+Q^4+1)*(Q^4-1) := by
    zify [h1,h2]
    ring
  obtain ⟨r,hr⟩ := exists_isPrimitivePrimeDivisor (k := 12*f) (by omega) (by omega)
  have hrC : r ∣ Q^8+Q^4+1 := by
    have hrFact : r ∣ Q^12-1 := by
      change r ∣ (2^f)^12-1
      simpa only [pow_mul,Nat.mul_comm 12 f] using hr.dvd
    rw [hFact] at hrFact
    apply (hr.prime.dvd_mul.mp hrFact).resolve_right
    intro hsmall
    have hh : r ∣ 2^(4*f)-1 := by simpa only [Q,← pow_mul,Nat.mul_comm f 4] using hsmall
    have hdiv := (hr.dvd_sub_one_iff (by omega) _).mp hh
    exact (Nat.not_dvd_of_pos_of_lt (by omega : 0 < 4*f) (by omega : 4*f < 12*f)) hdiv
  have hrN : r ∣ Nat.card N := by
    change r ∣ Q^8+Q^4+1 at hrC
    rw [hcard,ordTrialityD4]
    apply dvd_mul_of_dvd_left
    apply dvd_mul_of_dvd_left
    exact dvd_mul_of_dvd_right hrC _
  have hDim := primitive_order_period_le_binary_dimension (by omega) hr hrN ρ hρ
  have hLarge := primitive_prime_gt_binary_dimension (by omega : 0 < d) hq
  have hqN := outer_prime_in_group hq.prime
    (by rw [card_outer_even_triality h]; exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
    hAut
  rw [hcard] at hqN
  obtain ⟨j,hj,hqj⟩ := triality_prime_divides_binary_factor hq.prime (hq.ne_two (by omega)) hqN
  have hper := (hq.dvd_sub_one_iff (by omega) (f*j)).mp hqj
  have hlo := Nat.le_of_dvd (Nat.mul_pos (by omega : 0 < f) (by omega : 0 < j)) hper
  have hhi := Nat.mul_le_mul_left f (show j ≤ 12 by omega)
  have he : f*12 = 2*d := by omega
  exact no_odd_prime_dvd_full_dyadic_period hpow Nat.prime_three (by decide)
    (by decide : 3 ∣ 12) he

/-- The large Ree group has full binary period twelve times the field
exponent, which is impossible at a dyadic width. -/
theorem no_even_large_ree_of_full_dyadic_primitive {N : Type} [Group N] [Finite N]
    {d f q : ℕ} (hd : 16 ≤ d) (hpow : ∃ a : ℕ, d = 2^a)
    (h : ReeTitsModel N .twistedF4 2 f)
    (hq : IsPrimitivePrimeDivisor q (2*d)) (hAut : q ∣ Nat.card (MulAut N))
    (ρ : N →* HyperbolicLinear d) (hρ : Function.Injective ρ) : False := by
  obtain ⟨-,hf,-,-,hOut,-,-⟩ := large_Ree_model_field_outer_group_and_inner_involutions N 2 f h
  have hcard := card_largeRee_exact h
  obtain ⟨r,hr⟩ := exists_isPrimitivePrimeDivisor (k := 12*f) (by omega) (by omega)
  have hrPlus : r ∣ 2^(6*f)+1 := (hr.dvd_add_one_iff (by omega) _).mpr ⟨by
    rw [show 2*(6*f) = 12*f by omega],Nat.not_dvd_of_pos_of_lt (by omega) (by omega)⟩
  have hrN : r ∣ Nat.card N := by
    rw [hcard,ordTwistedF4]
    apply dvd_mul_of_dvd_left
    apply dvd_mul_of_dvd_left
    apply dvd_mul_of_dvd_left
    apply dvd_mul_of_dvd_right
    simpa only [pow_mul,Nat.mul_comm 6 f] using hrPlus
  have hDim := primitive_order_period_le_binary_dimension (by omega) hr hrN ρ hρ
  have hLarge := primitive_prime_gt_binary_dimension (by omega : 0 < d) hq
  have hqN := outer_prime_in_group hq.prime
    (by rw [hOut]; exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)) hAut
  rw [hcard] at hqN
  have hper := primitive_index_dvd_of_largeRee_order (by omega) hq hqN
  have hLow := Nat.le_of_dvd (by omega : 0 < 12*f) hper
  have heq : f*12 = 2*d := by omega
  exact no_odd_prime_dvd_full_dyadic_period hpow Nat.prime_three (by decide)
    (by decide : 3 ∣ 12) heq

/-- For a genuine Suzuki model the full period is four times an odd
field exponent at least three, incompatible with dyadic dimension. -/
theorem no_suzuki_of_full_dyadic_primitive {N : Type} [Group N] [Finite N]
    {d f q : ℕ} (hd : 16 ≤ d) (hpow : ∃ a : ℕ, d = 2^a)
    (h : SuzukiModel N 2 f)
    (hq : IsPrimitivePrimeDivisor q (2*d)) (hAut : q ∣ Nat.card (MulAut N))
    (ρ : N →* HyperbolicLinear d) (hρ : Function.Injective ρ) : False := by
  have hOut := (CFSG.LieType.Suzuki.Suzuki_model_and_perfect_cover_outer_cyclicity.{0}
    N 2 f h).1.2.1
  obtain ⟨-,a,ha,K,hK,hFin,rfl,hcard,⟨e⟩⟩ := h
  let : Field K := hK
  let : Finite K := hFin
  let f := 2*a+1
  have hf : 3 ≤ f := by omega
  have hodd : Odd f := ⟨a,rfl⟩
  have hOrd : Nat.card N = (2^f)^2*(2^f-1)*((2^f)^2+1) := by
    rw [Nat.card_congr e.toEquiv,CFSG.LieType.Ree.suzuki_order hcard]
  obtain ⟨r,hr⟩ := exists_isPrimitivePrimeDivisor (k := 4*f) (by omega) (by omega)
  have hrPlus : r ∣ 2^(2*f)+1 := (hr.dvd_add_one_iff (by omega) _).mpr ⟨by
    rw [show 2*(2*f) = 4*f by omega], Nat.not_dvd_of_pos_of_lt (by omega) (by omega)⟩
  have hrN : r ∣ Nat.card N := by
    rw [hOrd]
    exact dvd_mul_of_dvd_right (by simpa only [pow_mul,Nat.mul_comm 2 f] using hrPlus) _
  have hDim := primitive_order_period_le_binary_dimension (by omega) hr hrN ρ hρ
  have hLarge := primitive_prime_gt_binary_dimension (by omega : 0 < d) hq
  have hqN := outer_prime_in_group hq.prime
    (fun hD => (Nat.not_dvd_of_pos_of_lt (by omega : 0 < f) (by omega : f < q))
      (hD.trans hOut)) hAut
  rw [hOrd] at hqN
  have hsub : ¬ q ∣ 2^f-1 := by
    intro hqf
    have hn := (hq.dvd_sub_one_iff (by omega) _).mp hqf
    exact (Nat.not_dvd_of_pos_of_lt (by omega : 0 < f) (by omega : f < 2*d)) hn
  have hpow' : ¬ q ∣ (2^f)^2 := fun hv =>
    (hq.ne_two (by omega)) ((Nat.prime_dvd_prime_iff_eq hq.prime Nat.prime_two).mp
      (hq.prime.dvd_of_dvd_pow (hq.prime.dvd_of_dvd_pow hv)))
  have hqPlus := (hq.prime.dvd_mul.mp hqN).resolve_left fun h =>
    ((hq.prime.dvd_mul.mp h).resolve_right hsub |> hpow')
  rw [← pow_mul,Nat.mul_comm f 2] at hqPlus
  have hper := ((hq.dvd_add_one_iff (by omega) _).mp hqPlus).1
  have hLow := Nat.le_of_dvd (by omega : 0 < 2*(2*f)) hper
  have hEq : d = 2*f := by omega
  obtain ⟨b,hb⟩ := hpow
  have hfD : f ∣ 2^b := ⟨2,hb.symm.trans (hEq.trans (Nat.mul_comm 2 f))⟩
  obtain ⟨j,_,hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hfD
  have hj₀ : j ≠ 0 := by intro hz; rw [hz,pow_zero] at hj; omega
  exact (Nat.not_even_iff_odd.mpr hodd) (hj.symm ▸ (Nat.even_pow' hj₀).mpr even_two)

/-- In the twisted E₆ model the maximal binary period is eighteen
times the field exponent. -/
theorem no_even_twisted_E6_of_full_dyadic_primitive {N : Type} [Group N] [Finite N]
    {d f q : ℕ} (hd : 16 ≤ d) (hpow : ∃ a : ℕ, d = 2^a)
    (hmodel : LieModel N .twistedE6 0 2 f)
    (hq : IsPrimitivePrimeDivisor q (2*d)) (hAut : q ∣ Nat.card (MulAut N))
    (ρ : N →* HyperbolicLinear d) (hρ : Function.Injective ρ) : False := by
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
  have hDim := primitive_order_period_le_binary_dimension (by omega) hr hrN ρ hρ
  have hLarge := primitive_prime_gt_binary_dimension (by omega : 0 < d) hq
  have hpOut : ¬ q ∣ Nat.card (Outer N) := by
    obtain ⟨K,hField,hFinite,σ,hK,_,⟨e⟩⟩ :=
      exists_mulEquiv_graphFixedRootGroup_card .E6 Nat.prime_two hf model
    let : Field K := hField
    let : Finite K := hFinite
    have hK' : Nat.card K = 2^(2*f) := by
      change Nat.card K = (2^f)^2 at hK
      rw [hK,← pow_mul,Nat.mul_comm f 2]
    let : CharP K 2 := CFSG.LocalAnalysis.ComponentInitial.finite_field_prime_power_characteristic
      Nat.prime_two (by omega) hK'
    rw [Nat.card_congr (equivalence e).toEquiv]
    exact no_large_primitive_prime_outside_twisted_E6 σ hK' (by omega)
      (by omega) hq
  have hqN := outer_prime_in_group hq.prime hpOut hAut
  have hqNum := dvd_mul_of_dvd_left hqN c
  rw [hNumerator] at hqNum
  have noMinus {j : ℕ} (hj : 0 < j) (hj' : j ≤ 12) : ¬ q ∣ Q^j-1 := by
    intro hh
    have hh' : q ∣ 2^(f*j)-1 := by simpa only [Q,pow_mul] using hh
    have hper := (hq.dvd_sub_one_iff (by omega) _).mp hh'
    have hlo := Nat.le_of_dvd (Nat.mul_pos (by omega) hj) hper
    have hhi := Nat.mul_le_mul_left f hj'
    omega
  have noPlus {j : ℕ} (hj : 0 < j) (hj' : j ≤ 5) : ¬ q ∣ Q^j+1 := by
    intro hh
    have hh' : q ∣ 2^(f*j)+1 := by simpa only [Q,pow_mul] using hh
    have hper := ((hq.dvd_add_one_iff (by omega) _).mp hh').1
    have hjPos := Nat.mul_pos (by omega : 0 < f) hj
    have hlo := Nat.le_of_dvd (by omega : 0 < 2*(f*j)) hper
    have hhi := Nat.mul_le_mul_left f hj'
    omega
  change q ∣ Q^36*(Q^12-1)*(Q^9+1)*(Q^8-1)*(Q^6-1)*(Q^5+1)*(Q^2-1) at hqNum
  have h2 := (hq.prime.dvd_mul.mp hqNum).resolve_right (noMinus (j := 2) (by decide) (by decide))
  have h5 := (hq.prime.dvd_mul.mp h2).resolve_right (noPlus (j := 5) (by decide) (by decide))
  have h6 := (hq.prime.dvd_mul.mp h5).resolve_right (noMinus (j := 6) (by decide) (by decide))
  have h8 := (hq.prime.dvd_mul.mp h6).resolve_right (noMinus (j := 8) (by decide) (by decide))
  have h9 := (hq.prime.dvd_mul.mp h8).resolve_left (fun hh =>
    (hq.prime.dvd_mul.mp hh).elim
      (fun hh => (hq.ne_two (by omega)) ((Nat.prime_dvd_prime_iff_eq hq.prime Nat.prime_two).mp
        (hq.prime.dvd_of_dvd_pow (hq.prime.dvd_of_dvd_pow hh))))
      (noMinus (j := 12) (by decide) (by decide)))
  change q ∣ (2^f)^9+1 at h9
  rw [← pow_mul] at h9
  have hper := ((hq.dvd_add_one_iff (by omega) _).mp h9).1
  have hLow := Nat.le_of_dvd (by omega : 0 < 2*(f*9)) hper
  have heq : f*18 = 2*d := by omega
  exact no_odd_prime_dvd_full_dyadic_period hpow Nat.prime_three (by decide)
    (by decide : 3 ∣ 18) heq

end
end AdditiveDichotomyRebuild.NativePhysicalV4Sector
