import AdditiveDichotomyRebuild.NativePauliRankThreeCoreDyadicExceptional
import AdditiveDichotomyRebuild.NativePauliTransitiveCoreEvenTriality
import AdditiveDichotomyRebuild.NativePauliTransitiveCoreLargeRee
import AdditiveDichotomyRebuild.NativePauliTransitiveCoreEvenTwistedE6

/-! The two actual split periods also exclude the three remaining
twisted even exceptional families. -/
namespace AdditiveDichotomyRebuild.NativePauliRankThreeCore

open CFSG.Blueprint CFSG.Open CFSG.Timmesfeld CFSG.LieType.Chevalley
open CFSG.Blueprint.Chevalley CFSG.Assembly.LowTwoRank
open CFSG.ComponentClassification.UnbalancedCatalog
open CFSG.ComponentClassification.OuterAutomorphisms
open CFSG.LocalAnalysis.ComponentInitial
open NativePauliTransitiveCore
open scoped BigOperators

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

private theorem primitive_gt_dyadic_period {q e : ℕ} (he : 0 < e)
    (h : IsPrimitivePrimeDivisor q e) : e < q := by
  let : Fact q.Prime := ⟨h.prime⟩
  have hq : (2:ZMod q) ≠ 0 := fun hz =>
    h.ne_two he ((Nat.prime_dvd_prime_iff_eq h.prime Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 q).mp hz))
  have hd := ZMod.orderOf_dvd_card_sub_one hq
  rw [primitive_binary_order he h] at hd
  have hp := h.prime.two_le
  have hle := Nat.le_of_dvd (by omega : 0 < q-1) hd
  omega

/-- A triality model cannot supply both periods. The factor
`q^8+q^4+1` supplies the degree-twelve primitive directly. -/
theorem no_even_triality_of_split_period_pair {N : Type} [Group N] [Finite N]
    {d f r s : ℕ} (hd : 32 ≤ d) (hSp : Nat.card N ∣ Nat.card (StatedSp d (ZMod 2)))
    (h : ChevalleyExceptionalModel N .trialityD4 2 f)
    (hr : IsPrimitivePrimeDivisor r (2*(d-1))) (hrA : r ∣ Nat.card (MulAut N))
    (hs : IsPrimitivePrimeDivisor s d) (hsA : s ∣ Nat.card (MulAut N)) : False := by
  have hf := h.1.2.1
  have hCard : Nat.card N = ordTrialityD4 (2^f) := card_chevalleyExceptionalModel_two h
  let Q : ℕ := 2^f
  obtain ⟨u,hu⟩ := exists_isPrimitivePrimeDivisor (k := 12*f) (by omega) (by omega)
  have hFac : Q^12-1 = (Q^8+Q^4+1)*(Q^4-1) := by
    have h1 : 1 ≤ Q^4 := Nat.one_le_pow _ _ Nat.one_le_two_pow
    have h2 : 1 ≤ Q^12 := Nat.one_le_pow _ _ Nat.one_le_two_pow
    zify [h1,h2]
    ring
  have huD : u ∣ Q^12-1 := by
    change u ∣ (2^f)^12-1
    rw [← pow_mul,Nat.mul_comm f 12]
    exact hu.dvd
  have huNot : ¬ u ∣ Q^4-1 := by
    intro h
    exact hu.2.2 (f*4) (by omega) (by omega) (by simpa only [Q,pow_mul] using h)
  have huFac := (hu.prime.dvd_mul.mp (hFac ▸ huD)).resolve_right huNot
  have huN : u ∣ Nat.card N := by
    rw [hCard,ordTrialityD4]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right huFac _) _) _
  have hfD := primitive_even_index_le (by omega) hu (huN.trans hSp)
  have hOut := card_outer_even_triality h
  have period {q e : ℕ} (he : d ≤ e) (hq : IsPrimitivePrimeDivisor q e)
      (hqA : q ∣ Nat.card (MulAut N)) : ∃ j, 0 < j ∧ j ≤ 12 ∧ e ∣ f*j := by
    have hlarge := primitive_gt_dyadic_period (by omega) hq
    have hqN := outer_prime_in_group hq.prime (by
      rw [hOut]
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)) hqA
    rw [hCard] at hqN
    obtain ⟨j,hj,hqj⟩ := triality_prime_divides_binary_factor hq.prime (hq.ne_two (by omega)) hqN
    exact ⟨j,by rcases hj with rfl | rfl | rfl <;> decide,
      by rcases hj with rfl | rfl | rfl <;> decide,(hq.dvd_sub_one_iff (by omega) _).mp hqj⟩
  exact no_fixed_even_model_of_split_period_pair hd hf (by decide : 12 ≤ 30) (by omega)
    (period (by omega) hr hrA) (period le_rfl hs hsA)

/-- The large Ree order supplies periods only from its maximal degree
twelve, which contradicts the split orbit pair. -/
theorem no_even_largeRee_of_split_period_pair {N : Type} [Group N] [Finite N]
    {d f r s : ℕ} (hd : 32 ≤ d) (hSp : Nat.card N ∣ Nat.card (StatedSp d (ZMod 2)))
    (h : ReeTitsModel N .twistedF4 2 f)
    (hr : IsPrimitivePrimeDivisor r (2*(d-1))) (hrA : r ∣ Nat.card (MulAut N))
    (hs : IsPrimitivePrimeDivisor s d) (hsA : s ∣ Nat.card (MulAut N)) : False := by
  obtain ⟨-,hf,-,-,hOuter,-,-⟩ :=
    large_Ree_model_field_outer_group_and_inner_involutions N 2 f h
  have hCard := card_largeRee_exact h
  obtain ⟨q,hq⟩ := exists_isPrimitivePrimeDivisor (k := 12*f) (by omega) (by omega)
  have hqPlus : q ∣ 2^(6*f)+1 := (hq.dvd_add_one_iff (by omega) _).mpr ⟨by
    rw [show 2*(6*f) = 12*f by omega],Nat.not_dvd_of_pos_of_lt (by omega) (by omega)⟩
  have hqN : q ∣ Nat.card N := by
    rw [hCard,ordTwistedF4]
    apply dvd_mul_of_dvd_left
    apply dvd_mul_of_dvd_left
    apply dvd_mul_of_dvd_left
    apply dvd_mul_of_dvd_right
    simpa only [pow_mul,Nat.mul_comm 6 f] using hqPlus
  have hDim := primitive_even_index_le (by omega) hq (hqN.trans hSp)
  have period {u e : ℕ} (he : d ≤ e) (hu : IsPrimitivePrimeDivisor u e)
      (huA : u ∣ Nat.card (MulAut N)) : ∃ i, 0 < i ∧ i ≤ 12 ∧ e ∣ f*i := by
    have hLarge := primitive_gt_dyadic_period (by omega) hu
    have huN := outer_prime_in_group hu.prime (by
      rw [hOuter]
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)) huA
    rw [hCard] at huN
    exact ⟨12,by decide,le_rfl,by
      simpa only [Nat.mul_comm 12 f] using primitive_index_dvd_of_largeRee_order (by omega) hu huN⟩
  exact no_fixed_even_model_of_split_period_pair hd (by omega : 0 < f) (by decide : 12 ≤ 30) (by omega)
    (period (by omega) hr hrA) (period le_rfl hs hsA)

/-- Twisted E₆ has maximal period eighteen times the field exponent:
the top primitive lies in the signed degree-nine factor. -/
theorem no_even_twisted_E6_of_split_period_pair {N : Type} [Group N] [Finite N]
    {d f r s : ℕ} (hd : 32 ≤ d) (hSp : Nat.card N ∣ Nat.card (StatedSp d (ZMod 2)))
    (h : ChevalleyExceptionalModel N .twistedE6 2 f)
    (hr : IsPrimitivePrimeDivisor r (2*(d-1))) (hrA : r ∣ Nat.card (MulAut N))
    (hs : IsPrimitivePrimeDivisor s d) (hsA : s ∣ Nat.card (MulAut N)) : False := by
  have hf := h.1.2.1
  let Q := (2 : ℕ)^f
  let W := Q^36*(Q^12-1)*(Q^9+1)*(Q^8-1)*(Q^6-1)*(Q^5+1)*(Q^2-1)
  let c := Nat.gcd 3 (Q+1)
  have numDvd {r : ℕ} (hr : r ∣ Q^9+1) : r ∣ W :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hr _) _) _) _) _
  have hcW : c ∣ W := numDvd ((Nat.gcd_dvd_right 3 (Q+1)).trans (by
    simpa using (by decide : Odd 9).nat_add_dvd_pow_add_pow Q 1))
  have hCard := CFSG.Timmesfeld.ExceptionalOrders.card_of_twistedChevalleyModel_E6_two hf h.2
  have hNum : Nat.card N*c = W := by
    rw [hCard]
    exact Nat.div_mul_cancel hcW
  obtain ⟨q,hq⟩ := exists_isPrimitivePrimeDivisor (k := 18*f) (by omega) (by omega)
  have hq9 : q ∣ Q^9+1 := by
    change q ∣ (2^f)^9+1
    rw [← pow_mul]
    exact (hq.dvd_add_one_iff (by omega) _).mpr
      ⟨by rw [show 2*(f*9)=18*f by omega],Nat.not_dvd_of_pos_of_lt (by omega) (by omega)⟩
  have hqLarge := primitive_gt_dyadic_period (by omega) hq
  have hcpos : 0 < c := Nat.gcd_pos_of_pos_left _ (by decide)
  have hc3 : c ≤ 3 := Nat.gcd_le_left _ (by decide)
  have hqN := (hq.prime.dvd_mul.mp (hNum.symm ▸ numDvd hq9)).resolve_right
    (Nat.not_dvd_of_pos_of_lt hcpos (by omega))
  have hDim := primitive_even_index_le (by omega) hq (hqN.trans hSp)
  obtain ⟨K,hField,hFinite,σ,hK,_,⟨E⟩⟩ :=
    exists_mulEquiv_graphFixedRootGroup_card .E6 Nat.prime_two hf h.2
  let : Field K := hField
  let : Finite K := hFinite
  have hK' : Nat.card K = 2^(2*f) := by
    change Nat.card K = (2^f)^2 at hK
    rw [hK,← pow_mul,Nat.mul_comm f 2]
  let : CharP K 2 := finite_field_prime_power_characteristic Nat.prime_two (by omega) hK'
  have period {u e : ℕ} (he : d ≤ e) (hu : IsPrimitivePrimeDivisor u e)
      (huA : u ∣ Nat.card (MulAut N)) : ∃ i, 0 < i ∧ i ≤ 18 ∧ e ∣ f*i := by
    have hLarge := primitive_gt_dyadic_period (by omega) hu
    have hOut : ¬ u ∣ Nat.card (Outer N) := by
      rw [Nat.card_congr (equivalence E).toEquiv]
      exact no_large_primitive_prime_outside_twisted_E6 σ hK' (by omega) (by omega) hu
    have huN := outer_prime_in_group hu.prime hOut huA
    have huNum : u ∣ W := hNum ▸ dvd_mul_of_dvd_left huN c
    have subDeg (j : ℕ) (hj : 0 < j) (hj18 : j ≤ 18) (hjD : u ∣ Q^j-1) :
        ∃ i, 0 < i ∧ i ≤ 18 ∧ e ∣ f*i :=
      ⟨j,hj,hj18,(hu.dvd_sub_one_iff (by omega) _).mp (by
        simpa only [Q,pow_mul] using hjD)⟩
    have plusDeg (j : ℕ) (hj : 0 < j) (hj18 : 2*j ≤ 18) (hjD : u ∣ Q^j+1) :
        ∃ i, 0 < i ∧ i ≤ 18 ∧ e ∣ f*i := by
      have hper := ((hu.dvd_add_one_iff (by omega) (f*j)).mp
        (by simpa only [Q,pow_mul] using hjD)).1
      exact ⟨2*j,by omega,hj18,by simpa only [Nat.mul_left_comm 2 f j] using hper⟩
    rcases hu.prime.dvd_mul.mp huNum with huNum | h2
    swap
    · exact subDeg 2 (by decide) (by decide) h2
    rcases hu.prime.dvd_mul.mp huNum with huNum | h5
    swap
    · exact plusDeg 5 (by decide) (by decide) h5
    rcases hu.prime.dvd_mul.mp huNum with huNum | h6
    swap
    · exact subDeg 6 (by decide) (by decide) h6
    rcases hu.prime.dvd_mul.mp huNum with huNum | h8
    swap
    · exact subDeg 8 (by decide) (by decide) h8
    rcases hu.prime.dvd_mul.mp huNum with huNum | h9
    swap
    · exact plusDeg 9 (by decide) (by decide) h9
    rcases hu.prime.dvd_mul.mp huNum with hPow | h12
    · exact ((hu.ne_two (by omega)) ((Nat.prime_dvd_prime_iff_eq hu.prime Nat.prime_two).mp
        (hu.prime.dvd_of_dvd_pow (hu.prime.dvd_of_dvd_pow hPow)))).elim
    · exact subDeg 12 (by decide) (by decide) h12
  exact no_fixed_even_model_of_split_period_pair hd hf (by decide : 18 ≤ 30) (by omega)
    (period (by omega) hr hrA) (period le_rfl hs hsA)

end
end AdditiveDichotomyRebuild.NativePauliRankThreeCore
