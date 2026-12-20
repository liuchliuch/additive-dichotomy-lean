import AdditiveDichotomyRebuild.NativePauliRankThreeCoreDyadicCatalogInputs
import AdditiveDichotomyRebuild.NativePauliTransitiveCoreEvenG2
import AdditiveDichotomyRebuild.NativePauliTransitiveCoreEvenF4
import AdditiveDichotomyRebuild.NativePauliTransitiveCoreEvenE

/-! Two different orbit periods sharply constrain the field exponent
of even exceptional candidates in the split dyadic binary action. -/
namespace AdditiveDichotomyRebuild.NativePauliRankThreeCore

open Module CFSG.Timmesfeld CFSG.Blueprint CFSG.Open
open NativePauliTransitiveCore NativeBinaryGLCocycle
open CFSG.ComponentClassification.OuterAutomorphisms
open CFSG.HardMathSupport.Timmesfeld.OrthogonalGeneration
open scoped BigOperators

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

/-- The field exponent divides two as soon as both actual split orbit
periods occur among bounded torus exponents. -/
theorem field_dvd_two_of_split_period_pair {d f i j : ℕ} (hd : 3 ≤ d)
    (hf : 0 < f) (hi : 0 < i) (hj : 0 < j)
    (hfi : f*i ≤ 2*d) (hfj : f*j ≤ 2*d)
    (hiD : 2*(d-1) ∣ f*i) (hjD : d ∣ f*j) : f ∣ 2 := by
  obtain ⟨a,ha⟩ := hiD
  have ha0 : a ≠ 0 := by intro he; rw [he,mul_zero] at ha; exact (Nat.mul_pos hf hi).ne' ha
  have ha1 : a = 1 := by
    by_contra h
    have hb : 2 ≤ a := by omega
    have hle := Nat.mul_le_mul_left (2*(d-1)) hb
    rw [← ha,Nat.mul_two] at hle
    omega
  have hdiv₁ : f ∣ 2*(d-1) := by
    rw [ha1,mul_one] at ha
    exact ha ▸ dvd_mul_right f i
  obtain ⟨b,hb⟩ := hjD
  have hb0 : b ≠ 0 := by intro he; rw [he,mul_zero] at hb; exact (Nat.mul_pos hf hj).ne' hb
  have hb2 : b ≤ 2 := by
    by_contra! h
    have hle := Nat.mul_le_mul_left d h
    rw [← hb,Nat.mul_succ,Nat.mul_two] at hle
    omega
  have hdiv₂ : f ∣ 2*d := by
    rcases (show b = 1 ∨ b = 2 by omega) with h | h
    · rw [h,mul_one] at hb
      exact (hb ▸ dvd_mul_right f j).trans (dvd_mul_left d 2)
    · rw [h,Nat.mul_comm d 2] at hb
      exact hb ▸ dvd_mul_right f j
  have h := Nat.dvd_sub hdiv₂ hdiv₁
  rwa [show 2*d-2*(d-1)=2 by omega] at h

private theorem not_prime_dvd_two_power {q : ℕ} (hq : q.Prime) (h2 : q ≠ 2) (n : ℕ) :
    ¬ q ∣ 2^n := fun h => h2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h))

private theorem primitive_gt_period {q k : ℕ} (hk : 0 < k) (hq : IsPrimitivePrimeDivisor q k) : k < q := by
  let : Fact q.Prime := ⟨hq.prime⟩
  have h := ZMod.orderOf_dvd_card_sub_one (show (2:ZMod q) ≠ 0 from fun hz =>
    hq.ne_two hk ((Nat.prime_dvd_prime_iff_eq hq.prime Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 q).mp hz)))
  rw [primitive_binary_order hk hq] at h
  have hq2 := hq.prime.two_le
  have hle := Nat.le_of_dvd (by omega : 0 < q-1) h
  omega

/-- Any fixed list of positive torus degrees at most thirty fails the
two split orbit periods under the actual binary degree bound. -/
theorem no_fixed_even_model_of_split_period_pair {d f m : ℕ}
    (hd : 32 ≤ d) (hf : 0 < f) (hm : m ≤ 30) (hfm : f*m ≤ 2*d)
    (hS : ∃ i, 0 < i ∧ i ≤ m ∧ 2*(d-1) ∣ f*i)
    (hN : ∃ j, 0 < j ∧ j ≤ m ∧ d ∣ f*j) : False := by
  obtain ⟨i,hi,him,hiD⟩ := hS
  obtain ⟨j,hj,hjm,hjD⟩ := hN
  have hDiv := field_dvd_two_of_split_period_pair (by omega) hf hi hj
    ((Nat.mul_le_mul_left f him).trans hfm) ((Nat.mul_le_mul_left f hjm).trans hfm) hiD hjD
  have hf2 := Nat.le_of_dvd (by decide : 0 < 2) hDiv
  have hlow := Nat.le_of_dvd (Nat.mul_pos hf hi) hiD
  have hhigh := Nat.mul_le_mul hf2 (him.trans hm)
  omega

/-- Both primitive witnesses survive the actual scalar kernel. -/
theorem split_rank_three_primitive_pair_aut_of_small_ker {d : ℕ} (hd : 16 ≤ d)
    (A : QuadraticForm (ZMod 2) (HyperbolicSpace d)) (hA : IsStdSpace true A d)
    (Q : Subgroup (HyperbolicLinear d)) (hO : Q ≤ TauCeti.QuadraticMap.orthogonalGroup A)
    (hT : ∀ x y : HyperbolicSpace d, x ≠ 0 → y ≠ 0 → A x = A y → ∃ g : Q, g.val x = y)
    (N : Subgroup Q) [N.Normal] (hC : Nat.card (MulAut.conjNormal (H := N)).ker ∣ 3) :
    (∃ r, IsPrimitivePrimeDivisor r (2*(d-1)) ∧ r ∣ Nat.card (MulAut N)) ∧
      ∃ q, IsPrimitivePrimeDivisor q d ∧ q ∣ Nat.card (MulAut N) := by
  classical
  let : Fintype Q := Fintype.ofFinite Q
  obtain ⟨r,hr,g,hg⟩ := exists_nearSinger_element_of_split_rank_three hd A hA Q hO hT
  have hrQ : r ∣ Nat.card Q := hg ▸ orderOf_dvd_natCard g
  have hrA := prime_dvd_conjugation_order_of_kernel_card_dvd_three N hC hr.prime
    (by have := primitive_gt_period (by omega) hr; omega) hrQ
  have hStd : IsStdSpace true A (d-1+1) := by rwa [show d-1+1=d by omega]
  have hNS : 2^d-1 ∣ Nat.card Q := by
    have h := sign_factor_dvd_card_of_nonsingular_transitive hStd Q.subtype
      (fun g x => TauCeti.QuadraticMap.mem_orthogonalGroup_iff.mp (hO g.property) x)
      (fun x y hx hy => hT x y (fun h => hx (h ▸ map_zero A)) (fun h => hy (h ▸ map_zero A))
        (((zero_or_one_zmod (A x)).resolve_left hx).trans
          ((zero_or_one_zmod (A y)).resolve_left hy).symm))
    simpa only [if_true, Nat.sub_add_cancel (by omega : 1 ≤ d)] using h
  obtain ⟨q,hq⟩ := exists_isPrimitivePrimeDivisor (k := d) (by omega) (by omega)
  exact ⟨⟨r,hr,hrA⟩,⟨q,hq,prime_dvd_conjugation_order_of_kernel_card_dvd_three N hC hq.prime
    (by have := primitive_gt_period (by omega) hq; omega) (hq.dvd.trans hNS)⟩⟩

/-- The two literal split orbit periods rule out G₂ and F₄ over every
even field, regardless of the order-three scalar kernel. -/
theorem no_even_G2_or_F4_of_split_period_pair {N V : Type} [Group N] [Finite N]
    [AddCommGroup V] [Module (ZMod 2) V] [Finite V]
    {d f r s : ℕ} (hd : 32 ≤ d) (hV : finrank (ZMod 2) V = 2*d)
    (ρ : N →* (V ≃ₗ[ZMod 2] V)) (hρ : Function.Injective ρ)
    (hr : IsPrimitivePrimeDivisor r (2*(d-1))) (hrA : r ∣ Nat.card (MulAut N))
    (hs : IsPrimitivePrimeDivisor s d) (hsA : s ∣ Nat.card (MulAut N)) :
    ¬ (LieModel N .G2 0 2 f ∨ LieModel N .F4 0 2 f) := by
  intro h
  rcases h with h | h
  · obtain ⟨hCard,hOut,hDim⟩ := even_g2_binary_order_data h hV ρ hρ
    have hf := h.admissible.2.1
    have period {q k : ℕ} (hk : d ≤ k) (hQ : IsPrimitivePrimeDivisor q k)
        (hAut : q ∣ Nat.card (MulAut N)) : ∃ i, 0 < i ∧ i ≤ 6 ∧ k ∣ f*i := by
      have hq := primitive_gt_period (by omega) hQ
      have hn := outer_prime_in_group hQ.prime (by
        rw [hOut]
        exact Nat.not_dvd_of_pos_of_lt hf (by omega)) hAut
      rw [hCard] at hn
      rcases hQ.prime.dvd_mul.mp hn with hn | hn
      · rcases hQ.prime.dvd_mul.mp hn with h2 | h6
        · exact (not_prime_dvd_two_power hQ.prime (hQ.ne_two (by omega)) (f*6)
            (by simpa only [pow_mul] using h2)).elim
        · exact ⟨6,by decide,le_rfl,(hQ.dvd_sub_one_iff (by omega) _).mp
            (by simpa only [pow_mul] using h6)⟩
      · exact ⟨2,by decide,by decide,(hQ.dvd_sub_one_iff (by omega) _).mp
          (by simpa only [pow_mul] using hn)⟩
    exact no_fixed_even_model_of_split_period_pair hd hf (by decide : 6 ≤ 30) (by omega)
      (period (by omega) hr hrA) (period le_rfl hs hsA)
  · obtain ⟨hCard,hOut,hDim⟩ := even_F4_binary_order_data h hV ρ hρ
    have hf := h.admissible.2.1
    have period {q k : ℕ} (hk : d ≤ k) (hQ : IsPrimitivePrimeDivisor q k)
        (hAut : q ∣ Nat.card (MulAut N)) : ∃ i, 0 < i ∧ i ≤ 12 ∧ k ∣ f*i := by
      have hq := primitive_gt_period (by omega) hQ
      have noPow := not_prime_dvd_two_power hQ.prime (hQ.ne_two (by omega))
      have hqO : ¬ q ∣ Nat.card (Outer N) := by
        intro hh
        rcases hQ.prime.dvd_mul.mp (hh.trans hOut) with h24 | hQf
        · exact (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 24) (by omega)) h24
        · rcases hQ.prime.dvd_mul.mp (hQ.prime.dvd_of_dvd_pow hQf) with hF | hqf
          · rcases hQ.prime.dvd_mul.mp hF with h2 | hPer
            · exact noPow _ h2
            · have h := (hQ.dvd_sub_one_iff (by omega) (f*2)).mp
                (by simpa only [pow_mul] using hPer)
              have := Nat.le_of_dvd (by omega : 0 < f*2) h
              omega
          · exact Nat.not_dvd_of_pos_of_lt hf (by omega) hqf
      have hN := outer_prime_in_group hQ.prime hqO hAut
      rw [hCard,ordF4] at hN
      rcases hQ.prime.dvd_mul.mp hN with hN | hi
      swap
      · exact ⟨2,by decide,by decide,(hQ.dvd_sub_one_iff (by omega) _).mp
          (by simpa only [pow_mul] using hi)⟩
      rcases hQ.prime.dvd_mul.mp hN with hN | hi
      swap
      · exact ⟨6,by decide,by decide,(hQ.dvd_sub_one_iff (by omega) _).mp
          (by simpa only [pow_mul] using hi)⟩
      rcases hQ.prime.dvd_mul.mp hN with hN | hi
      swap
      · exact ⟨8,by decide,by decide,(hQ.dvd_sub_one_iff (by omega) _).mp
          (by simpa only [pow_mul] using hi)⟩
      rcases hQ.prime.dvd_mul.mp hN with h2 | hi
      · exact (noPow (f*24) (by simpa only [pow_mul] using h2)).elim
      · exact ⟨12,by decide,le_rfl,(hQ.dvd_sub_one_iff (by omega) _).mp
          (by simpa only [pow_mul] using hi)⟩
    exact no_fixed_even_model_of_split_period_pair hd hf (by decide : 12 ≤ 30) (by omega)
      (period (by omega) hr hrA) (period le_rfl hs hsA)

/-- The ordinary E families have exact concrete order data reused from
the prime-width exclusions. Their dyadic contradiction uses both periods. -/
theorem no_even_ordinary_E_of_split_period_pair {N V : Type} [Group N] [Finite N]
    [AddCommGroup V] [Module (ZMod 2) V] [Finite V]
    {d f r s : ℕ} (hd : 32 ≤ d) (hV : finrank (ZMod 2) V = 2*d)
    (ρ : N →* (V ≃ₗ[ZMod 2] V)) (hρ : Function.Injective ρ)
    (hr : IsPrimitivePrimeDivisor r (2*(d-1))) (hrA : r ∣ Nat.card (MulAut N))
    (hs : IsPrimitivePrimeDivisor s d) (hsA : s ∣ Nat.card (MulAut N))
    {t : StatedLieTag} (ht : t = .E6 ∨ t = .E7 ∨ t = .E8) : ¬ LieModel N t 0 2 f := by
  intro h
  obtain ⟨m,c,u,D,hm,hmD,hD,_,hc,hc3,hNum,hOut⟩ := even_ordinary_E_binary_order_data ht h
  have hm12 : 12 ≤ m := by rcases hm with rfl | rfl | rfl <;> decide
  have hm30 : m ≤ 30 := by rcases hm with rfl | rfl | rfl <;> decide
  have hf := h.admissible.2.1
  have hfm : 12 ≤ f*m := by
    exact hm12.trans (by simpa only [one_mul] using Nat.mul_le_mul_right m hf)
  obtain ⟨q,hq⟩ := exists_isPrimitivePrimeDivisor (k := f*m) (by omega) (by omega)
  let : Fact q.Prime := ⟨hq.prime⟩
  have hqD : q ∣ (2^f)^m - 1 := by rw [← pow_mul]; exact hq.dvd
  have hqNum : q ∣ Nat.card N*c := hNum.symm ▸
    dvd_mul_of_dvd_right (hqD.trans
      (Finset.dvd_prod_of_mem (fun j : ℕ => (2^f)^j-1) hmD)) _
  have hqLarge := primitive_gt_period (by omega) hq
  have hqN := (hq.prime.dvd_mul.mp hqNum).resolve_right
    (Nat.not_dvd_of_pos_of_lt hc (by omega))
  have hqR : q ∣ Nat.card ρ.range := by
    rw [← Nat.card_congr (MonoidHom.ofInjective hρ).toEquiv]
    exact hqN
  have hdBound := CFSG.Quasithin.Background.Harris.IrreducibleModulesAndBounds.orderOf_two_le_finrank_of_dvd_card
    ρ.range (hq.ne_two (by omega)) hqR
  rw [primitive_binary_order (by omega) hq,hV] at hdBound
  have hf6 : 6*f ≤ d := by
    have hmF := Nat.mul_le_mul_left f hm12
    rw [Nat.mul_comm f 12] at hmF
    omega
  have period {p k : ℕ} (hk : d ≤ k) (hp : IsPrimitivePrimeDivisor p k)
      (hAut : p ∣ Nat.card (MulAut N)) : ∃ i, 0 < i ∧ i ≤ m ∧ k ∣ f*i := by
    have hpLarge := primitive_gt_period (by omega) hp
    have hpN := outer_prime_in_group hp.prime (fun hh =>
      Nat.not_dvd_of_pos_of_lt (by omega : 0 < 6*f) (by omega) (hh.trans hOut)) hAut
    have hProd := (hp.prime.dvd_mul.mp (hNum ▸ dvd_mul_of_dvd_left hpN c)).resolve_left
      (by rw [← pow_mul]; exact not_prime_dvd_two_power hp.prime (hp.ne_two (by omega)) _)
    obtain ⟨i,hi,hiD⟩ := ((Nat.prime_iff.mp hp.prime).dvd_finsetProd_iff _).mp hProd
    rw [← pow_mul] at hiD
    exact ⟨i,(hD i hi).1,(hD i hi).2,(hp.dvd_sub_one_iff (by omega) _).mp hiD⟩
  exact no_fixed_even_model_of_split_period_pair hd hf hm30 hdBound
    (period (by omega) hr hrA) (period le_rfl hs hsA)


end
end AdditiveDichotomyRebuild.NativePauliRankThreeCore
