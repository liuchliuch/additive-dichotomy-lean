import AdditiveDichotomyRebuild.NativePhysicalV4UnitaryFactorPeriod
import AdditiveDichotomyRebuild.NativePauliTransitiveCoreEvenSymplectic

/-! Order and binary degree reductions for the dyadic transitive case.
The largest period visible in an actual factor must fill the binary
action when its full primitive period survives in the inner group. -/
namespace AdditiveDichotomyRebuild.NativePhysicalV4Sector

open NativeBinaryGLCocycle NativePauliTransitiveCore Module
open CFSG.Timmesfeld
open CFSG.Quasithin.Background.Harris.IrreducibleModulesAndBounds
open CFSG.ComponentClassification.OuterAutomorphisms (Outer)
open scoped BigOperators

noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

theorem primitive_prime_gt_period {r k : ℕ} (hk : 0 < k)
    (hr : IsPrimitivePrimeDivisor r k) : k < r := by
  let : Fact r.Prime := ⟨hr.prime⟩
  have hne : (2 : ZMod r) ≠ 0 := by
    intro he
    have hd := (ZMod.natCast_eq_zero_iff 2 r).mp he
    exact (hr.ne_two hk) ((Nat.prime_dvd_prime_iff_eq hr.prime Nat.prime_two).mp hd)
  have hh := ZMod.orderOf_dvd_card_sub_one hne
  rw [orderOf_two_of_primitive_prime hk hr] at hh
  have := hr.prime.two_le
  have hle := Nat.le_of_dvd (by omega : 0 < r-1) hh
  omega

/-- Any actual primitive element in a faithfully embedded group bounds
its binary period by the ambient binary dimension. -/
theorem primitive_order_period_le_binary_dimension
    {N : Type} [Group N] [Finite N] {d r k : ℕ}
    (hk : 0 < k) (hr : IsPrimitivePrimeDivisor r k) (hN : r ∣ Nat.card N)
    (ρ : N →* HyperbolicLinear d) (hρ : Function.Injective ρ) : k ≤ 2*d := by
  let : Fact r.Prime := ⟨hr.prime⟩
  let : Finite (HyperbolicSpace d) := Module.finite_of_finite (ZMod 2)
  have hR : r ∣ Nat.card ρ.range := by
    rw [← Nat.card_congr (MonoidHom.ofInjective hρ).toEquiv]
    exact hN
  have hV : finrank (ZMod 2) (HyperbolicSpace d) = 2*d := by
    rw [Module.finrank_prod]
    simp [BinarySpace,two_mul]
  have hb := orderOf_two_le_finrank_of_dvd_card ρ.range (hr.ne_two hk) hR
  rwa [orderOf_two_of_primitive_prime hk hr,hV] at hb

/-- The period of a primitive prime dividing a positive dyadic dimension
cannot have a proper odd prime divisor. -/
theorem no_odd_prime_dvd_full_dyadic_period {d m f p : ℕ}
    (hd : ∃ a : ℕ, d = 2^a) (hp : p.Prime) (hp₂ : p ≠ 2)
    (hpM : p ∣ m) (he : f*m = 2*d) : False := by
  obtain ⟨a,ha⟩ := hd
  have hh : p ∣ 2^(a+1) := by
    rw [pow_succ',← ha,← he]
    exact dvd_mul_of_dvd_right hpM f
  exact hp₂ (Nat.prime_eq_prime_of_dvd_pow hp Nat.prime_two hh)

/-- The maximal cyclotomic degree in the displayed ordinary finite group
order fills the binary action once the actual primitive automorphism is
inner. The denominator bound certifies the genuine maximal period. -/
theorem ordinary_cyclotomic_rank_of_full_period
    {N : Type} [Group N] [Finite N] {d f m q c u : ℕ}
    (hd : 0 < d) (hf : 0 < f) (hm : 8 ≤ m) (hc : 0 < c) (hcm : c ≤ m)
    (D : Finset ℕ) (hmD : m ∈ D)
    (hDegrees : ∀ j ∈ D, 0 < j ∧ j ≤ m)
    (hCard : Nat.card N * c = (2^f)^u * ∏ j ∈ D, ((2^f)^j-1))
    (hq : IsPrimitivePrimeDivisor q (2*d))
    (hAut : q ∣ Nat.card (MulAut N))
    (hOuter : f*m ≤ 2*d → ¬ q ∣ Nat.card (Outer N))
    (ρ : N →* HyperbolicLinear d) (hρ : Function.Injective ρ) : f*m = 2*d := by
  have hfm : m ≤ f*m := calc
    m = 1 * m := (Nat.one_mul m).symm
    _ ≤ f*m := Nat.mul_le_mul_right m (show 1 ≤ f by omega)
  obtain ⟨r,hr⟩ := exists_isPrimitivePrimeDivisor (k := f*m) (by omega) (by omega)
  have hrd : r ∣ (2^f)^m-1 := by
    rw [← pow_mul]
    exact hr.dvd
  have hprod := hrd.trans (Finset.dvd_prod_of_mem (fun j => (2^f)^j-1) hmD)
  have hrc : r ∣ Nat.card N*c := by rw [hCard]; exact dvd_mul_of_dvd_right hprod _
  have hrl := primitive_prime_gt_period (by omega) hr
  have hrN := (hr.prime.dvd_mul.mp hrc).resolve_right
    (Nat.not_dvd_of_pos_of_lt hc (by omega))
  have hDim := primitive_order_period_le_binary_dimension (by omega) hr hrN ρ hρ
  have hqN := outer_prime_in_group hq.prime (hOuter hDim) hAut
  have hqC := dvd_mul_of_dvd_left hqN c
  rw [hCard] at hqC
  have hqProd := (hq.prime.dvd_mul.mp hqC).resolve_left fun hh =>
    hq.ne_two (by omega) ((Nat.prime_dvd_prime_iff_eq hq.prime Nat.prime_two).mp
      (hq.prime.dvd_of_dvd_pow (hq.prime.dvd_of_dvd_pow hh)))
  obtain ⟨j,hj,hqj⟩ := ((Nat.prime_iff.mp hq.prime).dvd_finsetProd_iff _).mp hqProd
  rw [← pow_mul] at hqj
  have hPer := (hq.dvd_sub_one_iff (by omega) (f*j)).mp hqj
  obtain ⟨hjpos,hjle⟩ := hDegrees j hj
  have hjLow := Nat.le_of_dvd (Nat.mul_pos hf hjpos) hPer
  have hjHigh := Nat.mul_le_mul_left f hjle
  omega

end
end AdditiveDichotomyRebuild.NativePhysicalV4Sector
