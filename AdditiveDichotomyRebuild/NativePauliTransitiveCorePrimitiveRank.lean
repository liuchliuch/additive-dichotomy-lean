import AdditiveDichotomyRebuild.NativePauliTransitiveCoreEvenLinear

/-! Primitive primes whose period is divisible by the odd label rank. -/
namespace AdditiveDichotomyRebuild.NativePauliTransitiveCore

open CFSG.Timmesfeld CFSG.Timmesfeld.Bang

/-- Both binary periods from odd-rank quadratic orbits force a prime
strictly larger than twice the rank. -/
theorem prime_gt_double_of_primitive_rank_order {d r e : ℕ}
    (hd : Odd d) (he : 0 < e) (hde : d ∣ e) (hr : IsPrimitivePrimeDivisor r e) :
    2*d < r := by
  let : Fact r.Prime := ⟨hr.prime⟩
  have hr2 := hr.ne_two he
  have hperiod := ZMod.orderOf_dvd_card_sub_one (two_ne_zero_zmod hr2)
  rw [primitive_binary_order he hr] at hperiod
  obtain ⟨a,ha⟩ := hr.prime.odd_of_ne_two hr2
  have h2 : 2 ∣ r-1 := ⟨a,by omega⟩
  have h := (Nat.coprime_two_right.mpr hd).mul_dvd_of_dvd_of_dvd (hde.trans hperiod) h2
  have := Nat.le_of_dvd (by have := hr.prime.two_le; omega : 0 < r-1) h
  omega

end AdditiveDichotomyRebuild.NativePauliTransitiveCore
