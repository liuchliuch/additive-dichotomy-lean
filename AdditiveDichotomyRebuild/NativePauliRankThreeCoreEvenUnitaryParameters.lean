import AdditiveDichotomyRebuild.NativePauliTransitiveCoreEvenLinear
import AdditiveDichotomyRebuild.NativePauliTransitiveCoreEvenSymplectic
import CFSG.Adapters.LieModelUnitaryOuter
import CFSG.ClassicalGroups.UnitaryFlag.OrderSylow

namespace AdditiveDichotomyRebuild.NativePauliRankThreeCore

open NativePauliTransitiveCore

open CFSG.Blueprint CFSG.Assembly.LowTwoRank CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.SymplecticFlag CFSG.ClassicalGroups.UnitaryFlag
open CFSG.ComponentClassification.OuterAutomorphisms (Outer)
open CFSG.Timmesfeld CFSG.Timmesfeld.Bang
open scoped BigOperators
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

private def unitaryFactor (q i : ℕ) : ℕ :=
  if Even i then q^i-1 else q^i+1

private theorem card_even_psu_mul {N : Type} [Group N] {n f : ℕ}
    (h : LieModel N .PSU n 2 f) (hn : 3 ≤ n) :
    Nat.card N * Nat.gcd n (2^f+1) =
      (2^f)^(n*(n-1)/2) * ∏ i ∈ Finset.Icc 2 n, unitaryFactor (2^f) i := by
  obtain ⟨-,K,fieldK,finiteK,hK,⟨e⟩⟩ := h.statedClassicalModel_of_ne_zero (by omega)
  let : Field K := fieldK
  let : Finite K := finiteK
  obtain ⟨-,hf,-,-⟩ := h.admissible
  have hU : UnitaryFieldData 2 f K := ⟨Nat.prime_two,hf,by rw [hK,← pow_mul,mul_comm]⟩
  obtain ⟨r, ε, hε, rfl⟩ : ∃ r ε, ε ≤ 1 ∧ n = 2*r+ε :=
    ⟨n/2,n%2,by omega,by omega⟩
  obtain ⟨R,hR⟩ := exists_isHypTransport hU (r := r) (ε := ε)
  let e' := e.trans ((hypProjTransport hU hR).trans (unitaryPSUEquiv hU (by omega))).symm
  rw [Nat.card_congr e'.toEquiv,← card_hypScalars (r := r) (ε := ε) hU (by omega),
    card_hypPSU_mul]
  apply Int.ofNat_injective
  change (Nat.card (hypSU hU r ε) : ℤ) = ((_ : ℕ) : ℤ)
  rw [(unitary_order_and_Sylow hU (by omega : 1 ≤ r) hε).2.2.2.2.2.1]
  push_cast
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : Even i
  · rw [unitaryFactor,ite_eq_left hi,hi.neg_one_pow,Nat.cast_sub (Nat.one_le_pow _ _ Nat.one_le_two_pow)]
    norm_num
  · rw [unitaryFactor,ite_eq_right hi,(Nat.not_even_iff_odd.mp hi).neg_one_pow,Nat.cast_add]
    push_cast
    ring

private theorem binary_square_sub_one (j : ℕ) :
    2^(2*j)-1 = (2^j-1)*(2^j+1) := by
  rw [mul_comm 2 j,pow_mul]
  have h1 : 1 ≤ (2:ℕ)^j := Nat.one_le_two_pow
  have h2 : 1 ≤ ((2:ℕ)^j)^2 := Nat.one_le_pow _ _ h1
  zify [h1,h2]
  ring

private theorem primitive_dvd_binary_plus {r k j : ℕ} (hk : 0 < k)
    (hr : IsPrimitivePrimeDivisor r k) (h : r ∣ 2^j+1) : k ∣ 2*j ∧ ¬ k ∣ j := by
  let : Fact r.Prime := ⟨hr.prime⟩
  have hz := (ZMod.natCast_eq_zero_iff (2^j+1) r).mpr h
  push_cast at hz
  have hminus : (2 : ZMod r)^j = -1 := eq_neg_of_add_eq_zero_left hz
  have hpow : (2 : ZMod r)^(2*j) = 1 := by rw [mul_comm 2 j,pow_mul,hminus]; ring
  have ho := primitive_binary_order hk hr
  refine ⟨ho ▸ orderOf_dvd_of_pow_eq_one hpow,?_⟩
  intro hkj
  obtain ⟨z,hz'⟩ := hkj
  have hplus : (2 : ZMod r)^j = 1 := by
    rw [hz',pow_mul,(dvd_two_pow_sub_one_iff k).mp hr.dvd,one_pow]
  have h2 : (2 : ZMod r) = 0 := by linear_combination hz - hplus
  exact Bang.two_ne_zero_zmod (hr.ne_two hk) h2

private theorem primitive_dvd_unitary_factor {r k f i : ℕ} (hk : 0 < k)
    (hr : IsPrimitivePrimeDivisor r k) (h : r ∣ unitaryFactor (2^f) i) :
    (Even i ∧ k ∣ f*i) ∨ (Odd i ∧ k ∣ 2*(f*i) ∧ ¬ k ∣ f*i) := by
  by_cases hi : Even i
  · rw [unitaryFactor,ite_eq_left hi,← pow_mul] at h
    exact Or.inl ⟨hi,(hr.dvd_sub_one_iff hk _).mp h⟩
  · rw [unitaryFactor,ite_eq_right hi,← pow_mul] at h
    exact Or.inr ⟨Nat.not_even_iff_odd.mp hi,primitive_dvd_binary_plus hk hr h⟩

private theorem primitive_dvd_some_unitary_factor {N : Type} [Group N] [Finite N]
    {n f r k : ℕ} (h : LieModel N .PSU n 2 f) (hn : 3 ≤ n)
    (hsmall : ¬ (n = 3 ∧ 2^f = 2)) (hk : 0 < k) (hr : IsPrimitivePrimeDivisor r k)
    (hAut : r ∣ Nat.card (MulAut N)) (houter : ¬r ∣ 2*f*Nat.gcd n (2^f+1)) :
    ∃ i ∈ Finset.Icc 2 n, r ∣ unitaryFactor (2^f) i := by
  have hd := outer_prime_in_group hr.prime (by rwa [h.card_outer_psu hn hsmall])
    hAut
  have hprod : r ∣ (2^f)^(n*(n-1)/2) * ∏ i ∈ Finset.Icc 2 n, unitaryFactor (2^f) i := by
    rw [← card_even_psu_mul h hn]
    exact dvd_mul_of_dvd_left hd _
  have hfactors := (hr.prime.dvd_mul.mp hprod).resolve_left (fun hh =>
    hr.ne_two hk ((Nat.prime_dvd_prime_iff_eq hr.prime Nat.prime_two).mp
      (hr.prime.dvd_of_dvd_pow (hr.prime.dvd_of_dvd_pow hh))))
  exact (hr.prime.prime.dvd_finsetProd_iff _).mp hfactors

private theorem primitive_index_lt_prime {r k : ℕ} (hk : 0 < k)
    (hr : IsPrimitivePrimeDivisor r k) : k < r := by
  let : Fact r.Prime := ⟨hr.prime⟩
  have hperiod := ZMod.orderOf_dvd_card_sub_one (Bang.two_ne_zero_zmod (hr.ne_two hk))
  rw [primitive_binary_order hk hr] at hperiod
  have := Nat.le_of_dvd (by have := hr.prime.two_le; omega : 0 < r-1) hperiod
  omega

private theorem unitary_outer_not_dvd {r f n q : ℕ} (hr : r.Prime)
    (hr2 : r ≠ 2) (hf : 0 < f) (hfr : f < r)
    (hg : Nat.gcd n q < r) (hn : 0 < n) : ¬ r ∣ 2*f*Nat.gcd n q := by
  intro h
  rcases hr.dvd_mul.mp h with h | h
  · rcases hr.dvd_mul.mp h with h | h
    · exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h)
    · exact (Nat.not_dvd_of_pos_of_lt hf hfr) h
  · exact (Nat.not_dvd_of_pos_of_lt (Nat.gcd_pos_of_pos_left _ hn) hg) h

private theorem unitary_odd_index_bound {N : Type} [Group N] [Finite N]
    {d n f : ℕ} (hd : 3 < d) (hn : 3 ≤ n) (hf : 1 ≤ f)
    (h : LieModel N .PSU n 2 f)
    (hSp : Nat.card N ∣ Nat.card (StatedSp d (ZMod 2))) :
    ∃ m : ℕ, 3 ≤ m ∧ m ≤ n ∧ n ≤ m+1 ∧ Odd m ∧
      (∀ i ≤ n, Odd i → i ≤ m) ∧ f*m ≤ d := by
  set m := if Even n then n-1 else n with hmdef
  have hm : 3 ≤ m ∧ m ≤ n ∧ n ≤ m+1 ∧ Odd m := by
    by_cases he : Even n
    · rw [hmdef,ite_eq_left he]
      obtain ⟨z,hz⟩ := he
      exact ⟨by omega,by omega,by omega,⟨z-1,by omega⟩⟩
    · rw [hmdef,ite_eq_right he]
      exact ⟨hn,le_rfl,by omega,Nat.not_even_iff_odd.mp he⟩
  obtain ⟨hm3,hmn,hnm,hmo⟩ := hm
  have hOddLe {i : ℕ} (hi : i ≤ n) (ho : Odd i) : i ≤ m := by
    by_cases he : Even n
    · rw [hmdef,ite_eq_left he]
      have hne : i ≠ n := fun e => (Nat.not_even_iff_odd.mpr ho) (e ▸ he)
      omega
    · simpa [hmdef,he] using hi
  have hfm : f*m ≤ d := by
    by_contra! hv
    have hpos : 0 < 2*(f*m) := by omega
    obtain ⟨r,hr⟩ := exists_isPrimitivePrimeDivisor (k := 2*(f*m)) (by omega) (by omega)
    have hprod : r ∣ (2^(f*m)-1)*(2^(f*m)+1) := binary_square_sub_one (f*m) ▸ hr.dvd
    have hplus := (hr.prime.dvd_mul.mp hprod).resolve_left
      (hr.2.2 _ (by omega) (by omega))
    have hD : ¬ r ∣ Nat.gcd n (2^f+1) := by
      intro hh
      have hdv := (primitive_dvd_binary_plus hpos hr (hh.trans (Nat.gcd_dvd_right _ _))).1
      have hle := Nat.le_of_dvd (by omega) hdv
      have hfm' := Nat.mul_le_mul_left f hm3
      omega
    have hKdiv : r ∣ Nat.card N * Nat.gcd n (2^f+1) := by
      rw [card_even_psu_mul h hn]
      apply dvd_mul_of_dvd_right _ _
      apply dvd_trans _ (Finset.dvd_prod_of_mem (unitaryFactor (2^f))
        (Finset.mem_Icc.mpr ⟨by omega,hmn⟩))
      simpa [unitaryFactor,Nat.not_even_iff_odd.mpr hmo,← pow_mul] using hplus
    have hle := primitive_even_index_le hpos hr (((hr.prime.dvd_mul.mp hKdiv).resolve_right hD).trans hSp)
    omega
  exact ⟨m,hm3,hmn,hnm,hmo,fun _ hi ho => hOddLe hi ho,hfm⟩

/-- The sign-dependent primitive period in the automorphism group is
enough to constrain the actual even unitary model. -/
theorem even_unitary_parameters_of_rank_three_primitive {N : Type} [Group N] [Finite N]
    {d n f : ℕ} {ε : Bool} (hd : d.Prime) (hd' : 3 < d) (hn : 3 ≤ n) (hf : 1 ≤ f)
    (h : LieModel N .PSU n 2 f) (hsmall : ¬ (n = 3 ∧ 2^f = 2))
    (hSp : Nat.card N ∣ Nat.card (StatedSp d (ZMod 2)))
    (hAut : ∀ r, IsPrimitivePrimeDivisor r (if ε then d else 2*d) →
      r ∣ Nat.card (MulAut N)) :
    ε = false ∧ f = 1 ∧ (n = d ∨ n = d+1) := by
  obtain ⟨m,hm3,hmn,hnm,hmo,hOddLe,hfm⟩ :=
    unitary_odd_index_bound hd' hn hf h hSp
  have hfd : f < d := by
    have hle := Nat.mul_le_mul_left f hm3
    omega
  have hmbd : m ≤ d := (Nat.le_mul_of_pos_left _ (by omega : 0 < f)).trans hfm
  have hfn : f*n < 2*d := by
    have hle := Nat.mul_le_mul_left f hnm
    have h3 := Nat.mul_le_mul_left f hm3
    simp only [Nat.mul_add,mul_one] at hle
    omega
  have hdo : Odd d := hd.odd_of_ne_two (by omega)
  cases ε
  · simp only [Bool.false_eq_true, ite_false] at hAut
    obtain ⟨r,hr⟩ := exists_isPrimitivePrimeDivisor (k := 2*d) (by omega) (by omega)
    have hrl := primitive_index_lt_prime (by omega) hr
    obtain ⟨i,hi,hrd⟩ := primitive_dvd_some_unitary_factor h hn hsmall (by omega) hr (hAut r hr)
      (unitary_outer_not_dvd hr.prime (hr.ne_two (by omega)) (by omega) (by omega)
        ((Nat.gcd_le_left _ (by omega)).trans_lt (by omega)) (by omega))
    have hi' := Finset.mem_Icc.mp hi
    have hfi : 0 < f*i := Nat.mul_pos (by omega) (by omega)
    have hfin := Nat.mul_le_mul_left f hi'.2
    obtain ⟨hoi,hrd,-⟩ := (primitive_dvd_unitary_factor (by omega) hr hrd).resolve_left
      fun ⟨_,hdiv⟩ => (not_lt_of_ge (Nat.le_of_dvd hfi hdiv)) (hfin.trans_lt hfn)
    have hfim := Nat.mul_le_mul_left f (hOddLe _ hi'.2 hoi)
    have hdvd : d ∣ f*i := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hrd
    have hfie : f*i = d := le_antisymm (hfim.trans hfm) (Nat.le_of_dvd hfi hdvd)
    have hfone : f = 1 := by
      rcases (Nat.dvd_prime hd).mp (show f ∣ d from ⟨i,hfie.symm⟩) with hf1 | hfd'
      · exact hf1
      · rw [hfd'] at hfie
        have h₂ := Nat.mul_le_mul_left d hi'.1
        omega
    have hie : i = d := by simpa only [hfone,one_mul] using hfie
    exact ⟨rfl,hfone,by have := hOddLe _ hi'.2 hoi; omega⟩
  · exfalso
    simp only [ite_true] at hAut
    obtain ⟨r,hr⟩ := exists_isPrimitivePrimeDivisor (k := d) (by omega) (by
      intro he
      rw [he] at hd
      exact (by decide : ¬ (6:ℕ).Prime) hd)
    have hr2 := hr.ne_two hd.pos
    have hrl : d+1 < r := by
      have hle := primitive_index_lt_prime hd.pos hr
      obtain ⟨a,ha⟩ := hdo
      obtain ⟨b,hb⟩ := hr.prime.odd_of_ne_two hr2
      omega
    obtain ⟨i,hi,hrd⟩ := primitive_dvd_some_unitary_factor h hn hsmall hd.pos hr (hAut r hr)
      (unitary_outer_not_dvd hr.prime hr2 (by omega) (by omega)
        ((Nat.gcd_le_left _ (by omega)).trans_lt (by omega)) (by omega))
    have hi' := Finset.mem_Icc.mp hi
    rcases primitive_dvd_unitary_factor hd.pos hr hrd with ⟨hie,hdiv⟩ | ⟨_,hdiv,hnot⟩
    · have hid : d ∣ i := (hd.dvd_mul.mp hdiv).resolve_left (Nat.not_dvd_of_pos_of_lt (by omega) hfd)
      have hfi : i ≤ f*i := by
        simpa only [one_mul] using Nat.mul_le_mul_right i hf
      have hilt : i < 2*d := hfi.trans_lt ((Nat.mul_le_mul_left f hi'.2).trans_lt hfn)
      obtain ⟨a,ha⟩ := hid
      have ha0 : a ≠ 0 := by
        intro ha0
        simp [ha0] at ha
        omega
      have ha1 : a = 1 := by
        by_contra h
        have hle := Nat.mul_le_mul_left d (show 2 ≤ a by omega)
        simp only [Nat.mul_two, ← ha] at hle
        omega
      have hiEq : i = d := by simpa only [ha1,mul_one] using ha
      exact (Nat.not_even_iff_odd.mpr hdo) (hiEq ▸ hie)
    · exact hnot ((hd.dvd_mul.mp hdiv).resolve_left (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)))

/-- The sign-dependent orbit factor is a sufficient source of the
primitive period for the unitary recognition argument. -/
theorem even_unitary_parameters_of_rank_three_orbit {N : Type} [Group N] [Finite N]
    {d n f : ℕ} {ε : Bool} (hd : d.Prime) (hd' : 3 < d) (hn : 3 ≤ n) (hf : 1 ≤ f)
    (h : LieModel N .PSU n 2 f) (hsmall : ¬ (n = 3 ∧ 2^f = 2))
    (hSp : Nat.card N ∣ Nat.card (StatedSp d (ZMod 2)))
    (hAut : (if ε then 2^d-1 else 2^d+1) ∣ Nat.card (MulAut N)) :
    ε = false ∧ f = 1 ∧ (n = d ∨ n = d+1) := by
  apply even_unitary_parameters_of_rank_three_primitive hd hd' hn hf h hsmall hSp
  intro r hr
  cases ε
  · have hr' : IsPrimitivePrimeDivisor r (2*d) := hr
    exact ((hr'.dvd_add_one_iff (by omega) d).mpr
      ⟨dvd_rfl,Nat.not_dvd_of_pos_of_lt hd.pos (by omega)⟩).trans (by simpa using hAut)
  · have hr' : IsPrimitivePrimeDivisor r d := hr
    exact hr'.dvd.trans (by simpa using hAut)

/-- In big split rank, a primitive divisor from the preceding rank is
too large to be contained in the outer automorphism group of the unitary candidate. -/
theorem dyadic_singular_prime_dvd_psu {N : Type} [Group N] [Finite N]
    {d n f r : ℕ} (hd : 16 ≤ d) (hn : 3 ≤ n) (hf : 1 ≤ f)
    (h : LieModel N .PSU n 2 f) (hsmall : ¬ (n = 3 ∧ 2^f = 2))
    (hSp : Nat.card N ∣ Nat.card (StatedSp d (ZMod 2)))
    (hr : IsPrimitivePrimeDivisor r (2*(d-1))) (hrA : r ∣ Nat.card (MulAut N)) :
    r ∣ Nat.card N := by
  obtain ⟨m,hm3,_,hnm,_,_,hfm⟩ := unitary_odd_index_bound (by omega) hn hf h hSp
  have hmf : m ≤ f*m := Nat.le_mul_of_pos_left _ (by omega)
  have hf3 := Nat.mul_le_mul_left f hm3
  have hrlt := primitive_index_lt_prime (by omega) hr
  apply outer_prime_in_group hr.prime _ hrA
  rw [h.card_outer_psu hn hsmall]
  exact unitary_outer_not_dvd hr.prime (hr.ne_two (by omega)) (by omega) (by omega)
    ((Nat.gcd_le_left _ (by omega)).trans_lt (by omega)) (by omega)

/-- Even-characteristic projective unitary models of degree at least three have even order. -/
theorem two_dvd_card_even_psu {N : Type} [Group N] {n f : ℕ}
    (hn : 3 ≤ n) (hf : 1 ≤ f) (h : LieModel N .PSU n 2 f) : 2 ∣ Nat.card N := by
  have hpow : 0 < n*(n-1)/2 := by
    have hv := Nat.mul_le_mul_left n (show 2 ≤ n-1 by omega)
    rw [Nat.mul_two] at hv
    omega
  have hd : 2 ∣ Nat.card N * Nat.gcd n (2^f+1) := by
    rw [card_even_psu_mul h hn,← pow_mul]
    exact dvd_mul_of_dvd_left (dvd_pow_self 2 (Nat.mul_ne_zero (by omega) hpow.ne')) _
  refine (Nat.prime_two.dvd_mul.mp hd).resolve_right ?_
  intro hD
  have hP := dvd_pow_self 2 (by omega : f ≠ 0)
  have hO := Nat.dvd_sub (hD.trans (Nat.gcd_dvd_right _ _)) hP
  exact (by decide : ¬ 2 ∣ (1:ℕ)) (by simpa using hO)

/-- In split rank of dyadic half-dimension, the two nonzero levels supply
the binary periods that identify the even projective unitary parameters. -/
theorem even_unitary_parameters_of_split_dyadic_periods {N : Type} [Group N] [Finite N]
    {d n f r q : ℕ} (hd : 16 ≤ d) (hPow : ∃ a : ℕ, d = 2^a)
    (hn : 3 ≤ n) (hf : 1 ≤ f) (h : LieModel N .PSU n 2 f)
    (hsmall : ¬ (n = 3 ∧ 2^f = 2))
    (hSp : Nat.card N ∣ Nat.card (StatedSp d (ZMod 2)))
    (hr : IsPrimitivePrimeDivisor r (2*(d-1))) (hrA : r ∣ Nat.card (MulAut N))
    (hq : IsPrimitivePrimeDivisor q d) (hqA : q ∣ Nat.card (MulAut N)) :
    f = 1 ∧ n = d := by
  obtain ⟨m,hm3,hmn,hnm,hmo,hOddLe,hfm⟩ := unitary_odd_index_bound (by omega) hn hf h hSp
  have hmf : m ≤ f*m := Nat.le_mul_of_pos_left _ (by omega)
  have h3f := Nat.mul_le_mul_left f hm3
  have hfn : f*n ≤ f*m+f := by
    simpa only [Nat.mul_add,mul_one] using Nat.mul_le_mul_left f hnm
  have hfn' : f*n < 2*(d-1) := by omega
  have hrlt := primitive_index_lt_prime (by omega) hr
  obtain ⟨i,hi,hri⟩ := primitive_dvd_some_unitary_factor h hn hsmall (by omega) hr hrA
    (unitary_outer_not_dvd hr.prime (hr.ne_two (by omega)) (by omega) (by omega)
      ((Nat.gcd_le_left _ (by omega)).trans_lt (by omega)) (by omega))
  obtain ⟨hi2,hin⟩ := Finset.mem_Icc.mp hi
  have hfi : 0 < f*i := Nat.mul_pos (by omega) (by omega)
  have hfin := Nat.mul_le_mul_left f hin
  obtain ⟨hiOdd,hri',-⟩ := (primitive_dvd_unitary_factor (by omega) hr hri).resolve_left
    (fun ⟨_,hh⟩ => (not_lt_of_ge (Nat.le_of_dvd hfi hh)) (hfin.trans_lt hfn'))
  have hDi := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hri'
  have hDle := Nat.le_of_dvd hfi hDi
  have hfim := Nat.mul_le_mul_left f (hOddLe i hin hiOdd)
  have hfie : f*i = d-1 := by
    obtain ⟨c,hc⟩ := hDi
    have hc' : c = 1 := by
      by_contra hc'
      have hge : 2 ≤ c := by
        have hc0 : c ≠ 0 := by
          intro hz
          simp [hz] at hc
          omega
        omega
      have hmul := Nat.mul_le_mul_left (d-1) hge
      simp only [Nat.mul_two, ← hc] at hmul
      omega
    simpa only [hc',mul_one] using hc
  obtain ⟨a,ha⟩ := hPow
  have ha4 : 4 ≤ a := by
    by_contra! hb
    have hle := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega : a ≤ 3)
    omega
  have hd4 : 4 ∣ d := by
    rw [ha, show (4:ℕ) = 2^2 by decide]
    exact pow_dvd_pow _ (by omega)
  have hdEven : Even d := even_iff_two_dvd.mpr ((by decide : 2 ∣ 4).trans hd4)
  have hfOdd : Odd f := by
    have hOdd : Odd (d-1) := by
      obtain ⟨b,hb⟩ := hdEven
      exact ⟨b-1,by omega⟩
    exact (Nat.odd_mul.mp (hfie ▸ hOdd)).1
  have hfm' : f*m = d-1 := by
    have hOdd := hfOdd.mul hmo
    have hne : f*m ≠ d := fun he => (Nat.not_even_iff_odd.mpr hOdd) (he ▸ hdEven)
    omega
  have hnD : n ≤ d := by omega
  have hqlt := primitive_index_lt_prime (by omega) hq
  obtain ⟨j,hj,hqj⟩ := primitive_dvd_some_unitary_factor h hn hsmall (by omega) hq hqA
    (unitary_outer_not_dvd hq.prime (hq.ne_two (by omega)) (by omega) (by omega)
      ((Nat.gcd_le_left _ (by omega)).trans_lt (by omega)) (by omega))
  obtain ⟨hj2,hjn⟩ := Finset.mem_Icc.mp hj
  rcases primitive_dvd_unitary_factor (by omega) hq hqj with ⟨_,hdj⟩ | ⟨hjOdd,hdj,-⟩
  · have hcop : Nat.Coprime 2 f := by
      apply (Nat.prime_two.coprime_iff_not_dvd).mpr
      exact fun h => (Nat.not_even_iff_odd.mpr hfOdd) (even_iff_two_dvd.mpr h)
    have hdCop : Nat.Coprime d f := ha ▸ hcop.pow_left a
    have hdj' := Nat.le_of_dvd (by omega : 0 < j) (hdCop.dvd_mul_left.mp hdj)
    have hnEq : n = d := by omega
    have hf1 : f = 1 := by
      have hmEq : m = d-1 := by
        have hlt : m ≠ d := fun he => (Nat.not_even_iff_odd.mpr hmo) (he ▸ hdEven)
        omega
      rw [hmEq] at hfm'
      have hf' : f ≤ 1 := by
        apply Nat.le_of_mul_le_mul_right (c := d-1) _ (by omega)
        simpa only [one_mul] using hfm'.le
      omega
    exact ⟨hf1,hnEq⟩
  · have h4 := hd4.trans hdj
    have h2 : 2 ∣ f*j := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp h4
    exact ((Nat.not_even_iff_odd.mpr (hfOdd.mul hjOdd)) (even_iff_two_dvd.mpr h2)).elim

end
end AdditiveDichotomyRebuild.NativePauliRankThreeCore
