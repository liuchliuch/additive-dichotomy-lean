import AdditiveDichotomyRebuild.NativePauliTransitiveCoreEvenLinear
import AdditiveDichotomyRebuild.NativePauliTransitiveCoreEvenSymplectic
import CFSG.Adapters.LieModelUnitaryOuter
import CFSG.ClassicalGroups.UnitaryFlag.OrderSylow

namespace AdditiveDichotomyRebuild.NativePauliTransitiveCore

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
    (hAut : 2^k-1 ∣ Nat.card (MulAut N)) (houter : ¬r ∣ 2*f*Nat.gcd n (2^f+1)) :
    ∃ i ∈ Finset.Icc 2 n, r ∣ unitaryFactor (2^f) i := by
  have hd := outer_prime_in_group hr.prime (by rwa [h.card_outer_psu hn hsmall])
    (hr.dvd.trans hAut)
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

/-- The largest odd factor bounds the field and rank, leaving the small
primitive period absent from the order of the automorphism group. -/
theorem no_even_unitary_of_prime_binary_divisors {N : Type} [Group N] [Finite N]
    {d n f : ℕ} (hd : d.Prime) (hd' : 3 < d) (hn : 3 ≤ n) (hf : 1 ≤ f)
    (h : LieModel N .PSU n 2 f) (hsmall : ¬ (n = 3 ∧ 2^f = 2))
    (hSp : Nat.card N ∣ Nat.card (StatedSp d (ZMod 2)))
    (hAut : 2^(2*d)-1 ∣ Nat.card (MulAut N)) : False := by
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
  have hfbd : f ≤ d := (Nat.le_mul_of_pos_right _ (by omega : 0 < m)).trans hfm
  have hmbd : m ≤ d := (Nat.le_mul_of_pos_left _ (by omega : 0 < f)).trans hfm
  have hfn : f*n < 2*d := by
    have hle := Nat.mul_le_mul_left f hnm
    have h3 := Nat.mul_le_mul_left f hm3
    simp only [Nat.mul_add,mul_one] at hle
    omega
  obtain ⟨r,hr⟩ := exists_isPrimitivePrimeDivisor (k := 2*d) (by omega) (by omega)
  have hrl := primitive_index_lt_prime (by omega) hr
  obtain ⟨i,hi,hrd⟩ := primitive_dvd_some_unitary_factor h hn hsmall (by omega) hr hAut
    (unitary_outer_not_dvd hr.prime (hr.ne_two (by omega)) (by omega) (by omega)
      ((Nat.gcd_le_left _ (by omega)).trans_lt (by omega)) (by omega))
  have hi' := Finset.mem_Icc.mp hi
  have hfi : 0 < f*i := Nat.mul_pos (by omega) (by omega)
  have hfin := Nat.mul_le_mul_left f hi'.2
  have hoddDiv : Odd i ∧ 2*d ∣ 2*(f*i) ∧ ¬ 2*d ∣ f*i :=
    (primitive_dvd_unitary_factor (by omega) hr hrd).resolve_left fun ⟨_,hrd⟩ =>
      (not_lt_of_ge (Nat.le_of_dvd hfi hrd)) (hfin.trans_lt hfn)
  obtain ⟨hoi,hrd,-⟩ := hoddDiv
  have hfim := Nat.mul_le_mul_left f (hOddLe hi'.2 hoi)
  have hdvd : d ∣ f*i := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hrd
  have hfie : f*i = d := le_antisymm (hfim.trans hfm) (Nat.le_of_dvd hfi hdvd)
  have hfone : f = 1 := by
    rcases (Nat.dvd_prime hd).mp (show f ∣ d from ⟨i,hfie.symm⟩) with hf1 | hfd
    · exact hf1
    · rw [hfd] at hfie
      have h₂ := Nat.mul_le_mul_left d hi'.1
      omega
  subst f
  simp only [one_mul] at hfie
  have hnupper : n ≤ d+1 := by omega
  obtain ⟨s,hs⟩ := exists_isPrimitivePrimeDivisor (k := d) (by omega) (by
    intro he
    rw [he] at hd
    exact (by decide : ¬ (6:ℕ).Prime) hd)
  have hsl := primitive_index_lt_prime hd.pos hs
  have hpow : 2^d-1 ∣ 2^(2*d)-1 := by
    rw [binary_square_sub_one]
    exact dvd_mul_right _ _
  obtain ⟨j,hj,hsd⟩ := primitive_dvd_some_unitary_factor h hn hsmall hd.pos hs
    (hpow.trans hAut)
    (unitary_outer_not_dvd hs.prime (hs.ne_two hd.pos) (by omega) (by omega)
      ((Nat.gcd_le_right _ (by decide)).trans_lt (by norm_num; omega)) (by omega))
  have hj' := Finset.mem_Icc.mp hj
  have hdo : Odd d := hd.odd_of_ne_two (by omega)
  rcases primitive_dvd_unitary_factor hd.pos hs hsd with ⟨hje,hdiv⟩ | ⟨-,hdiv,hnot⟩
  · simp only [one_mul] at hdiv
    obtain ⟨a,ha⟩ := hdiv
    have hapos : 0 < a := by
      by_contra! h
      have ha0 : a = 0 := by omega
      simp [ha0] at ha
      omega
    have ha1 : a = 1 := by
      by_contra ha1
      have hle := Nat.mul_le_mul_left d (show 2 ≤ a by omega)
      simp only [Nat.mul_two] at hle
      omega
    have hjeq : j = d := by simpa [ha1] using ha
    exact (Nat.not_even_iff_odd.mpr hdo) (hjeq ▸ hje)
  · exact hnot ((hd.dvd_mul.mp hdiv).resolve_left (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)))

open Module GateSemantics NativeParityTranspositionTrace NativeParitySectorWireAction
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameBilinear
open NativeExtraspecialPauliFrameProjective NativeParityPrimeCore

variable {P : Type} [CommGroup P] [Fintype P] [DecidableEq P]
  [Fact (∀ p : P, p*p=1)] [FiniteDimensional (ZMod 2) (Additive P)]
  {d : ℕ} {b : Bit}

/-- The original prime-rank transitive Pauli group has no
even-characteristic projective unitary simple socle. -/
theorem actualPauli_prime_simple_socle_no_even_unitary
    (s : System P (parityLabels (d+1) b)) (L : Subgroup (SectorUnitary d b)) [Fintype L]
    (hN : ∀ g : L, project (Unitary.toUnits g.val) ∈
      Subgroup.normalizer ((labelProjective s).range : Set _))
    (hperm : ∀ τ : Equiv.Perm (Fin (d+1)), parityWirePermutation b τ ∈ L)
    (hd : d.Prime) (hd' : 3 < d)
    (hm : FiniteMoment.fourthMoment (fun g : L => g.val.val) = 2) :
    let U := (linearPauliAction s L hN).range
    ∃ N : Subgroup U, N.Normal ∧ IsSimpleGroup N ∧ ¬ IsMulCommutative N ∧
      ∀ n f : ℕ, ¬ LieModel N .PSU n 2 f := by
  intro U
  obtain ⟨N,hNorm,hS,hNotComm,_,hAut⟩ :=
    actualPauli_prime_simple_socle_aut_order s L hN hperm hd hd' hm
  refine ⟨N,hNorm,hS,hNotComm,fun n f h => ?_⟩
  obtain ⟨-,hf,hn,hsmall⟩ := h.admissible
  exact no_even_unitary_of_prime_binary_divisors hd hd' hn hf h
    (fun e => hsmall (Prod.ext e.1 e.2))
    (card_actualPauli_subgroup_dvd_statedSp s L hN N) hAut

end
end AdditiveDichotomyRebuild.NativePauliTransitiveCore
