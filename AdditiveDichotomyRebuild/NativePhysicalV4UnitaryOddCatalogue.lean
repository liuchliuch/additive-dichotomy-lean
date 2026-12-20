import AdditiveDichotomyRebuild.NativePhysicalV4UnitaryAlternatingFactor
import AdditiveDichotomyRebuild.NativePhysicalV4UnitaryEvenClassicalParameters
import AdditiveDichotomyRebuild.NativePauliTransitiveCoreOddSocle
import AdditiveDichotomyRebuild.NativePauliTransitiveCoreAlternatingSocle

/-! Odd models of the actual dyadic simple factor are excluded by the
faithful original wire alternating group and the binary order bound. -/
namespace AdditiveDichotomyRebuild.NativePhysicalV4Sector

open NativeBinaryGLCocycle NativePauliTransitiveCore
open NativeCentralFittingResidualSocle NativeSocleSimpleFactorsProduct
open CFSG CFSG.Blueprint CFSG.Open CFSG.Timmesfeld
open CFSG.ComponentClassification.OuterAutomorphisms
open CFSG.ComponentClassification.CatalogueSchreierAssembly
open CFSG.ComponentClassification.CatalogueSchreierAlternating
open CFSG.LieType.Chevalley

noncomputable section
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

/-- All odd Lie-type models are excluded for the factor selected by
the actual physical wire alternating action. -/
theorem no_odd_lie_model_of_dyadic_wire_automorphism {S : Type}
    [Group S] [Finite S] [IsSimpleGroup S] (hNA : ¬ IsMulCommutative S)
    {d e : ℕ} (hd : 994 < d) (hde : d ≤ e+1) (hFour : 4 ∣ d)
    (hSp : Nat.card S ∣ Nat.card (StatedSp d (ZMod 2)))
    (w : alternatingGroup (Fin (e+1)) →* MulAut S) (hw : Function.Injective w)
    {t : StatedLieTag} {n p f : ℕ} (hp2 : p ≠ 2) : ¬ LieModel S t n p f := by
  intro h
  obtain ⟨k,hk⟩ := hFour
  have hW4 : 4*((d+1)/4) ≤ e+1 := by omega
  have h248 : 248 < (e+1)/4 := by omega
  let : Group.IsPerfect (alternatingGroup (Fin (e+1))) :=
    ⟨commutator_alternatingGroup_eq_top (by rw [Nat.card_fin]; omega)⟩
  have hWire [Group.IsSolvable (Outer S)] :
      ∃ a : alternatingGroup (Fin (e+1)) →* S, Function.Injective a :=
    perfect_automorphism_embedding_into_simple hNA w hw
  rcases h with ⟨ht,h⟩ | ⟨rfl,ht,h⟩ | ⟨rfl,ht,h⟩ | ⟨rfl,rfl,h⟩
  · let : Group.IsSolvable (Outer S) := classical_model_outer_solvable h
    obtain ⟨a,ha⟩ := hWire
    exact no_odd_classical_of_sufficient_alternating_degree (by omega) hW4 hSp a ha hp2 h
  · simp only [chevalleyExceptionalTags,Finset.mem_insert,Finset.mem_singleton] at ht
    cases t with
    | G2 | F4 | E6 | E7 | E8 =>
        let : Group.IsSolvable (Outer S) :=
          (exceptional_ordinary_model_Schreier S _ p f (by simp) h).1
        obtain ⟨a,ha⟩ := hWire
        exact no_odd_ordinary_exceptional_of_alternating_embedding h248 a ha
          (by simp) hp2 h
    | twistedE6 =>
        let : Group.IsSolvable (Outer S) :=
          (exceptional_diagram_fixed_model_Schreier S p f).2.2 (Or.inl h)
        obtain ⟨a,ha⟩ := hWire
        exact no_odd_diagram_exceptional_of_alternating_embedding h248 a ha hp2 (Or.inl h)
    | trialityD4 =>
        let : Group.IsSolvable (Outer S) :=
          (exceptional_diagram_fixed_model_Schreier S p f).2.2 (Or.inr h)
        obtain ⟨a,ha⟩ := hWire
        exact no_odd_diagram_exceptional_of_alternating_embedding h248 a ha hp2 (Or.inr h)
    | _ => simp at ht
  · simp only [reeTitsTags,Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · let : Nontrivial (Fin (e+1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
      have hc : 2*Nat.card (alternatingGroup (Fin (e+1))) = (e+1).factorial := by
        rw [two_mul_nat_card_alternatingGroup,Nat.card_perm,Nat.card_fin]
      have hF : (32:ℕ) ∣ (e+1).factorial := Nat.dvd_factorial (by decide) (by omega)
      have hA : (16:ℕ) ∣ Nat.card (alternatingGroup (Fin (e+1))) := by
        apply (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp
        have : (2*16 : ℕ) ∣ (e+1).factorial := hF
        rwa [hc]
      exact not_sixteen_dvd_card_aut_smallRee h (hA.trans (Subgroup.card_dvd_of_injective w hw))
    · exact hp2 h.1.2.2.2.1
    · exact hp2 h.1.2.2.2.1
  · exact hp2 h.1

private theorem succ_lt_two_pow_of_two_le {a : ℕ} (ha : 2 ≤ a) : a+1 < (2:ℕ)^a := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le ha
  induction b with
  | zero => decide
  | succ b ih =>
      rw [show 2+(b+1)=2+b+1 by omega,pow_succ]
      omega

/-- At dyadic width the primitive prime is in fact larger than four
times the half-dimension. The only smaller numerical candidate would
give a strictly shorter period by its Fermat form. -/
theorem dyadic_primitive_prime_gt_four_half {d q : ℕ} (hd : 16 ≤ d)
    (hpow : ∃ a : ℕ, d = 2^a) (hq : IsPrimitivePrimeDivisor q (2*d)) :
    4*d < q := by
  let : Fact q.Prime := ⟨hq.prime⟩
  have hn : (2 : ZMod q) ≠ 0 := by
    intro he
    have hdv := (ZMod.natCast_eq_zero_iff 2 q).mp he
    exact (hq.ne_two (by omega)) ((Nat.prime_dvd_prime_iff_eq hq.prime Nat.prime_two).mp hdv)
  have hperiod := ZMod.orderOf_dvd_card_sub_one hn
  rw [orderOf_two_of_primitive_prime (by omega) hq] at hperiod
  have hq2 := hq.prime.two_le
  obtain ⟨m,hm⟩ := hperiod
  have hmpos : 0 < m := by by_contra! h; rw [show m=0 by omega,mul_zero] at hm; omega
  by_contra! hsmall
  have hm1 : m = 1 := by
    by_contra he
    have hle := Nat.mul_le_mul_left (2*d) (show 2 ≤ m by omega)
    omega
  have hqEq : q = 2*d+1 := by simp only [hm1,mul_one] at hm; omega
  obtain ⟨a,ha⟩ := hpow
  have ha2 : 2 ≤ a := by
    by_contra! h
    have h' : a ≤ 1 := by omega
    have hp := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) h'
    omega
  have hs : a+1 < d := ha.symm ▸ succ_lt_two_pow_of_two_le ha2
  have hqD : q ∣ 2^(a+1)+1 := by rw [pow_succ',← ha,← hqEq] <;> exact dvd_rfl
  have hdiv := ((hq.dvd_add_one_iff (by omega) (a+1)).mp hqD).1
  have hle := Nat.le_of_dvd (by omega : 0 < 2*(a+1)) hdiv
  omega

/-- No alternating simple factor can contain the required actual
full-period automorphism at dyadic width. -/
theorem no_alternating_model_of_dyadic_full_period {N : Type} [Group N] [Finite N]
    {d q n : ℕ} (hd : 16 ≤ d) (hpow : ∃ a : ℕ, d = 2^a) (hn : 5 ≤ n)
    (hq : IsPrimitivePrimeDivisor q (2*d)) (hAut : q ∣ Nat.card (MulAut N))
    (hSp : Nat.card N ∣ Nat.card (StatedSp d (ZMod 2))) :
    ¬ Nonempty (N ≃* alternatingGroup (Fin n)) := by
  intro he
  obtain ⟨e⟩ := he
  have hqgt := dyadic_primitive_prime_gt_four_half hd hpow hq
  have hout : Nat.card (Outer N) ≤ 4 := by
    by_cases hsix : n = 6
    · subst n
      exact DegreeSix.outer_card_le_four_of_equiv e
    · have hh := outer_card_dvd_two_of_equiv_outside_six (by omega) e
      exact (Nat.le_of_dvd (by decide : 0 < 2) hh).trans (by decide)
  have hqN := outer_prime_in_group hq.prime (fun hdv =>
    (not_le_of_gt (show Nat.card (Outer N) < q by omega)) (Nat.le_of_dvd Nat.card_pos hdv)) hAut
  let : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have hN : Nat.card N = n.factorial/2 := by
    rw [Nat.card_congr e.toEquiv,nat_card_alternatingGroup,Nat.card_fin]
  have hqFactorial : q ∣ n.factorial := by
    rw [hN] at hqN
    exact hqN.trans (Nat.div_dvd_of_dvd ((Nat.prime_two.dvd_factorial).mpr (by omega)))
  have hqle := (hq.prime.dvd_factorial).mp hqFactorial
  rw [hN] at hSp
  have hBound := alternating_degree_le_four_half (by omega) hSp (by omega)
  omega

end
end AdditiveDichotomyRebuild.NativePhysicalV4Sector
