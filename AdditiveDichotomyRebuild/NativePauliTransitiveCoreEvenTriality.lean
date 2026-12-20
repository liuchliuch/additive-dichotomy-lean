import AdditiveDichotomyRebuild.NativePauliTransitiveCorePrimitiveRank
import AdditiveDichotomyRebuild.NativePauliTransitiveCoreEvenLinear
import AdditiveDichotomyRebuild.NativePauliTransitiveCoreEvenSymplectic
import CFSG.Timmesfeld.Orders.Exceptional
import CFSG.LieType.Chevalley.EvenTrialityAutomorphismNormalForm

/-! Exact order exclusion of triality groups in the original transitive
prime-rank binary Pauli action. -/
namespace AdditiveDichotomyRebuild.NativePauliTransitiveCore

open Module GateSemantics NativeParityTranspositionTrace NativeParitySectorWireAction
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameBilinear
open NativeExtraspecialPauliFrameProjective NativeParityPrimeCore
open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.Assembly.LowTwoRank
open CFSG.LieType.Chevalley CFSG.Timmesfeld CFSG.Timmesfeld.Bang
open CFSG.ComponentClassification.OuterAutomorphisms (Outer equivalence)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

/-- Exact outer order of a concrete even triality model. -/
theorem card_outer_even_triality {N : Type} [Group N] {f : ℕ}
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

/-- The three torus exponents supporting odd primes of triality. -/
theorem triality_prime_divides_binary_factor {f r : ℕ} (hr : r.Prime)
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

/-- The even-characteristic triality case contradicts the two actual
order divisors of a transitive Pauli simple socle. -/
theorem no_even_triality_of_rank_primitive_aut {N : Type} [Group N] [Finite N]
    {d f r j : ℕ} (hd : d.Prime) (hd3 : 3 < d) (h : ChevalleyExceptionalModel N .trialityD4 2 f)
    (hSp : Nat.card N ∣ Nat.card (StatedSp d (ZMod 2)))
    (hj : 0 < j) (hdj : d ∣ j) (hr : IsPrimitivePrimeDivisor r j)
    (hAut : r ∣ Nat.card (MulAut N)) : False := by
  have hf := h.1.2.1
  have he : Nat.card N = CFSG.Open.ordTrialityD4 (2^f) :=
    card_chevalleyExceptionalModel_two h
  have h6 : 6*f ≤ 2*d := by
    by_contra! h6
    obtain ⟨r,hr⟩ := exists_isPrimitivePrimeDivisor (k := 6*f) (by omega) (by omega)
    have hdiv : r ∣ Nat.card N := by
      rw [he, CFSG.Open.ordTrialityD4]
      apply dvd_mul_of_dvd_left
      apply dvd_mul_of_dvd_right
      simpa only [pow_mul, Nat.mul_comm 6 f] using hr.dvd
    have := primitive_even_index_le (by omega) hr (hdiv.trans hSp)
    omega
  have hrgt := prime_gt_double_of_primitive_rank_order (hd.odd_of_ne_two (by omega)) hj hdj hr
  have hN := outer_prime_in_group hr.prime
    (by rw [card_outer_even_triality h]; exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
    hAut
  rw [he] at hN
  obtain ⟨i,hi,hiDiv⟩ := triality_prime_divides_binary_factor hr.prime (hr.ne_two (by omega)) hN
  have hpow := orderOf_dvd_of_pow_eq_one ((dvd_two_pow_sub_one_iff (f*i)).mp hiDiv)
  rw [primitive_binary_order (by omega) hr] at hpow
  rcases hd.dvd_mul.mp (hdj.trans hpow) with hfd | hid
  · have := Nat.le_of_dvd (by omega : 0 < f) hfd
    omega
  · have hid12 : d ∣ 12 := hid.trans (by rcases hi with rfl | rfl | rfl <;> decide)
    have h2 : ¬ d ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
    have h3 : ¬ d ∣ 3 := Nat.not_dvd_of_pos_of_lt (by decide) hd3
    rw [show (12:ℕ) = 2^2*3 by decide] at hid12
    exact ((hd.dvd_mul.mp hid12).resolve_left (fun h => h2 (hd.dvd_of_dvd_pow h))) |> h3

/-- The transitive action gives the primitive prime needed for the
triality exclusion. -/
theorem no_even_triality_of_prime_binary_divisors {N : Type} [Group N] [Finite N]
    {d f : ℕ} (hd : d.Prime) (hd3 : 3 < d) (h : ChevalleyExceptionalModel N .trialityD4 2 f)
    (hSp : Nat.card N ∣ Nat.card (StatedSp d (ZMod 2)))
    (hAut : 2^(2*d)-1 ∣ Nat.card (MulAut N)) : False := by
  obtain ⟨r,hr⟩ := exists_isPrimitivePrimeDivisor (k := 2*d) (by omega) (by omega)
  exact no_even_triality_of_rank_primitive_aut hd hd3 h hSp (by omega) (dvd_mul_left d 2)
    hr (hr.dvd.trans hAut)

variable {P : Type} [CommGroup P] [Fintype P] [DecidableEq P]
  [Fact (∀ p : P, p*p=1)] [FiniteDimensional (ZMod 2) (Additive P)] {d : ℕ} {b : Bit}

theorem actualPauli_prime_simple_socle_not_even_triality
    (s : System P (parityLabels (d+1) b)) (L : Subgroup (SectorUnitary d b)) [Fintype L]
    (hN : ∀ g : L, project (Unitary.toUnits g.val) ∈
      Subgroup.normalizer ((labelProjective s).range : Set _))
    (hperm : ∀ σ : Equiv.Perm (Fin (d+1)), parityWirePermutation b σ ∈ L)
    (hp : d.Prime) (hd : 3 < d)
    (hm : FiniteMoment.fourthMoment (fun g : L => g.val.val) = 2) :
    let U := (linearPauliAction s L hN).range
    ∃ N : Subgroup U, N.Normal ∧ IsSimpleGroup N ∧ ¬ IsMulCommutative N ∧
      ∀ f : ℕ, ¬ LieModel N .trialityD4 0 2 f := by
  intro U
  obtain ⟨N,hNorm,hS,hNotComm,_,hAut⟩ :=
    actualPauli_prime_simple_socle_aut_order s L hN hperm hp hd hm
  exact ⟨N,hNorm,hS,hNotComm,fun _ h =>
    no_even_triality_of_prime_binary_divisors hp hd (h.chevalleyExceptionalModel (by decide))
      (card_actualPauli_subgroup_dvd_statedSp s L hN N) hAut⟩

end
end AdditiveDichotomyRebuild.NativePauliTransitiveCore
