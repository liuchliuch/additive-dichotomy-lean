import AdditiveDichotomyRebuild.NativePauliTransitiveCorePrimitiveRank
import AdditiveDichotomyRebuild.NativePauliTransitiveCoreEvenLinear
import AdditiveDichotomyRebuild.NativePauliTransitiveCoreEvenSymplectic
import CFSG.LocalAnalysis.ComponentClassification.UnbalancedCatalogLargeReeModel
import CFSG.RankThree.SteinbergR3ELargeReeOrder

/-! The order of an actual large Ree simple socle cannot supply the
primitive period of the original transitive prime-rank Pauli quotient. -/
namespace AdditiveDichotomyRebuild.NativePauliTransitiveCore

open Module GateSemantics NativeParityTranspositionTrace NativeParitySectorWireAction
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameBilinear
open NativeExtraspecialPauliFrameProjective NativeParityPrimeCore
open CFSG.Blueprint CFSG.Assembly.LowTwoRank CFSG.Timmesfeld CFSG.Timmesfeld.Bang
open CFSG.ComponentClassification.OuterAutomorphisms (Outer)
open CFSG.ComponentClassification.UnbalancedCatalog
open CFSG.LieType.Ree.ReeTag
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000
local instance largeReePauliPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- Exact order in the concrete large Ree model. -/
theorem card_largeRee_exact {N : Type} [Group N] {f : ℕ}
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

/-- Primitive periods occurring in the large Ree order divide its maximal torus exponent. -/
theorem primitive_index_dvd_of_largeRee_order {r e f : ℕ} (he : 0 < e)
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

/-- The large Ree model cannot supply a primitive binary period
that is a multiple of the original prime rank. -/
theorem no_even_largeRee_of_rank_primitive_aut {N : Type} [Group N] [Finite N]
    {d f s j : ℕ} (hd : d.Prime) (hd3 : 3 < d) (h : ReeTitsModel N .twistedF4 2 f)
    (hSp : Nat.card N ∣ Nat.card (StatedSp d (ZMod 2)))
    (hj : 0 < j) (hdj : d ∣ j) (hs : IsPrimitivePrimeDivisor s j)
    (hAut : s ∣ Nat.card (MulAut N)) : False := by
  obtain ⟨-,hf,-,-,hOuter,-,-⟩ :=
    large_Ree_model_field_outer_group_and_inner_involutions N 2 f h
  have hcard := card_largeRee_exact h
  obtain ⟨r,hr⟩ := exists_isPrimitivePrimeDivisor (k := 12*f) (by omega) (by omega)
  have hrPlus : r ∣ 2^(6*f)+1 := (hr.dvd_add_one_iff (by omega) _).mpr ⟨by
    rw [show 2*(6*f) = 12*f by omega],Nat.not_dvd_of_pos_of_lt (by omega) (by omega)⟩
  have hrN : r ∣ Nat.card N := by
    rw [hcard, CFSG.Open.ordTwistedF4]
    apply dvd_mul_of_dvd_left
    apply dvd_mul_of_dvd_left
    apply dvd_mul_of_dvd_left
    apply dvd_mul_of_dvd_right
    simpa only [pow_mul, Nat.mul_comm 6 f] using hrPlus
  have hrSp := primitive_even_index_le (by omega) hr (hrN.trans hSp)
  have hsLarge := prime_gt_double_of_primitive_rank_order (hd.odd_of_ne_two (by omega)) hj hdj hs
  have hsN := outer_prime_in_group hs.prime
    (by rw [hOuter]; exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
    hAut
  rw [hcard] at hsN
  have hdprod := hdj.trans (primitive_index_dvd_of_largeRee_order hj hs hsN)
  rcases hd.dvd_mul.mp hdprod with hd12 | hdf
  · have h2 : ¬ d ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
    have h3 : ¬ d ∣ 3 := Nat.not_dvd_of_pos_of_lt (by decide) hd3
    rw [show (12:ℕ) = 2^2*3 by decide] at hd12
    exact h3 ((hd.dvd_mul.mp hd12).resolve_left fun h => h2 (hd.dvd_of_dvd_pow h))
  · exact (Nat.not_dvd_of_pos_of_lt (by omega : 0 < f) (by omega : f < d)) hdf

/-- The transitive action gives the primitive prime needed for the
large Ree exclusion. -/
theorem no_largeRee_of_prime_binary_divisors {N : Type} [Group N] [Finite N]
    {d f : ℕ} (hd : d.Prime) (hd3 : 3 < d) (h : ReeTitsModel N .twistedF4 2 f)
    (hSp : Nat.card N ∣ Nat.card (StatedSp d (ZMod 2)))
    (hAut : 2^(2*d)-1 ∣ Nat.card (MulAut N)) : False := by
  obtain ⟨r,hr⟩ := exists_isPrimitivePrimeDivisor (k := 2*d) (by omega) (by omega)
  exact no_even_largeRee_of_rank_primitive_aut hd hd3 h hSp (by omega) (dvd_mul_left d 2)
    hr (hr.dvd.trans hAut)

variable {P : Type} [CommGroup P] [Fintype P] [DecidableEq P]
  [Fact (∀ p : P, p*p=1)] [FiniteDimensional (ZMod 2) (Additive P)] {d : ℕ} {b : Bit}

theorem actualPauli_prime_simple_socle_not_largeRee
    (s : System P (parityLabels (d+1) b)) (L : Subgroup (SectorUnitary d b)) [Fintype L]
    (hN : ∀ g : L, project (Unitary.toUnits g.val) ∈
      Subgroup.normalizer ((labelProjective s).range : Set _))
    (hperm : ∀ σ : Equiv.Perm (Fin (d+1)), parityWirePermutation b σ ∈ L)
    (hp : d.Prime) (hd : 3 < d)
    (hm : FiniteMoment.fourthMoment (fun g : L => g.val.val) = 2) :
    let U := (linearPauliAction s L hN).range
    ∃ N : Subgroup U, N.Normal ∧ IsSimpleGroup N ∧ ¬ IsMulCommutative N ∧
      ∀ n p f : ℕ, ¬ LieModel N .twistedF4 n p f := by
  intro U
  obtain ⟨N,hNorm,hS,hNotComm,_,hAut⟩ :=
    actualPauli_prime_simple_socle_aut_order s L hN hperm hp hd hm
  refine ⟨N,hNorm,hS,hNotComm,fun n p f h => ?_⟩
  have h := (h.reeTitsModel (by decide)).2
  have hp2 := (large_Ree_model_field_outer_group_and_inner_involutions N p f h).1
  subst p
  exact no_largeRee_of_prime_binary_divisors hp hd h
    (card_actualPauli_subgroup_dvd_statedSp s L hN N) hAut

end
end AdditiveDichotomyRebuild.NativePauliTransitiveCore
