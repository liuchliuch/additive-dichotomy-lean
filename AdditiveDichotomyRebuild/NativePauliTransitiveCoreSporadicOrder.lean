import AdditiveDichotomyRebuild.NativePauliTransitiveCoreSocleOrder
import CFSG.Open.Defs
import CFSG.LocalAnalysis.ComponentClassification.OuterAutomorphisms
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

/-! Order obstruction to sporadic prime-width Pauli socles. The arithmetic
uses the pinned CFSG order list and the exact binary general linear order. -/
namespace AdditiveDichotomyRebuild.NativePauliTransitiveCore

open Module
open scoped MatrixGroups
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

private theorem zmodTwo_two : (2 : ZMod 2) = 0 := by decide

/-- Every prime divisor of the prime-index binary Mersenne number is at
least twice the index plus one. -/
theorem prime_divisor_mersenne_mul_dvd_sub_one {p q : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hq : q.Prime) (hdvd : q ∣ 2^p-1) : 2*p ∣ q-1 := by
  let : Fact q.Prime := ⟨hq⟩
  let : NeZero q := ⟨hq.ne_zero⟩
  have hone : 1 ≤ (2:ℕ)^p := Nat.one_le_pow _ _ (by decide)
  have hcast := (ZMod.natCast_eq_zero_iff (2^p-1) q).mpr hdvd
  rw [Nat.cast_sub hone, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, sub_eq_zero] at hcast
  have h₂ : (2 : ZMod q) ≠ 0 := by
    intro h
    rw [h, zero_pow hp.ne_zero] at hcast
    exact zero_ne_one hcast
  have hq2 : q ≠ 2 := by
    intro h
    subst q
    exact h₂ zmodTwo_two
  let a : (ZMod q)ˣ := Units.mk0 2 h₂
  have hpow : a^p = 1 := Units.ext hcast
  have hne : a ≠ 1 := by
    intro h
    have hh : (2 : ZMod q) = 1 := congrArg Units.val h
    exact one_ne_zero (by linear_combination hh : (1 : ZMod q) = 0)
  have hord : orderOf a = p := ((Nat.dvd_prime hp).mp (orderOf_dvd_of_pow_eq_one hpow)).resolve_left
    (fun h => hne (orderOf_eq_one_iff.mp h))
  have hdiv := orderOf_dvd_natCard a
  rw [hord, Nat.card_units, Nat.card_zmod] at hdiv
  obtain ⟨t, ht⟩ := hq.odd_of_ne_two hq2
  have hEven : 2 ∣ q-1 := ⟨t, by omega⟩
  exact ((Nat.coprime_primes Nat.prime_two hp).mpr (by omega)).mul_dvd_of_dvd_of_dvd hEven hdiv

theorem prime_divisor_mersenne_ge_twice {p q : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hq : q.Prime) (hdvd : q ∣ 2^p-1) : 2*p+1 ≤ q := by
  have h := Nat.le_of_dvd (by have := hq.two_le; omega)
    (prime_divisor_mersenne_mul_dvd_sub_one hp hp2 hq hdvd)
  omega

private theorem mersenne_two_mul_dvd (d : ℕ) : (2^d-1) ∣ (2^(2*d)-1) := by
  have hpos : 1 ≤ (2:ℕ)^d := Nat.one_le_pow _ _ (by decide)
  refine ⟨2^d+1, ?_⟩
  have hp : (2:ℕ)^(2*d) = 2^d * 2^d := by rw [Nat.mul_comm, pow_mul, pow_two]
  rw [hp]
  have hs : 1 ≤ (2:ℕ)^d * 2^d := (show 1 * 1 ≤ (2:ℕ)^d * 2^d from Nat.mul_le_mul hpos hpos)
  zify [hpos, hs]
  ring

private abbrev gl10Order : ℕ := 366440137299948128422802227200

private theorem order_row_bounds {n : ℕ} (hn : n ∈ CFSG.Open.sporadicOrderList) :
    2*n ∣ Nat.factorial 71 ∧ ¬ (n ∣ gl10Order ∧ 1023 ∣ 2*n) := by
  simp only [CFSG.Open.sporadicOrderList, Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;>
    subst n <;> decide

/-- The two order divisibilities cannot hold for any sporadic order in the
actual prime-width binary action. -/
theorem no_sporadic_order_of_prime_width {d n : ℕ} (hp : d.Prime) (hd : 3 < d)
    (hn : n ∈ CFSG.Open.sporadicOrderList)
    (hsmall : d = 5 → n ∣ gl10Order)
    (hlarge : 2^(2*d)-1 ∣ 2*n) : False := by
  obtain ⟨hbound, h10⟩ := order_row_bounds hn
  by_cases h5 : d = 5
  · exact h10 ⟨hsmall h5, by simpa [h5] using hlarge⟩
  have hdiv := hlarge.trans hbound
  by_cases hd35 : 35 < d
  · have hbig : 1 < (2:ℕ)^d-1 := by
      have he := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega : 2 ≤ d)
      norm_num at he
      omega
    obtain ⟨q,hq,hqdiv⟩ := Nat.exists_prime_and_dvd (by omega : (2:ℕ)^d-1 ≠ 1)
    have hqbound := prime_divisor_mersenne_ge_twice hp (by omega) hq hqdiv
    have hqfact := hqdiv.trans ((mersenne_two_mul_dvd d).trans hdiv)
    have := (hq.dvd_factorial).mp hqfact
    omega
  · interval_cases d <;>
      first
      | exact h5 rfl
      | exact (show ¬ Nat.Prime _ from by decide) hp
      | exact (show ¬ _ ∣ Nat.factorial 71 from by decide) hdiv

/-- Exact ambient order needed in the exceptional width five arithmetic. -/
theorem card_binary_GL_ten {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V] (hV : finrank (ZMod 2) V = 10) :
    Nat.card (LinearMap.GeneralLinearGroup (ZMod 2) V) = gl10Order := by
  let b := Module.finBasisOfFinrankEq (ZMod 2) V hV
  rw [← Nat.card_congr (Matrix.GeneralLinearGroup.toLin' b).toEquiv, Matrix.card_GL_field, ZMod.card]
  norm_num [gl10Order, Fin.prod_univ_succ]

open CFSG.ComponentClassification.OuterAutomorphisms

/-- The outer order bound transfers the punctured-space divisor of the
actual quotient to twice the socle order. -/
theorem card_mulAut_dvd_twice_of_outer_le_two {N : Type*} [Group N] [Finite N]
    (hOut : Nat.card (Outer N) ≤ 2) : Nat.card (MulAut N) ∣ 2 * Nat.card N := by
  let : Finite (MulAut N) := Finite.of_injective (fun a : MulAut N => (a : N → N))
    DFunLike.coe_injective
  have hb : Nat.card (Outer N) = 1 ∨ Nat.card (Outer N) = 2 := by
    have hpos : 0 < Nat.card (Outer N) := Nat.card_pos
    omega
  have hO : Nat.card (Outer N) ∣ 2 := by rcases hb with h | h <;> simp [h]
  have hI : Nat.card (inner N) ∣ Nat.card N := Subgroup.card_range_dvd (MulAut.conj : N →* MulAut N)
  rw [← (inner N).card_mul_index]
  change Nat.card (inner N) * Nat.card (Outer N) ∣ 2 * Nat.card N
  rw [mul_comm 2]
  exact mul_dvd_mul hI hO

open GateSemantics NativeParityTranspositionTrace NativeParitySectorWireAction
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameBilinear
open NativeExtraspecialPauliFrameProjective NativePauliNormalizerTrace NativeParityPrimeCore

variable {P : Type*} [CommGroup P] [Fintype P] [DecidableEq P]
  [Fact (∀ p : P, p*p=1)] [FiniteDimensional (ZMod 2) (Additive P)] {d : ℕ} {b : Bit}

/-- A minimal normal subgroup of the original Pauli quotient with the
sporadic outer bound cannot have any order in the CFSG sporadic list. -/
theorem actualPauli_no_sporadic_socle_order
    (s : System P (parityLabels (d+1) b)) (L : Subgroup (SectorUnitary d b)) [Fintype L]
    (hN : ∀ g : L, project (Unitary.toUnits g.val) ∈
      Subgroup.normalizer ((labelProjective s).range : Set _))
    (hperm : ∀ τ : Equiv.Perm (Fin (d+1)), parityWirePermutation b τ ∈ L)
    (hp : d.Prime) (hd : 3 < d)
    (hm : FiniteMoment.fourthMoment (fun g : L => g.val.val) = 2) :
    let U := (linearPauliAction s L hN).range
    ∀ N : Subgroup U, N.Normal → N ≠ ⊥ →
      (∀ A : Subgroup U, A.Normal → A ≤ N → A = ⊥ ∨ A = N) →
      Nat.card (Outer N) ≤ 2 → Nat.card N ∉ CFSG.Open.sporadicOrderList := by
  intro U N hn hne hmin hOut hlist
  obtain ⟨S, hs, hneS, _, _, huniq, _, hfaith⟩ := actualPauli_prime_socle s L hN hperm hp hd hm
  have hNS : N = S := huniq N hn hne hmin
  subst N
  let : S.Normal := hs
  let : Finite U := Finite.of_surjective (linearPauliAction s L hN).rangeRestrict
    (linearPauliAction s L hN).rangeRestrict_surjective
  let X := {x : Additive P // x ≠ 0}
  let : MulAction U X :=
    { smul := fun g x => ⟨g.val.val x.val, fun h => x.property
        (g.val.toLinearEquiv.injective (h.trans (map_zero g.val.val).symm))⟩
      one_smul _ := Subtype.ext rfl
      mul_smul _ _ _ := Subtype.ext rfl }
  let : MulAction.IsPretransitive U X := ⟨fun x y => by
    obtain ⟨g,hg⟩ := actualPauli_nonzero_transitive_of_moment_two s L hN hm
      x.val y.val x.property y.property
    exact ⟨g,Subtype.ext hg⟩⟩
  have hV := physical_label_dimension s
  let : Nontrivial (Additive P) := Module.nontrivial_of_finrank_pos (R := ZMod 2) (by omega)
  obtain ⟨x,hx⟩ := exists_ne (0 : Additive P)
  let a : X := ⟨x,hx⟩
  have hcard := (MulAction.stabilizer U a).index_dvd_card
  rw [MulAction.index_stabilizer_of_transitive U a, card_nonzero_binary_space hV] at hcard
  have hsmall (h5 : d = 5) : Nat.card S ∣ gl10Order := by
    have hd10 : finrank (ZMod 2) (Additive P) = 10 := by omega
    rw [← card_binary_GL_ten hd10]
    exact Subgroup.card_dvd_of_injective (U.subtype.comp S.subtype)
      (Subtype.val_injective.comp Subtype.val_injective)
  have hlarge := hcard.trans ((Subgroup.card_dvd_of_injective _ hfaith).trans
    (card_mulAut_dvd_twice_of_outer_le_two hOut))
  exact no_sporadic_order_of_prime_width hp hd hlist hsmall hlarge

end
end AdditiveDichotomyRebuild.NativePauliTransitiveCore
