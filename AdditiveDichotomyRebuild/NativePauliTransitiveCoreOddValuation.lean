import AdditiveDichotomyRebuild.NativePauliTransitiveCoreEvenSymplectic
import CFSG.GroupTheory.WeirSylow.Symplectic
import Mathlib.Data.Nat.Choose.Factorization

/-! Uniform bounds for odd-prime powers in the order of the binary
symplectic group, using the exact Weir–Sylow factorization formula. -/
namespace AdditiveDichotomyRebuild.NativePauliTransitiveCore

open CFSG.Assembly.LowTwoRank CFSG.GroupTheory.WeirSylow
open scoped BigOperators

noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- Every odd prime appears with valuation at most twice the symplectic
rank. The argument bounds the valuation on the first divisible factor
and then uses the factorial term for all subsequent factors. -/
theorem odd_prime_factorization_binary_symplectic_le
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (d : ℕ) :
    (Nat.card (StatedSp d (ZMod 2))).factorization p ≤ 2*d := by
  let : Fact p.Prime := ⟨hp⟩
  have hInt2 : ¬ (p : ℤ) ∣ (2 : ℤ) := by
    intro h
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (by exact_mod_cast h))
  have hpZ := Nat.prime_iff_prime_int.mp hp
  have h4 : ¬ (p : ℤ) ∣ (2 : ℤ)^2 := fun h => hInt2 (hpZ.dvd_of_dvd_pow h)
  have hq : 2 ≤ |(2 : ℤ)^2| := by norm_num
  have hC : (Nat.card (StatedSp d (ZMod 2)) : ℤ) =
      (2 : ℤ) ^ (d^2) * ∏ j ∈ Finset.Icc 1 d, (((2 : ℤ)^2)^j-1) := by
    simpa only [Nat.card_zmod, Nat.cast_ofNat] using natCard_statedSp_cast (ZMod 2) d
  have hCp : ¬ (p : ℤ) ∣ (2 : ℤ)^(d^2) := fun h => hInt2 (hpZ.dvd_of_dvd_pow h)
  let e := ordMod p ((2 : ℤ)^2)
  let a := padicValNat p ((4 : ℕ)^e-1)
  have he : 0 < e := ordMod_pos h4
  have h4e : 1 < (4 : ℕ)^e := Nat.one_lt_pow he.ne' (by decide)
  have h4cast : (((4 : ℕ)^e-1 : ℕ) : ℤ) = ((2 : ℤ)^2)^e-1 := by
    rw [Nat.cast_sub h4e.le,Nat.cast_pow]
    norm_num
  have hVal : (Nat.card (StatedSp d (ZMod 2))).factorization p =
      a * (d/e) + padicValNat p (d/e).factorial := by
    rw [factorization_eq_of_cast_eq_mul_prod (hp.odd_of_ne_two hp2) h4 hq hC hCp]
    change padicValInt p (((2 : ℤ)^2)^e-1) * (d/e) + _ = _
    rw [← h4cast,padicValInt.of_nat]
  have hAdvd : p^a ∣ (4 : ℕ)^e-1 := pow_padicValNat_dvd
  have hApow := (Nat.pow_le_pow_left hp.two_le a).trans
    (Nat.le_of_dvd (by omega : 0 < (4 : ℕ)^e-1) hAdvd)
  have hpow : 2^a < (2 : ℕ)^(2*e) := calc
    2^a ≤ (4 : ℕ)^e-1 := hApow
    _ < (4 : ℕ)^e := by omega
    _ = (2 : ℕ)^(2*e) := by
      rw [pow_mul]
      rfl
  have ha := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp hpow
  have hFact : padicValNat p (d/e).factorial ≤ d/e := by
    rw [← Nat.factorization_def _ hp]
    exact (Nat.factorization_factorial_le_div_pred hp _).trans (Nat.div_le_self _ _)
  rw [hVal]
  calc
    _ ≤ (a+1)*(d/e) := by
      rw [Nat.add_mul,one_mul]
      exact Nat.add_le_add_left hFact _
    _ ≤ (2*e)*(d/e) := Nat.mul_le_mul_right _ (by omega)
    _ = 2*((d/e)*e) := by ring
    _ ≤ 2*d := Nat.mul_le_mul_left _ (Nat.div_mul_le_self d e)

/-- Any odd-primary subgroup order of a binary symplectic group has
exponent at most twice its rank. -/
theorem odd_prime_power_le_of_dvd_binary_symplectic_order
    {p k d : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (h : p^k ∣ Nat.card (StatedSp d (ZMod 2))) : k ≤ 2*d := by
  have hPos : 0 < Nat.card (StatedSp d (ZMod 2)) := Nat.card_pos
  exact ((hp.pow_dvd_iff_le_factorization hPos.ne').mp h).trans
    (odd_prime_factorization_binary_symplectic_le hp hp2 d)

/-- The order bound and the wire-permutation section bound give a fixed
width cutoff for the defining dimensions of odd classical models. -/
theorem width_le_of_odd_classical_sections {d n k : ℕ}
    (hWire : (d+1)/4 ≤ 2*n-1) (hOrder : n*(n-2)/4 ≤ k) (hVal : k ≤ 2*d) :
    d ≤ 518 := by
  by_cases hn : n ≤ 65
  · omega
  have hmul : 64*n ≤ (n-2)*n := Nat.mul_le_mul_right _ (by omega)
  rw [Nat.mul_comm (n-2) n] at hmul
  omega

end
end AdditiveDichotomyRebuild.NativePauliTransitiveCore
