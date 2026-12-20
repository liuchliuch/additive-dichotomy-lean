import AdditiveDichotomyRebuild.NativePauliRankThreeCoreOrder
import AdditiveDichotomyRebuild.NativePauliTransitiveCoreEvenSymplectic

/-! The sign-dependent odd factor in the actual nonsingular orbit
supplies a prime with binary order divisible by the rank. -/
namespace AdditiveDichotomyRebuild.NativePauliRankThreeCore

open NativeBinaryQuadraticLevels
open NativePauliTransitiveCore (orderOf_two_of_primitive_prime)
open CFSG.HardMathSupport.Timmesfeld.OrthogonalGeneration
open CFSG.Timmesfeld

noncomputable section

variable {V G C : Type*} [AddCommGroup V] [Module (ZMod 2) V]
  [Fintype V] [Group G] [Fintype G] [Group C]

private theorem nonsingular_card_factor {ε : Bool} {k : ℕ} {A : QuadraticForm (ZMod 2) V}
    (hA : IsStdSpace ε A (k+1)) :
    (nonsingular A).card = (if ε then 2^(k+1)-1 else 2^(k+1)+1)*2^k := by
  classical
  have h : ((nonsingular A).card : ℤ) =
      (((if ε then 2^(k+1)-1 else 2^(k+1)+1)*2^k : ℕ) : ℤ) := by
    rw [(level_cardinalities hA).2, show 2*k+1 = k+(k+1) by omega, pow_add]
    cases ε <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;>
      push_cast [Nat.cast_sub Nat.one_le_two_pow] <;> ring
  exact_mod_cast h

/-- The odd factor of the nonsingular level size divides the order of
any group transitive on that level. -/
theorem sign_factor_dvd_card_of_nonsingular_transitive
    {ε : Bool} {k : ℕ} {A : QuadraticForm (ZMod 2) V}
    (hA : IsStdSpace ε A (k+1))
    (ρ : G →* (V ≃ₗ[ZMod 2] V)) (hpres : ∀ g x, A (ρ g x) = A x)
    (htrans : ∀ x y, A x ≠ 0 → A y ≠ 0 → ∃ g, ρ g x = y) :
    (if ε then 2^(k+1)-1 else 2^(k+1)+1) ∣ Nat.card G := by
  classical
  have hfactor := nonsingular_card_factor hA
  have hpos : 0 < (nonsingular A).card := by
    rw [hfactor]
    apply Nat.mul_pos _ (by positivity)
    have hpow := Nat.one_lt_two_pow (by omega : k+1 ≠ 0)
    cases ε <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> omega
  obtain ⟨p,hp⟩ := Finset.card_pos.mp hpos
  simp only [nonsingular, Finset.mem_filter, Finset.mem_univ, true_and] at hp
  have hcard := nonsingular_card_dvd_group_card A ρ hpres p hp (fun y hy => htrans p y hp hy)
  rw [hfactor, ← Nat.card_eq_fintype_card] at hcard
  exact (dvd_mul_right _ _).trans hcard

/-- The split and nonsplit orbit factors contribute primitives of binary
orders `k+1` and `2*(k+1)` respectively. The resulting prime divides
the order of any group into which the action group embeds. -/
theorem exists_prime_binary_order_dvd_of_nonsingular_transitive
    {ε : Bool} {k : ℕ} {A : QuadraticForm (ZMod 2) V}
    (hk : 4 ≤ k) (h6 : k+1 ≠ 6) (hA : IsStdSpace ε A (k+1))
    (ρ : G →* (V ≃ₗ[ZMod 2] V)) (hpres : ∀ g x, A (ρ g x) = A x)
    (htrans : ∀ x y, A x ≠ 0 → A y ≠ 0 → ∃ g, ρ g x = y)
    (ψ : G →* C) (hψ : Function.Injective ψ) :
    ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ k+1 ∣ orderOf (2 : ZMod q) ∧ q ∣ Nat.card C := by
  have hcard := (sign_factor_dvd_card_of_nonsingular_transitive hA ρ hpres htrans).trans
    (Subgroup.card_dvd_of_injective ψ hψ)
  cases ε
  · obtain ⟨q,hq⟩ := exists_isPrimitivePrimeDivisor (k := 2*(k+1)) (by omega) (by omega)
    have hfac : 2^(2*(k+1))-1 = (2^(k+1)-1)*(2^(k+1)+1) := by
      rw [mul_comm 2 (k+1), pow_mul]
      have hpow : 1 ≤ (2:ℕ)^(k+1) := Nat.one_le_two_pow
      have hsquare : 1 ≤ ((2:ℕ)^(k+1))^2 := Nat.one_le_pow _ _ hpow
      zify [hpow, hsquare]
      ring
    have hqplus : q ∣ 2^(k+1)+1 :=
      (hq.prime.dvd_mul.mp (hfac ▸ hq.dvd)).resolve_left (hq.2.2 (k+1) (by omega) (by omega))
    refine ⟨q, hq.prime, hq.ne_two (by omega), ?_, hqplus.trans (by simpa using hcard)⟩
    rw [orderOf_two_of_primitive_prime (by omega) hq]
    exact dvd_mul_left _ _
  · obtain ⟨q,hq⟩ := exists_isPrimitivePrimeDivisor (k := k+1) (by omega) h6
    refine ⟨q, hq.prime, hq.ne_two (by omega), ?_, hq.dvd.trans (by simpa using hcard)⟩
    rw [orderOf_two_of_primitive_prime (by omega) hq]

end
end AdditiveDichotomyRebuild.NativePauliRankThreeCore
