import AdditiveDichotomyRebuild.NativeBinaryQuadraticLevels
import Mathlib.GroupTheory.GroupAction.Quotient

/-! The actual nonsingular orbit in the rank-three model excludes the
one-dimensional semilinear alternative in the relevant rank ranges. -/
namespace AdditiveDichotomyRebuild.NativePauliRankThreeCore

open NativeBinaryQuadraticLevels
open CFSG.HardMathSupport.Timmesfeld.OrthogonalGeneration

noncomputable section

variable {V G : Type*} [AddCommGroup V] [Module (ZMod 2) V]
  [Fintype V] [DecidableEq V] [Group G] [Fintype G]

omit [DecidableEq V] in
/-- Use the literal orbit of a nonsingular point and its stabilizer. -/
theorem nonsingular_card_dvd_group_card (A : QuadraticForm (ZMod 2) V)
    (ρ : G →* (V ≃ₗ[ZMod 2] V))
    (hA : ∀ g x, A (ρ g x) = A x)
    (p : V) (hp : A p ≠ 0)
    (htrans : ∀ x, A x ≠ 0 → ∃ g, ρ g p = x) :
    (nonsingular A).card ∣ Fintype.card G := by
  classical
  let act : MulAction G V :=
    { smul := fun g x => ρ g x
      one_smul x := by change ρ 1 x = x; rw [map_one]; rfl
      mul_smul g h x := by change ρ (g*h) x = ρ g (ρ h x); rw [map_mul]; rfl }
  let _ : MulAction G V := act
  have hset : MulAction.orbit G p = (nonsingular A : Set V) := by
    ext x
    change (∃ g, ρ g p = x) ↔ x ∈ nonsingular A
    simp only [nonsingular,Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨fun ⟨g,hg⟩ => hg ▸ ((hA g p).trans_ne hp), htrans x⟩
  let : Fintype (MulAction.orbit G p) := Fintype.ofFinite _
  let : Fintype (MulAction.stabilizer G p) := Fintype.ofFinite _
  have hcard := (Fintype.card_congr (Set.equivOfEq hset)).trans (Fintype.card_coe (nonsingular A))
  exact ⟨Fintype.card (MulAction.stabilizer G p),
    (MulAction.card_orbit_mul_card_stabilizer_eq_card_group G p).symm.trans
      (congrArg (fun x => x * Fintype.card (MulAction.stabilizer G p)) hcard)⟩

theorem two_pow_dvd_nonsingular_card {ε : Bool} {k : ℕ} {A : QuadraticForm (ZMod 2) V}
    (hA : IsStdSpace ε A (k+1)) : (2:ℕ)^k ∣ (nonsingular A).card := by
  have h : (2:ℤ)^k ∣ ((nonsingular A).card:ℤ) := by
    rw [(level_cardinalities hA).2,show 2*k+1 = k+(k+1) by omega,pow_add]
    apply dvd_sub (dvd_mul_right _ _)
    cases ε <;> simp
  exact_mod_cast h

private theorem odd_large_factor (k : ℕ) : Odd ((2:ℕ)^(2*(k+1))-1) := by
  have h : 2 ∣ (2:ℕ)^(2*(k+1)) := dvd_pow_self 2 (by omega)
  have hpos : 0 < (2:ℕ)^(2*(k+1)) := by positivity
  obtain ⟨b,hb⟩ := h
  exact Nat.odd_iff.mpr (by omega)

/-- Removing the odd factor of the semilinear order leaves a required
divisibility of twice the rank. -/
theorem two_pow_dvd_twice_rank_of_semilinear_order {k n : ℕ}
    (hn : (2:ℕ)^k ∣ n) (horder : n ∣ ((2:ℕ)^(2*(k+1))-1)*(2*(k+1))) :
    (2:ℕ)^k ∣ 2*(k+1) := by
  have hcop := (odd_large_factor k).coprime_two_left.pow_left k
  exact hcop.dvd_of_dvd_mul_left (hn.trans horder)

theorem not_semilinear_order_odd {k n : ℕ} (hk : 4 ≤ k) (hodd : Odd (k+1))
    (hn : (2:ℕ)^k ∣ n) : ¬ n ∣ ((2:ℕ)^(2*(k+1))-1)*(2*(k+1)) := by
  intro horder
  obtain ⟨u,hu⟩ := (Nat.pow_dvd_pow 2 (show 2 ≤ k by omega)).trans
    (two_pow_dvd_twice_rank_of_semilinear_order hn horder)
  obtain ⟨v,hv⟩ := hodd
  norm_num at hu
  omega

theorem not_semilinear_order_power_two {k a n : ℕ} (ha : 4 ≤ a) (hpow : k+1 = 2^a)
    (hn : (2:ℕ)^k ∣ n) : ¬ n ∣ ((2:ℕ)^(2*(k+1))-1)*(2*(k+1)) := by
  intro horder
  have hd := two_pow_dvd_twice_rank_of_semilinear_order hn horder
  rw [hpow,← pow_succ'] at hd
  have hk := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp hd
  have hle : a ≤ (2:ℕ)^(a-1) := by
    have hh := (Nat.lt_two_pow_self : a-1 < 2^(a-1))
    omega
  have ha' : 2*a ≤ (2:ℕ)^a := by
    calc
      _ ≤ 2*(2:ℕ)^(a-1) := Nat.mul_le_mul_left _ hle
      _ = _ := by rw [← pow_succ',show a-1+1 = a by omega]
  omega

/-- An actual rank-three action of odd rank at least five cannot embed
in a group of the one-dimensional semilinear order. -/
theorem no_semilinear_order_of_odd_model {ε : Bool} {k : ℕ}
    (hk : 4 ≤ k) (hodd : Odd (k+1))
    (A : QuadraticForm (ZMod 2) V) (hstd : IsStdSpace ε A (k+1))
    (ρ : G →* (V ≃ₗ[ZMod 2] V)) (hA : ∀ g x, A (ρ g x) = A x)
    (p : V) (hp : A p ≠ 0) (htrans : ∀ x, A x ≠ 0 → ∃ g, ρ g p = x) :
    ¬ Fintype.card G ∣ ((2:ℕ)^(2*(k+1))-1)*(2*(k+1)) :=
  not_semilinear_order_odd hk hodd
    ((two_pow_dvd_nonsingular_card hstd).trans (nonsingular_card_dvd_group_card A ρ hA p hp htrans))

theorem no_semilinear_order_of_power_two_model {ε : Bool} {k a : ℕ}
    (ha : 4 ≤ a) (hpow : k+1 = 2^a)
    (A : QuadraticForm (ZMod 2) V) (hstd : IsStdSpace ε A (k+1))
    (ρ : G →* (V ≃ₗ[ZMod 2] V)) (hA : ∀ g x, A (ρ g x) = A x)
    (p : V) (hp : A p ≠ 0) (htrans : ∀ x, A x ≠ 0 → ∃ g, ρ g p = x) :
    ¬ Fintype.card G ∣ ((2:ℕ)^(2*(k+1))-1)*(2*(k+1)) :=
  not_semilinear_order_power_two ha hpow
    ((two_pow_dvd_nonsingular_card hstd).trans (nonsingular_card_dvd_group_card A ρ hA p hp htrans))

end
end AdditiveDichotomyRebuild.NativePauliRankThreeCore
