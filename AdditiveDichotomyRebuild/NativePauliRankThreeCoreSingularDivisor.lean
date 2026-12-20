import AdditiveDichotomyRebuild.NativePauliRankThreeCore
import AdditiveDichotomyRebuild.NativePauliRankThreeCoreOrbitDivisor

/-! The actual nonzero singular level supplies a second binary period
from the preceding rank, with sign opposite to the nonsingular factor. -/
namespace AdditiveDichotomyRebuild.NativePauliRankThreeCore

open NativeBinaryQuadraticLevels
open CFSG.HardMathSupport.Timmesfeld.OrthogonalGeneration CFSG.Timmesfeld
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {V : Type} {G C : Type*} [AddCommGroup V] [Module (ZMod 2) V]
  [Fintype V] [DecidableEq V] [Group G] [Fintype G] [Group C]

theorem singular_card_factor {ε : Bool} {k : ℕ} {A : QuadraticForm (ZMod 2) V}
    (hA : IsStdSpace ε A (k+1)) :
    (singular A).card = (if ε then 2^k+1 else 2^k-1) *
      (if ε then 2^(k+1)-1 else 2^(k+1)+1) := by
  classical
  have h : ((singular A).card : ℤ) = (((if ε then 2^k+1 else 2^k-1) *
      (if ε then 2^(k+1)-1 else 2^(k+1)+1) : ℕ) : ℤ) := by
    rw [(level_cardinalities hA).1, show 2*k+1 = k+(k+1) by omega, pow_add]
    cases ε <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;>
      push_cast [Nat.cast_sub Nat.one_le_two_pow] <;> simp only [pow_succ' (2:ℤ) k] <;> ring
  exact_mod_cast h

theorem preceding_rank_factor_dvd_card_of_singular_transitive
    {ε : Bool} {k : ℕ} {A : QuadraticForm (ZMod 2) V} (hk : 1 ≤ k)
    (hA : IsStdSpace ε A (k+1))
    (ρ : G →* (V ≃ₗ[ZMod 2] V)) (hpres : ∀ g x, A (ρ g x) = A x)
    (htrans : ∀ x y, x ≠ 0 → y ≠ 0 → A x = 0 → A y = 0 → ∃ g, ρ g x = y) :
    (if ε then 2^k+1 else 2^k-1) ∣ Nat.card G := by
  classical
  obtain ⟨⟨x,hx,hxA⟩,_⟩ := exists_quadratic_level_witnesses hk hA
  let : MulAction G V :=
    { smul := fun g x => ρ g x
      one_smul x := by change ρ 1 x = x; rw [map_one]; rfl
      mul_smul g h x := by change ρ (g*h) x = ρ g (ρ h x); rw [map_mul]; rfl }
  have hset : MulAction.orbit G x = (singular A : Set V) := by
    ext y
    change (∃ g, ρ g x = y) ↔ y ∈ singular A
    simp only [singular,Finset.mem_erase,Finset.mem_filter,Finset.mem_univ,true_and]
    refine ⟨fun ⟨g,hg⟩ => ⟨?_,hg ▸ ((hpres g x).trans hxA)⟩,
      fun ⟨hy,hyA⟩ => htrans x y hx hy hxA hyA⟩
    exact hg ▸ fun h => hx ((ρ g).injective (h.trans (map_zero (ρ g)).symm))
  let : Fintype (MulAction.orbit G x) := Fintype.ofFinite _
  let : Fintype (MulAction.stabilizer G x) := Fintype.ofFinite _
  have hcard := (Fintype.card_congr (Set.equivOfEq hset)).trans (Fintype.card_coe (singular A))
  have hdvd : (singular A).card ∣ Nat.card G := by
    refine ⟨Fintype.card (MulAction.stabilizer G x),?_⟩
    rw [Nat.card_eq_fintype_card,← hcard,MulAction.card_orbit_mul_card_stabilizer_eq_card_group]
  rw [singular_card_factor hA] at hdvd
  exact (dvd_mul_right _ _).trans hdvd

/-- The nonzero singular orbit introduces the primitive period twice the
preceding rank for split type, and the preceding rank for nonsplit type. -/
theorem exists_primitive_divisor_of_singular_transitive
    {ε : Bool} {k : ℕ} {A : QuadraticForm (ZMod 2) V} (hk : 4 ≤ k) (h6 : k ≠ 6)
    (hA : IsStdSpace ε A (k+1))
    (ρ : G →* (V ≃ₗ[ZMod 2] V)) (hpres : ∀ g x, A (ρ g x) = A x)
    (htrans : ∀ x y, x ≠ 0 → y ≠ 0 → A x = 0 → A y = 0 → ∃ g, ρ g x = y)
    (ψ : G →* C) (hψ : Function.Injective ψ) :
    ∃ r : ℕ, IsPrimitivePrimeDivisor r (if ε then 2*k else k) ∧ r ∣ Nat.card C := by
  have h := (preceding_rank_factor_dvd_card_of_singular_transitive (by omega) hA ρ hpres htrans).trans
    (Subgroup.card_dvd_of_injective ψ hψ)
  cases ε
  · obtain ⟨r,hr⟩ := exists_isPrimitivePrimeDivisor (k := k) (by omega) h6
    exact ⟨r,hr,hr.dvd.trans h⟩
  · obtain ⟨r,hr⟩ := exists_isPrimitivePrimeDivisor (k := 2*k) (by omega) (by omega)
    have hrplus := (hr.dvd_add_one_iff (by omega) k).mpr
      ⟨dvd_refl _, Nat.not_dvd_of_pos_of_lt (by omega) (by omega)⟩
    exact ⟨r,hr,hrplus.trans h⟩

end
end AdditiveDichotomyRebuild.NativePauliRankThreeCore
