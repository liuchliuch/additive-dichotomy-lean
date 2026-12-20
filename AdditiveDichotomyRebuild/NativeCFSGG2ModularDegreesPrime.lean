import CFSG.Timmesfeld.Orders.ExceptionalUntwisted
import CFSG.Timmesfeld.Orders.Bang
import CFSG.LieType.Steinberg.G2.Perfect

/-! The actual untwisted G₂ family in the paper has q = 2^s with s ≥ 2.
Its group order and primitive prime are obtained from CFSG, and its
simplicity follows from CFSG's quasisimplicity and center calculation. -/
namespace AdditiveDichotomyRebuild.NativeCFSGG2ModularDegrees
open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.Open
noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

variable {F : Type} [Field F] [Finite F] {s : ℕ}

/-- The actual standard adjoint Chevalley group, with no abstract order
or family membership certificate in the degree statements. -/
abbrev G2 (F : Type) [Field F] := adjointGroup .G2 F

/-- A primitive prime of binary order 6s divides the actual G₂ group.
The exceptional Bang exponent 6 is excluded by the paper's s ≥ 2. -/
theorem exists_dimension_prime (hF : Nat.card F = 2 ^ s) (hs : 2 ≤ s) :
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ orderOf (2 : ZMod p) = 6 * s ∧
      p ∣ Nat.card (G2 F) := by
  obtain ⟨p, hp'⟩ := CFSG.Timmesfeld.exists_isPrimitivePrimeDivisor
    (k := 6 * s) (by omega) (by omega)
  have hord : orderOf (2 : ZMod p) = 6 * s := by
    apply Nat.dvd_antisymm
    · exact orderOf_dvd_of_pow_eq_one
        ((CFSG.Timmesfeld.Bang.dvd_two_pow_sub_one_iff _).mp hp'.dvd)
    · exact (hp'.dvd_sub_one_iff (by omega) _).mp
        ((CFSG.Timmesfeld.Bang.dvd_two_pow_sub_one_iff _).mpr (pow_orderOf_eq_one _))
  have hfac : Nat.card F ^ 6 - 1 ∣ Nat.card (G2 F) := by
    rw [CFSG.Timmesfeld.ExceptionalOrders.card_adjointGroup_G2, ordG2]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  rw [hF, ← pow_mul, Nat.mul_comm s 6] at hfac
  exact ⟨p, hp'.prime, hp'.ne_two (by omega), hord, hp'.dvd.trans hfac⟩

/-- Simplicity for the original G₂ group in the paper's field range. -/
theorem g2_isSimple (hF : Nat.card F = 2 ^ s) (hs : 2 ≤ s) :
    IsSimpleGroup (G2 F) := by
  have hcard : 3 ≤ Nat.card F := by
    rw [hF]
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hs
    norm_num at this
    omega
  have : IsSimpleGroup (G2 F ⧸ Subgroup.center (G2 F)) :=
    (CFSG.LieType.Steinberg.Adjoint.isQuasisimple_g2_of_three_le_card F hcard).2.1
  exact ((QuotientGroup.quotientMulEquivOfEq
    (center_adjointGroup_eq_bot (τ := .G2) (K := F))).trans
      QuotientGroup.quotientBot).symm.isSimpleGroup

theorem g2_center_eq_bot : Subgroup.center (G2 F) = ⊥ := center_adjointGroup_eq_bot

/-- A nontrivial action of the original G₂ group is faithful internally. -/
theorem action_injective_of_ne_one {H : Type*} [Group H]
    (hF : Nat.card F = 2 ^ s) (hs : 2 ≤ s) (ρ : G2 F →* H) (hnt : ρ ≠ 1) :
    Function.Injective ρ := by
  have := g2_isSimple hF hs
  apply (MonoidHom.ker_eq_bot_iff ρ).mp
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal ρ.ker with h | h
  · exact h
  · exact (hnt ((MonoidHom.ker_eq_top_iff (f := ρ)).mp h)).elim

end
end AdditiveDichotomyRebuild.NativeCFSGG2ModularDegrees
