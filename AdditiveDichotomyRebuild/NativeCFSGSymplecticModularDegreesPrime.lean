import CFSG.LocalAnalysis.ComponentInitial.SymplecticFlagOrder
import CFSG.Timmesfeld.Orders.Bang
import CFSG.ClassicalGroups.Symplectic.Simple
import CFSG.Open.StatedAPI

/-! Internal primitive-prime construction for the actual symplectic family
in the paper's range bs ≥ 4.  The multiplicative order is over F₂, so it
already includes the extension-field degree s. -/
namespace AdditiveDichotomyRebuild.NativeCFSGSymplecticModularDegrees
open CFSG.Open
noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

variable {F : Type} [Field F] [Finite F] {b s : ℕ}

theorem rank_pos_of_four_le (hbs : 4 ≤ b * s) : 1 ≤ b ∧ 1 ≤ s := by
  constructor <;> by_contra h
  · have : b = 0 := by omega
    simp [this] at hbs
  · have : s = 0 := by omega
    simp [this] at hbs

/-- The standard group's order supplies an actual prime with binary order
2bs.  No primitive-divisor or group-order certificate is an input. -/
theorem exists_dimension_prime (hF : Nat.card F = 2 ^ s) (hbs : 4 ≤ b * s) :
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ orderOf (2 : ZMod p) = 2 * b * s ∧
      p ∣ Nat.card (StatedSp b F) := by
  have hlarge : 8 ≤ 2 * b * s := by nlinarith
  obtain ⟨p, hp'⟩ := CFSG.Timmesfeld.exists_isPrimitivePrimeDivisor
    (k := 2 * b * s) (by omega) (by omega)
  have hp := hp'.prime
  have hp2 := hp'.ne_two (by omega : 0 < 2 * b * s)
  have hpdiv := hp'.dvd
  have hpow (k : ℕ) : p ∣ 2 ^ k - 1 ↔ (2 : ZMod p) ^ k = 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub Nat.one_le_two_pow]
    push_cast
    exact sub_eq_zero
  have h1 : (2 : ZMod p) ^ (2 * b * s) = 1 := (hpow _).mp hpdiv
  have hpos : 0 < orderOf (2 : ZMod p) :=
    orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨_, by omega, h1⟩)
  have hle : orderOf (2 : ZMod p) ≤ 2 * b * s :=
    Nat.le_of_dvd (by omega) (orderOf_dvd_of_pow_eq_one h1)
  have hord : orderOf (2 : ZMod p) = 2 * b * s := by
    by_contra hne
    exact hp'.2.2 _ hpos (lt_of_le_of_ne hle hne) ((hpow _).mpr (pow_orderOf_eq_one _))
  have hfac : Nat.card F ^ (2 * b) - 1 ∣ Nat.card (StatedSp b F) := by
    rw [CFSG.LocalAnalysis.ComponentInitial.SymplecticFlag.card_statedSp]
    exact dvd_mul_of_dvd_right
      (Finset.dvd_prod_of_mem (fun j => Nat.card F ^ (2 * j) - 1)
        (Finset.mem_Icc.mpr ⟨(rank_pos_of_four_le hbs).1, le_rfl⟩)) _
  rw [hF, ← pow_mul, Nat.mul_comm s (2 * b)] at hfac
  exact ⟨p, hp, hp2, hord, hpdiv.trans hfac⟩

omit [Field F] [Finite F] in
theorem symplectic_family_condition (hF : Nat.card F = 2 ^ s) (hbs : 4 ≤ b * s) :
    (Infinite F ∨ 4 ≤ Nat.card F) ∨
      (Nat.card F = 3 ∧ 2 ≤ b) ∨ (Nat.card F = 2 ∧ 3 ≤ b) := by
  have hs := (rank_pos_of_four_le hbs).2
  by_cases hs1 : s = 1
  · right; right
    refine ⟨by simpa only [hs1, pow_one] using hF, ?_⟩
    have : 4 ≤ b := by simpa [hs1] using hbs
    omega
  · left; right
    rw [hF]
    exact (show (4 : ℕ) = 2 ^ 2 by decide) ▸
      Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ s by omega)

omit [Finite F] in
/-- Simplicity is proved for the original standard symplectic group.
Characteristic two makes its scalar quotient map bijective. -/
theorem statedSp_isSimple [CharP F 2] (hF : Nat.card F = 2 ^ s) (hbs : 4 ≤ b * s) :
    IsSimpleGroup (StatedSp b F) := by
  have : IsSimpleGroup (StatedProj (StatedSp b F)) :=
    CFSG.ClassicalGroups.Symplectic.isSimpleGroup_statedProj_statedSp F b
      (rank_pos_of_four_le hbs).1 (symplectic_family_condition hF hbs)
  have hbij : Function.Bijective (QuotientGroup.mk'
      ((StatedScalars (Fin b ⊕ Fin b) F).subgroupOf (StatedSp b F))) :=
    ⟨(MonoidHom.ker_eq_bot_iff _).mp (by
      rw [QuotientGroup.ker_mk', CFSG.Open.StatedAPI.statedScalars_subgroupOf_statedSp_eq_bot]),
      QuotientGroup.mk'_surjective _⟩
  exact (MulEquiv.ofBijective _ hbij).isSimpleGroup

omit [Finite F] in
/-- The actual standard symplectic group has trivial center in
characteristic two, by CFSG's full matrix centralizer calculation. -/
theorem statedSp_center_eq_bot [CharP F 2] : Subgroup.center (StatedSp b F) = ⊥ := by
  have hc : Subgroup.center (StatedSp b F) =
      (StatedScalars (Fin b ⊕ Fin b) F).subgroupOf (StatedSp b F) := by
    rw [CFSG.ClassicalGroups.Symplectic.statedSp_eq_GLSymplectic]
    exact CFSG.ClassicalGroups.Symplectic.center_GLSymplectic_eq
  rw [hc, CFSG.Open.StatedAPI.statedScalars_subgroupOf_statedSp_eq_bot]

omit [Finite F] in
/-- Nontriviality alone forces faithfulness for this actual standard
family; irreducibility is not required. -/
theorem action_injective_of_ne_one [CharP F 2] {H : Type*} [Group H]
    (hF : Nat.card F = 2 ^ s) (hbs : 4 ≤ b * s) (ρ : StatedSp b F →* H)
    (hnt : ρ ≠ 1) : Function.Injective ρ := by
  have := statedSp_isSimple hF hbs
  apply (MonoidHom.ker_eq_bot_iff ρ).mp
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal ρ.ker with h | h
  · exact h
  · exact (hnt ((MonoidHom.ker_eq_top_iff (f := ρ)).mp h)).elim

end
end AdditiveDichotomyRebuild.NativeCFSGSymplecticModularDegrees
