import AdditiveDichotomyRebuild.NativeCFSGUnitaryModularDegrees
import CFSG.LieType.Universal.Unitary.Clause0

/-! The actual standard SU core at a dyadic logical width is simple
and centerless. We use CFSG's standard projective simplicity and scalar
center, then eliminate the scalar kernel by its order. -/
namespace AdditiveDichotomyRebuild.NativePauliTwoBlockSUCore

open CFSG.Open CFSG.LieType.BorelTits CFSG.LieType.Universal.Unitary
open NativeCFSGUnitaryModularDegrees
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {F : Type} [Field F] [Finite F] [CharP F 2] {n : ℕ}

omit [CharP F 2] in
private theorem scalar_kernel_eq_bot (hF : Nat.card F = 4) (h₃ : ¬ 3 ∣ n) :
    (StatedScalars (Fin n) F).subgroupOf (StatedSU n 2 F) = ⊥ := by
  classical
  let : Fintype F := Fintype.ofFinite F
  have hcard : Fintype.card Fˣ = 3 := by
    rw [Fintype.card_units, ← Nat.card_eq_fintype_card, hF]
  apply le_antisymm ?_ bot_le
  intro g hg
  obtain ⟨z,hz⟩ : ∃ z : Fˣ, Matrix.GeneralLinearGroup.scalar (Fin n) z = g.val := hg
  have hdet : Matrix.GeneralLinearGroup.det g.val = 1 := by
    apply Units.ext
    exact CFSG.Open.StatedAPI.det_of_mem_statedSU g.property
  rw [← hz, Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin] at hdet
  have hz₃ : z^3 = 1 := by
    rw [← hcard]
    exact pow_card_eq_one
  have hz₁ : z = 1 := by
    rcases (Nat.dvd_prime Nat.prime_three).mp (orderOf_dvd_of_pow_eq_one hz₃) with h | h
    · exact orderOf_eq_one_iff.mp h
    · exact (h₃ (h ▸ orderOf_dvd_of_pow_eq_one hdet)).elim
  apply Subgroup.mem_bot.mpr
  apply Subtype.ext
  rw [← hz, hz₁, map_one]
  rfl

theorem simple_centerless_su (hF : Nat.card F = 4) (hn : 5 ≤ n) (h₃ : ¬ 3 ∣ n) :
    IsSimpleGroup (StandardSU F n) ∧ Subgroup.center (StandardSU F n) = ⊥ := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hF' : Nat.card F = (2^1)^2 := hF
  have hnq : (n, (2:ℕ)^1) ≠ (3,2) := by
    intro h
    have he := congrArg Prod.fst h
    change n = 3 at he
    omega
  let E : StandardSU F n ≃* StatedSU n 2 F := equivStatedSU (p := 2) (f := 1) hF' n
  have hS : CFSG.IsQuasisimple (StatedSU n 2 F) ∧
      Subgroup.center (StatedSU n 2 F) =
        (StatedScalars (Fin n) F).subgroupOf (StatedSU n 2 F) :=
    isQuasisimple_statedSU_of_card (p := 2) (f := 1) hF' (by omega) hnq
  have hb := scalar_kernel_eq_bot hF h₃
  let C : StatedProj (StatedSU n 2 F) ≃* StatedSU n 2 F :=
    (QuotientGroup.quotientMulEquivOfEq hb).trans QuotientGroup.quotientBot
  let : IsSimpleGroup (StatedProj (StatedSU n 2 F)) :=
    CFSG.ClassicalGroups.Unitary.isSimpleGroup_statedProj_statedSU F 2 1 hF' n (by omega) hnq
  refine ⟨(E.trans C.symm).isSimpleGroup, ?_⟩
  apply Subgroup.map_injective (f := E.toMonoidHom) E.injective
  calc
    _ = Subgroup.center (StatedSU n 2 F) := Subgroup.map_center_eq E
    _ = ⊥ := hS.2.trans hb
    _ = _ := (Subgroup.map_bot E.toMonoidHom).symm

theorem simple_centerless_su_of_dyadic (hF : Nat.card F = 4) {a : ℕ} (hn : 5 ≤ 2^a) :
    IsSimpleGroup (StandardSU F (2^a)) ∧ Subgroup.center (StandardSU F (2^a)) = ⊥ := by
  apply simple_centerless_su hF hn
  intro h
  have := Nat.prime_eq_prime_of_dvd_pow Nat.prime_three Nat.prime_two h
  omega

end
end AdditiveDichotomyRebuild.NativePauliTwoBlockSUCore
