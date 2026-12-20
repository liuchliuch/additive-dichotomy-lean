import AdditiveDichotomyRebuild.NativePauliRankThreeCoreUnitary
import CFSG.ClassicalGroups.Unitary.Simple

/-! Simplicity on the actual natural four-element-field matrices in the
ranks coprime to three. -/
namespace AdditiveDichotomyRebuild.NativePauliRankThreeCore

open CFSG.ClassicalGroups.Unitary CFSG.LieType.Universal.Unitary
open CFSG.Assembly.LowTwoRank CFSG.LieType.BorelTits
open scoped commutatorElement

noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [CharP K 2]

omit [DecidableEq K] in
theorem naturalSU_isSimpleGroup (hK : Fintype.card K = 4) {n : ℕ}
    (hn : 4 ≤ n) (h3 : ¬ 3 ∣ n) : IsSimpleGroup (naturalSU K n) := by
  have hK' : Nat.card K = (2^1)^2 := by simp [Nat.card_eq_fintype_card,hK]
  have hσ : IsUnitaryInvolution (sigmaFour K) := isUnitaryInvolution_unitaryInvolution hK'
  have hproj := isSimpleGroup_statedProj_SUid hσ (by omega : 3 ≤ n)
    (fun h => by omega)
  have hscalar : (StatedScalars (Fin n) K).subgroupOf (naturalSU K n) = ⊥ := by
    apply le_antisymm _ bot_le
    intro g hg
    rw [Subgroup.mem_subgroupOf, StatedScalars, MonoidHom.mem_range] at hg
    obtain ⟨u,hu⟩ := hg
    have hdet := ((mem_SUid_iff (σ := sigmaFour K)).mp g.property).1
    rw [← hu, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Matrix.det_diagonal,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hdet
    have hu_n : u^n = 1 := Units.ext (by simpa only [Units.val_pow_eq_pow_val, Units.val_one] using hdet)
    have hu_3 : orderOf u ∣ 3 := by
      rw [← show Nat.card K - 1 = 3 by simp [Nat.card_eq_fintype_card,hK], ← Nat.card_units]
      exact orderOf_dvd_natCard u
    have hcop : Nat.Coprime 3 n := Nat.prime_three.coprime_iff_not_dvd.mpr h3
    have hu1 : u = 1 := orderOf_eq_one_iff.mp <| Nat.dvd_one.mp <|
      hcop.gcd_eq_one ▸ Nat.dvd_gcd hu_3 (orderOf_dvd_of_pow_eq_one hu_n)
    rw [hu1,map_one] at hu
    exact Subgroup.mem_bot.mpr (Subtype.ext hu.symm)
  let e : StatedProj (naturalSU K n) ≃* naturalSU K n :=
    (QuotientGroup.quotientMulEquivOfEq hscalar).trans (QuotientGroup.quotientBot)
  exact e.isSimpleGroup_congr.mp hproj

omit [DecidableEq K] in
theorem naturalSU_noncommutative (hK : Fintype.card K = 4) {n : ℕ}
    (hn : 4 ≤ n) (h3 : ¬ 3 ∣ n) : ∃ a b : naturalSU K n, a*b ≠ b*a := by
  have hK' : Nat.card K = (2^1)^2 := by simp [Nat.card_eq_fintype_card,hK]
  have hσ : IsUnitaryInvolution (sigmaFour K) := isUnitaryInvolution_unitaryInvolution hK'
  let _ : Nontrivial (naturalSU K n) := (naturalSU_isSimpleGroup hK hn h3).toNontrivial
  have hperf := (isPerfect_SUid hσ (by omega : 3 ≤ n) (fun h => by omega)).commutator_eq_top
  by_contra! hc
  obtain ⟨x,hx⟩ := exists_ne (1 : naturalSU K n)
  have hx' : x ∈ commutator (naturalSU K n) := hperf ▸ Subgroup.mem_top x
  have hle : commutator (naturalSU K n) ≤ ⊥ := by
    rw [commutator_def, Subgroup.commutator_le]
    intro g _ h _
    rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm]
    exact hc g h
  exact hx (Subgroup.mem_bot.mp (hle hx'))

end
end AdditiveDichotomyRebuild.NativePauliRankThreeCore
