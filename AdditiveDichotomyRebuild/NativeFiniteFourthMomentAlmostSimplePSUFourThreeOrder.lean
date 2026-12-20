import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimpleProjective
import AdditiveDichotomyRebuild.NativeResidualAlmostSimpleOuter
import AdditiveDichotomyRebuild.NativeSocleCFSGOuter
import CFSG.ClassicalGroups.UnitaryFlag.OrderSylow

/-! The exceptional PSU(4,3) covering case admits a uniform projective order cutoff. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple.PSUOddHigher

open NativeResidualAlmostSimple NativeResidualAlmostSimpleOuter NativeSocleCFSGOuter
open CFSG.Blueprint CFSG.ClassicalGroups.UnitaryFlag CFSG.LocalAnalysis.ComponentInitial
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

private theorem card_psu_four_three_projective {S : Type} [Group S] {p f : ℕ}
    (hS : LieModel S .PSU 4 p f) (hq : p^f=3) : Nat.card S = 3265920 := by
  obtain ⟨⟨hp,hf,-,-⟩,F,hField,hFin,hF,⟨e⟩⟩ :=
    hS.statedClassicalModel_of_ne_zero (by decide)
  let : Field F := hField
  let : Finite F := hFin
  let h : UnitaryFieldData p f F := ⟨hp,hf,by rw [hF,←pow_mul,mul_comm f 2]⟩
  obtain ⟨R,hR⟩ := exists_isHypTransport (r := 2) (ε := 0) h
  have hC := card_hypPSU_mul h (r := 2) (ε := 0)
  rw [card_hypScalars h (by decide),hq] at hC
  have hSU := (card_hypSU h (r := 2) (ε := 0) (by decide)).1
  rw [hq,show Finset.Icc (2:ℕ) (2*2+0) = {2,3,4} by decide] at hSU
  norm_num [Finset.prod_insert,Finset.prod_singleton] at hSU
  have hSU' : Nat.card (hypSU h 2 0) = 13063680 := by exact_mod_cast hSU
  rw [hSU'] at hC
  rw [Nat.card_congr (e.trans (hypPSUEquivStatedProj h hR (by decide)).symm).toEquiv]
  norm_num at hC
  omega

/-- The actual fourth moment rules out the exceptional PSU(4,3) over the
degree range used in the large physical sectors. -/
theorem no_psu_four_three_of_degree_ge_102 {G : Type} {ι : Type*} [Group G] [Fintype G]
    [Fintype ι] [DecidableEq ι] (ρ : G →* Matrix.unitaryGroup ι ℂ)
    (hd : 102 ≤ Fintype.card ι)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) < 4)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    {p f : ℕ} (hq : p^f=3) (hS : LieModel A.simpleSubgroup .PSU 4 p f) : False := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hp := hS.admissible.1
  have hf := hS.admissible.2.1
  have hf1 : f=1 := by
    by_contra he
    have hu := (Nat.pow_le_pow_left hp.two_le 2).trans
      (Nat.pow_le_pow_right hp.pos (show 2 ≤ f by omega))
    rw [hq] at hu
    norm_num at hu
  have houter := outer_card_of_psu_model (MulEquiv.refl A.simpleSubgroup) hS (by decide)
    (by omega)
  rw [hq,hf1] at houter
  have hdiv := index_dvd_card_outer A
  change A.simpleSubgroup.index ∣ Nat.card
    (CFSG.ComponentClassification.OuterAutomorphisms.Outer A.simpleSubgroup) at hdiv
  rw [houter] at hdiv
  norm_num at hdiv
  have hi : A.simpleSubgroup.index ≤ 8 := Nat.le_of_dvd (by decide) hdiv
  have hQ : Nat.card (G ⧸ Subgroup.center G) ≤ 26127360 := by
    rw [← A.simpleSubgroup.card_mul_index,card_psu_four_three_projective hS hq]
    exact Nat.mul_le_mul_left _ hi
  have hpQ : (0 : ℝ) < Nat.card (G ⧸ Subgroup.center G) := Nat.cast_pos.mpr Nat.card_pos
  have hh : Fintype.card ι ^4 < 4 * Nat.card (G ⧸ Subgroup.center G) := by
    exact_mod_cast (degree_pow_four_le_moment_mul_projective_order ρ hm).trans_lt
      (mul_lt_mul_of_pos_right hm hpQ)
  exact (by decide : ¬ (102:ℕ)^4 < 4*26127360)
    (((Nat.pow_le_pow_left hd 4).trans_lt hh).trans_le (Nat.mul_le_mul_left _ hQ))

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple.PSUOddHigher
