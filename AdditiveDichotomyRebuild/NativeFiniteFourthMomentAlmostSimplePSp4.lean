import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimpleProjective
import CFSG.LocalAnalysis.ComponentInitial.SymplecticModelOuterTwoPart

/-! The rank-two PSp(4,3) and PSp(4,5) socles cannot appear at dyadic
degree at least sixteen in the original unitary moment-two action. The
order and full outer divisor are theorems on the actual CFSG models. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open CFSG.Blueprint CFSG.LocalAnalysis.ComponentInitial
open NativeResidualAlmostSimple NativeResidualAlmostSimpleOuter
noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

/-- The original projective group's order divides the product of the
exact rank-two socle order and the CFSG bound on its full outer order. -/
theorem psp_four_small_projective_order_divisor {Q : Type*} [Group Q] [Finite Q]
    (A : AlmostSimpleData Q) {K : Type} [Group K] (e : A.simpleSubgroup ≃* K)
    {p : ℕ} (hp : p = 3 ∨ p = 5) (hK : LieModel K .PSp 2 p 1) :
    Nat.card Q ∣ 103680 ∨ Nat.card Q ∣ 18720000 := by
  have hT := symplectic_model_outer_two_part_bound K 2 p 1
    (hK.statedClassicalModel_of_ne_zero (by decide))
  have ho : Nat.card (Outer A.simpleSubgroup) ∣ 4 := by
    change Nat.card (CFSG.ComponentClassification.OuterAutomorphisms.Outer A.simpleSubgroup) ∣ 4
    rw [Nat.card_congr (CFSG.ComponentClassification.OuterAutomorphisms.equivalence e).toEquiv]
    have hh := hT.2.1
    rcases hp with rfl | rfl <;> exact hh
  have hi : A.simpleSubgroup.index ∣ 4 := (index_dvd_card_outer A).trans ho
  have hD : Nat.card Q ∣ Nat.card K * 4 := by
    rw [← A.simpleSubgroup.card_mul_index, Nat.card_congr e.toEquiv]
    exact Nat.mul_dvd_mul_left _ hi
  rcases hp with rfl | rfl
  · left
    have hc : Nat.card K = 25920 := hT.1.trans (by decide)
    rwa [hc] at hD
  · right
    have hc : Nat.card K = 4680000 := hT.1.trans (by decide)
    rwa [hc] at hD

/-- In the paper's dyadic degree range, the actual PSp₄(3) and PSp₄(5)
models are excluded under the original fourth-moment-two hypothesis. -/
theorem no_psp_four_small_socle_of_moment_two {G ι : Type*}
    [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]
    (ρ : G →* Matrix.unitaryGroup ι ℂ)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2)
    {j : ℕ} (hj : 4 ≤ j) (hd : Fintype.card ι = 2 ^ j)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    {K : Type} [Group K] (e : A.simpleSubgroup ≃* K)
    {p : ℕ} (hp : p = 3 ∨ p = 5) (hK : LieModel K .PSp 2 p 1) : False := by
  have h16 : 16 ≤ Fintype.card ι := by
    rw [hd]
    exact Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hj
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  let Q := G ⧸ Subgroup.center G
  have hcases : Nat.card Q ∣ 103680 ∨ Nat.card Q ∣ 18720000 :=
    psp_four_small_projective_order_divisor A e hp hK
  have hm' : FiniteMoment.fourthMoment (fun g => (ρ g).val) < 4 := by rw [hm]; norm_num
  have hmoment := degree_pow_four_le_moment_mul_projective_order ρ hm'
  rw [hm] at hmoment
  have hsize : Fintype.card ι ^ 4 ≤ 2 * Nat.card Q := by exact_mod_cast hmoment
  have hmax : Nat.card Q ≤ 18720000 := by
    rcases hcases with h | h
    · exact (Nat.le_of_dvd (by decide) h).trans (by decide)
    · exact Nat.le_of_dvd (by decide) h
  have hj6 : j ≤ 6 := by
    by_contra hn
    have h128 : 128 ≤ Fintype.card ι := by
      rw [hd]
      exact Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show 7 ≤ j by omega)
    have h := Nat.pow_le_pow_left h128 4
    norm_num at h
    omega
  have hdeg : Fintype.card ι ^ 2 - 1 ∣ Nat.card Q :=
    degree_sq_sub_one_dvd_projective_order ρ (by omega) hm
  have hD : (2 ^ j : ℕ) ^ 2 - 1 ∣ 103680 ∨ (2 ^ j : ℕ) ^ 2 - 1 ∣ 18720000 := by
    rw [← hd]
    exact hcases.imp hdeg.trans hdeg.trans
  interval_cases j
  all_goals exact (by decide : ¬ (_ ∣ 103680 ∨ _ ∣ 18720000)) hD

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
