import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimpleProjective
import CFSG.Adapters.StatedClassicalSmallOrders
import CFSG.LocalAnalysis.ComponentInitial.LinearCoverModel
import CFSG.LocalAnalysis.ComponentInitial.LinearTwoOuterOrder

/-! The projective order for a rank-one binary linear socle is bounded
by its actual CFSG group order times its field automorphism degree. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open CFSG.Blueprint CFSG.LocalAnalysis.ComponentInitial CFSG.Open.StatedAPI
open NativeResidualAlmostSimple NativeResidualAlmostSimpleOuter
noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

private theorem odd_two_pow_sub_one {s : ℕ} (hs : 1 ≤ s) : Odd ((2 : ℕ) ^ s - 1) := by
  obtain ⟨k, hk⟩ : Even ((2 : ℕ) ^ s) := Nat.even_pow.mpr ⟨even_two, by omega⟩
  have := Nat.pow_le_pow_right (by decide : 0 < 2) hs
  norm_num at this
  exact ⟨k - 1, by omega⟩

/-- The full outer order of the actual standard projective group divides
the binary extension degree. -/
theorem card_outer_psl_two_even_dvd {K : Type} [Group K]
    {s : ℕ} (hs : 1 ≤ s) (hK : LieModel K .PSL 2 2 s) :
    Nat.card (Outer K) ∣ s := by
  obtain ⟨F, _, _, hF, ⟨e⟩⟩ := LinearCover.exists_mulEquiv_projectiveSL_of_lieModel hK
  let e' : K ≃* Matrix.ProjectiveSpecialLinearGroup (Fin 2) F :=
    e.trans (LinearCover.projectiveSpecialLinearEquivProjectiveSL 2 F).symm
  have hout := (linear_two_outer_order_divisor Nat.prime_two F hF).2 K ⟨e'⟩
  rw [((Nat.coprime_two_left).mpr (odd_two_pow_sub_one hs)).gcd_eq_one, mul_one] at hout
  exact hout

/-- The actual projective ambient group of an almost-simple realization
with PSL₂(2^s) socle has order at most s·2^s·((2^s)^2−1). -/
theorem projective_order_le_psl_two_even {Q : Type*} [Group Q] [Finite Q]
    (A : AlmostSimpleData Q) {K : Type} [Group K] (e : A.simpleSubgroup ≃* K)
    {s : ℕ} (hs : 1 ≤ s) (hK : LieModel K .PSL 2 2 s) :
    Nat.card Q ≤ s * (2 ^ s * ((2 ^ s) ^ 2 - 1)) := by
  have hout : Nat.card (Outer A.simpleSubgroup) ∣ s := by
    change Nat.card (CFSG.ComponentClassification.OuterAutomorphisms.Outer A.simpleSubgroup) ∣ s
    rw [Nat.card_congr (CFSG.ComponentClassification.OuterAutomorphisms.equivalence e).toEquiv]
    exact card_outer_psl_two_even_dvd hs hK
  have hidx : A.simpleSubgroup.index ∣ s := (index_dvd_card_outer A).trans hout
  have hcard : Nat.card A.simpleSubgroup = 2 ^ s * ((2 ^ s) ^ 2 - 1) := by
    rw [Nat.card_congr e.toEquiv]
    exact card_of_statedClassicalModel_psl_two_two (hK.statedClassicalModel (by decide))
  rw [← A.simpleSubgroup.card_mul_index, hcard, Nat.mul_comm s]
  exact Nat.mul_le_mul_left _ (Nat.le_of_dvd (by omega) hidx)

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
