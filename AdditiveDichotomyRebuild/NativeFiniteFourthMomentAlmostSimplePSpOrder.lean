import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSp4

/-! Exact projective order bounds for higher-rank standard odd-prime
symplectic socles and the resulting restrictions on the original action. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open CFSG.Blueprint CFSG.LocalAnalysis.ComponentInitial
open NativeResidualAlmostSimple NativeResidualAlmostSimpleOuter
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

/-- The projective group's order divides the standard covering group
order because its index over the socle divides two. -/
theorem psp_higher_small_projective_order_divisor {Q : Type*} [Group Q] [Finite Q]
    (A : AlmostSimpleData Q) {K : Type} [Group K] (e : A.simpleSubgroup ≃* K)
    {a p : ℕ} (ha : 3 ≤ a) (hp : p = 3 ∨ p = 5) (hK : LieModel K .PSp a p 1) :
    Nat.card Q ∣ p ^ (a ^ 2) * ∏ i ∈ Finset.Icc 1 a, (p ^ (2 * i) - 1) := by
  let N := p ^ (a ^ 2) * ∏ i ∈ Finset.Icc 1 a, (p ^ (2 * i) - 1)
  obtain ⟨hcard, -, -, -, houter⟩ := symplectic_model_outer_two_part_bound K a p 1
    (hK.statedClassicalModel_of_ne_zero (by omega))
  have htwo : Nat.gcd 2 (p - 1) = 2 := by
    rcases hp with rfl | rfl <;> decide
  have ho := houter ha
  rw [pow_one, htwo, one_mul] at ho
  have hi : A.simpleSubgroup.index ∣ 2 := (index_dvd_card_outer A).trans (by
    change Nat.card (CFSG.ComponentClassification.OuterAutomorphisms.Outer A.simpleSubgroup) ∣ 2
    rwa [Nat.card_congr (CFSG.ComponentClassification.OuterAutomorphisms.equivalence e).toEquiv])
  have hQ : Nat.card Q ∣ Nat.card K * 2 := by
    rw [← A.simpleSubgroup.card_mul_index, Nat.card_congr e.toEquiv]
    exact Nat.mul_dvd_mul_left _ hi
  have hdivone : 2 ∣ p ^ (2 * (1 : ℕ)) - 1 := by
    rcases hp with rfl | rfl <;> decide
  have hdiv : 2 ∣ N := by
    apply dvd_mul_of_dvd_right
    exact hdivone.trans (Finset.dvd_prod_of_mem _ (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩))
  have hKcard : Nat.card K = N / 2 := by simpa only [pow_one, htwo, N] using hcard
  rw [hKcard, Nat.div_mul_cancel hdiv] at hQ
  exact hQ

/-- In the unitary moment-two case, the trace-zero degree divides the
explicit standard symplectic covering group order. -/
theorem psp_higher_moment_two_degree_divisibility {G ι : Type*}
    [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hd : 2 ≤ Fintype.card ι)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    {K : Type} [Group K] (e : A.simpleSubgroup ≃* K)
    {a p : ℕ} (ha : 3 ≤ a) (hp : p = 3 ∨ p = 5) (hK : LieModel K .PSp a p 1) :
    Fintype.card ι ^ 2 - 1 ∣ p ^ (a ^ 2) * ∏ i ∈ Finset.Icc 1 a, (p ^ (2 * i) - 1) :=
  (degree_sq_sub_one_dvd_projective_order ρ hd hm).trans
    (psp_higher_small_projective_order_divisor A e ha hp hK)

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
