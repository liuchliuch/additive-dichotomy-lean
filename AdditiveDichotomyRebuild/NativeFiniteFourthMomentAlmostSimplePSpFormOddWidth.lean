import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSpFormExclusion

/-! The odd dyadic exponent occurring in the paper rules out the
remaining alternating prime-five degree at moment three. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open CFSG.Open CFSG.Blueprint NativeResidualAlmostSimple NativePauliMomentOrbits
open NativeExtraspecialOperatorBasis NativeClassTwoOperatorSystemRepresentatives
open scoped Matrix
noncomputable section
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

variable {G ι : Type*} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]

private theorem no_five_alternating_degree_of_odd_exponent {a j : ℕ}
    (ha : a ≠ 0) (hj : Odd j) : 2 * (2 : ℤ) ^ j ≠ (5 : ℤ) ^ a + 3 := by
  rintro h
  obtain ⟨k, hk⟩ := hj
  have hm := congrArg (Int.castRingHom (ZMod 5)) h
  change ((2 * (2 : ℤ) ^ j : ℤ) : ZMod 5) = (((5 : ℤ) ^ a + 3 : ℤ) : ZMod 5) at hm
  push_cast at hm
  rw [show (5 : ZMod 5) = 0 by decide, zero_pow ha, zero_add] at hm
  have hsq : ∀ z : ZMod 5, z ^ 2 ≠ 3 := by decide
  apply hsq ((2 : ZMod 5) ^ (k + 1))
  rw [← pow_mul, show (k + 1) * 2 = j + 1 by omega, pow_succ']
  exact hm

/-- Higher-rank symplectic socles over three or five are excluded at
fourth moment three with the literal invariant tensor in odd dyadic
exponent. Both transpose signs are included. -/
theorem no_psp_higher_odd_dyadic_socle_of_moment_three
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (B : Mat ι) (hB0 : B ≠ 0)
    (hB : ∀ g, (ρ g).val * B * (ρ g).val.transpose = B)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3)
    {j : ℕ} (hj : 4 ≤ j) (hjOdd : Odd j) (hd : Fintype.card ι = 2 ^ j)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {K : Type} [Group K]
    (e : A.simpleSubgroup ≃* K) {a p : ℕ} (ha : 3 ≤ a) (hp : p = 3 ∨ p = 5)
    (hK : LieModel K .PSp a p 1) : False :=
  no_five_alternating_degree_of_odd_exponent (by omega) hjOdd
    (psp_higher_dyadic_moment_three_reduction ρ hρ B hB0 hB hm hj hd A e ha hp hK).2.2

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
