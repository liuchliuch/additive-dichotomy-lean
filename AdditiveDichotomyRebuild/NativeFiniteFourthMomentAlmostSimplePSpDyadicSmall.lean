import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSpDegreeLower
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSpTransvection

/-! The first three dyadic degrees leave two higher-rank odd-prime
symplectic possibilities under the original unitary moment condition. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open CFSG.Blueprint NativeResidualAlmostSimple
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

/-- In degrees sixteen, thirty-two, and sixty-four, the actual source
fourth-moment-two condition leaves only degree sixty-four with an odd
prime symplectic socle of rank at least three over the fields of orders
three or five. The two remaining rank-field pairs are (4,3) and (3,5). -/
theorem psp_higher_moment_two_dyadic_small_candidates {G ι : Type*}
    [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2)
    {j : ℕ} (hj : 4 ≤ j) (hj6 : j ≤ 6) (hd : Fintype.card ι = 2 ^ j)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    {K : Type} [Group K] (e : A.simpleSubgroup ≃* K) {a p : ℕ}
    (ha : 3 ≤ a) (hp : p = 3 ∨ p = 5) (hK : LieModel K .PSp a p 1) :
    j = 6 ∧ (a = 4 ∧ p = 3 ∨ a = 3 ∧ p = 5) := by
  have hl := psp_higher_original_degree_lower ρ hρ A e ha hp hK
  have h16 : 16 ≤ Fintype.card ι := by
    rw [hd]
    exact Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hj
  have h64 : Fintype.card ι ≤ 64 := by
    rw [hd]
    exact Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hj6
  rcases hp with rfl | rfl
  · have ha4 : a ≤ 4 := by
      by_contra! h
      have he : 81 ≤ (3 : ℕ) ^ (a - 1) := Nat.pow_le_pow_right (by decide : 0 < (3 : ℕ)) (by omega : 4 ≤ a - 1)
      omega
    have hne : a ≠ 3 := by
      intro h
      subst a
      exact no_psp_six_three_socle_of_moment_two ρ hρ hm hj hd A e hK
    have ha' : a = 4 := by omega
    subst a
    refine ⟨?_, Or.inl ⟨rfl, rfl⟩⟩
    have hdiv := psp_higher_moment_two_degree_divisibility ρ (by omega) hm A e
      (by decide : 3 ≤ 4) (Or.inl rfl) hK
    rw [hd] at hdiv
    interval_cases j
    · exact False.elim ((by decide : ¬ (_ ∣ _)) hdiv)
    · exact False.elim ((by decide : ¬ (_ ∣ _)) hdiv)
    · rfl
  · have ha' : a = 3 := by
      by_contra h
      have he : 125 ≤ (5 : ℕ) ^ (a - 1) := Nat.pow_le_pow_right (by decide : 0 < (5 : ℕ)) (by omega : 3 ≤ a - 1)
      omega
    subst a
    refine ⟨?_, Or.inr ⟨rfl, rfl⟩⟩
    have hdiv := psp_higher_moment_two_degree_divisibility ρ (by omega) hm A e
      le_rfl (Or.inr rfl) hK
    rw [hd] at hdiv
    interval_cases j
    · exact False.elim ((by decide : ¬ (_ ∣ _)) hdiv)
    · exact False.elim ((by decide : ¬ (_ ∣ _)) hdiv)
    · rfl

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
