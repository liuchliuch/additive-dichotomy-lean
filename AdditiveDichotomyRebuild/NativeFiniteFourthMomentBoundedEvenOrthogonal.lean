import AdditiveDichotomyRebuild.NativeFiniteFourthMomentEvenOrthogonalRootNormalizer

/-! Once both signs in the large-field range are excluded, every
bounded-rank candidate is outside the sufficiently large degrees. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open NativeResidualAlmostSimple NativeResidualAlmostSimpleOuter NativeExtraspecialOperatorBasis
open CFSG.Blueprint NativePauliTransitiveCore
open scoped BigOperators

noncomputable section
set_option backward.isDefEq.respectTransparency false

def evenOrthogonalBoundedRankCutoff (aMax : ℕ) : ℕ :=
  4 * (∑ a ∈ Finset.range (aMax+1), ∑ f ∈ Finset.range 18,
    (6*f)*(orthogonalOrder true a f+orthogonalOrder false a f))+1

/-- At any fixed rank bound there is a uniform arbitrary-degree cutoff
for the actual even orthogonal family, including nonsplit models. -/
theorem no_bounded_rank_even_orthogonal_socle_of_fourthMoment
    {G ι : Type} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {a f aMax : ℕ} {split : Bool}
    (ha : a ≤ aMax) (hd : 4 ≤ Fintype.card ι)
    (hCut : evenOrthogonalBoundedRankCutoff aMax ≤ Fintype.card ι)
    (hModel : LieModel A.simpleSubgroup (if split then .POmegaPlus else .POmegaMinus) a 2 f)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2 ∨
      ∃ T : Mat ι, T ≠ 0 ∧ (∀ g, (ρ g).val*T*(ρ g).val.transpose = T) ∧
        FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3) :
    False := by
  have ⟨hfpos,ha4⟩ : 1 ≤ f ∧ 4 ≤ a := by
    cases split <;> exact hModel.admissible.2
  by_cases hf : 18 ≤ f
  · exact no_large_even_orthogonal_socle_of_fourthMoment ρ hρ A hf hd hModel hm
  · let P := G ⧸ Subgroup.center G
    let S := A.simpleSubgroup
    let N := ∑ a ∈ Finset.range (aMax+1), ∑ f ∈ Finset.range 18,
      (6*f)*(orthogonalOrder true a f+orthogonalOrder false a f)
    have hStd := hModel.statedClassicalModel_of_ne_zero (by omega)
    have hOrd := card_even_projective_orthogonal_of_model hStd
    have hIndex : A.simpleSubgroup.index ≤ 6*f := by
      have h := Nat.le_of_dvd Nat.card_pos (index_dvd_card_outer A)
      cases split
      · exact h.trans ((even_orthogonal_minus_outer_control hStd).1.trans (by omega))
      · exact h.trans (even_orthogonal_plus_outer_control hStd).1
    have hCard : Nat.card P ≤ N := by
      rw [← S.card_mul_index,hOrd]
      have hsum : orthogonalOrder split a f ≤
          orthogonalOrder true a f+orthogonalOrder false a f := by cases split <;> omega
      calc
        _ ≤ (orthogonalOrder true a f+orthogonalOrder false a f)*(6*f) :=
          Nat.mul_le_mul hsum hIndex
        _ = (6*f)*(orthogonalOrder true a f+orthogonalOrder false a f) := mul_comm _ _
        _ ≤ (∑ f ∈ Finset.range 18,
            (6*f)*(orthogonalOrder true a f+orthogonalOrder false a f)) :=
          Finset.single_le_sum (f := fun f => (6*f)*(orthogonalOrder true a f+orthogonalOrder false a f))
            (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
        _ ≤ N := Finset.single_le_sum (f := fun a => ∑ f ∈ Finset.range 18,
            (6*f)*(orthogonalOrder true a f+orthogonalOrder false a f))
          (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
    have hlt : FiniteMoment.fourthMoment (fun g => (ρ g).val) < 4 := by
      rcases hm with h | ⟨_,_,_,h⟩ <;> rw [h] <;> norm_num
    letI : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
    have hN : Fintype.card ι ^ 4 < 4*Nat.card P := by
      have hpos : 0 < (Nat.card P : ℝ) := Nat.cast_pos.mpr Nat.card_pos
      exact_mod_cast (degree_pow_four_le_moment_mul_projective_order ρ hlt).trans_lt
        (mul_lt_mul_of_pos_right hlt hpos)
    have hD : Fintype.card ι ≤ Fintype.card ι ^ 4 := by
      simpa only [pow_one] using Nat.pow_le_pow_right
        (show 0 < Fintype.card ι by omega) (by decide : 1 ≤ 4)
    have hfN : 4*N+1 ≤ Fintype.card ι := hCut
    have hUpper := hD.trans_lt (hN.trans_le (Nat.mul_le_mul_left 4 hCard))
    omega

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
