import AdditiveDichotomyRebuild.NativeCFSGAlternatingLargeCover
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlternatingSplitKlein
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimpleOddAlternating
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlternatingSignedDegrees

/-! A large-degree, small-moment alternating socle must act through
its nonsplit perfect double cover. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open NativeResidualAlmostSimple NativeCFSGAlternatingLargeCover
open NativeExtraspecialOperatorBasis
open CFSG.GH74.Uniqueness.SU.SU13.TA

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {G ι : Type} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]

private theorem actual_alternatingLift_or_twoCover
    (ρ : G →* Matrix.unitaryGroup ι ℂ)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) < 4)
    (hd : 32 ≤ Fintype.card ι)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    {n : ℕ} (e : A.simpleSubgroup ≃* AltGroup n) :
    8 ≤ n ∧ (Nonempty (AlternatingSocleLift A n e) ∨
      TwoCover (e.toMonoidHom.comp (socleLiftProjection A))) := by
  have hn : 8 ≤ n := by
    by_contra! h
    exact no_small_alternating_socle_of_small_fourth_moment ρ hm hd A (by omega) e
  let q := e.toMonoidHom.comp (socleLiftProjection A)
  let : Group.IsPerfect (socleLift A) := socleLift_perfect A
  have hk : q.ker = (socleLiftProjection A).ker := by
    ext g
    exact e.map_eq_one_iff
  obtain hi | ht := alternating_twoCover_or_injective hn q
    (e.surjective.comp (socleLiftProjection_surjective A)) (hk ▸ socleLiftProjection_ker_central A)
  · exact ⟨hn,Or.inl (nonempty_alternatingSocleLift_of_injective A hn e
      (fun a b h => hi (congrArg e h)))⟩
  · exact ⟨hn,Or.inr ht⟩

theorem alternating_twoCover_of_moment_two
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hf : Function.Injective ρ)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2)
    (hd : 32 ≤ Fintype.card ι)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    {n : ℕ} (e : A.simpleSubgroup ≃* AltGroup n) :
    TwoCover (e.toMonoidHom.comp (socleLiftProjection A)) := by
  let : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨hn,hs | ht⟩ := actual_alternatingLift_or_twoCover ρ (by rw [hm]; norm_num) hd A e
  · obtain ⟨s⟩ := hs
    exact (no_alternating_socle_of_moment_two_of_lift ρ hf hm (by omega) hn s
      (alternatingCycleTracelessPlus_ne_zero_of_split s ρ (by omega) hf)).elim
  · exact ht

theorem alternating_twoCover_of_moment_three
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hf : Function.Injective ρ)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3)
    (hd : 32 ≤ Fintype.card ι) (B : MatUnit ι)
    {t : ℝ} (hts : t = 1 ∨ t = -1)
    (hSym : (B : Mat ι).transpose = (t : ℂ) • (B : Mat ι))
    (hB : ∀ g, (ρ g).val * (B : Mat ι) * (ρ g).val.transpose = (B : Mat ι))
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    {n : ℕ} (e : A.simpleSubgroup ≃* AltGroup n) :
    TwoCover (e.toMonoidHom.comp (socleLiftProjection A)) := by
  let : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨hn,hs | ht⟩ := actual_alternatingLift_or_twoCover ρ (by rw [hm]; norm_num) hd A e
  · obtain ⟨s⟩ := hs
    have hU := alternating_formFixed_dimension_unsigned_of_form_sign s ρ hn (by omega)
      (alternatingCycleTracelessPlus_ne_zero_of_split s ρ (by omega) hf) B hts hSym hB hm
    have hS := alternating_formAntiFixed_dimension_signed_of_form_sign s ρ hn (by omega)
      hf B hts hSym hB hm
    rcases hts with rfl | rfl
    · exact (triple_orthogonal_dimensions_incompatible (by exact_mod_cast hn)
        (by exact_mod_cast (show 5 ≤ Fintype.card ι by omega)) hU hS).elim
    · simp only [← sub_eq_add_neg,sub_neg_eq_add] at hU hS
      exact (triple_symplectic_dimensions_incompatible (by exact_mod_cast hn)
        (by exact_mod_cast (show 5 ≤ Fintype.card ι by omega)) hU hS).elim
  · exact ht

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
