import Mathlib

/-! Incidence between consecutive levels of the Boolean lattice.
Counting common upper and lower neighbors gives the commutation
identity underlying the unsigned triple permutation module. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open Finset
open scoped BigOperators Matrix

noncomputable section
set_option backward.isDefEq.respectTransparency false

abbrev SubsetsOfSize (n k : ℕ) := {s : Finset (Fin n) // s.card = k}

private def subsetsAsPowersetCard (n k : ℕ) :
    SubsetsOfSize n k ≃ (Finset.univ : Finset (Fin n)).powersetCard k where
  toFun s := ⟨s.val, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, s.property⟩⟩
  invFun s := ⟨s.val, (Finset.mem_powersetCard.mp s.property).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem card_subsetsOfSize (n k : ℕ) :
    Fintype.card (SubsetsOfSize n k) = n.choose k := by
  rw [Fintype.card_congr (subsetsAsPowersetCard n k), Fintype.card_coe,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private theorem card_supersets {n r : ℕ} (s : Finset (Fin n)) (hs : s.card ≤ r) :
    Fintype.card {t : SubsetsOfSize n r // s ⊆ t.val} = (n - s.card).choose (r - s.card) := by
  let F := ((Finset.univ : Finset (Fin n)).powersetCard r).filter (s ⊆ ·)
  let e : {t : SubsetsOfSize n r // s ⊆ t.val} ≃ F :=
    ⟨fun t => ⟨t.val.val, mem_filter.mpr
      ⟨mem_powersetCard.mpr ⟨subset_univ _, t.val.property⟩, t.property⟩⟩,
     fun t => ⟨⟨t.val, (mem_powersetCard.mp (mem_filter.mp t.property).1).2⟩,
      (mem_filter.mp t.property).2⟩,
     fun _ => rfl, fun _ => rfl⟩
  rw [Fintype.card_congr e, Fintype.card_coe]
  exact (card_filter_powersetCard_subset s _ r (subset_univ _) hs).trans (by simp)

private theorem card_subsets {n r : ℕ} (s : Finset (Fin n)) :
    Fintype.card {t : SubsetsOfSize n r // t.val ⊆ s} = s.card.choose r := by
  let e : {t : SubsetsOfSize n r // t.val ⊆ s} ≃ s.powersetCard r :=
    ⟨fun t => ⟨t.val.val, mem_powersetCard.mpr ⟨t.property, t.val.property⟩⟩,
     fun t => ⟨⟨t.val, (mem_powersetCard.mp t.property).2⟩, (mem_powersetCard.mp t.property).1⟩,
     fun _ => rfl, fun _ => rfl⟩
  rw [Fintype.card_congr e, Fintype.card_coe, card_powersetCard]

def unsignedSubsetIncidence (n k : ℕ) :
    Matrix (SubsetsOfSize n (k + 1)) (SubsetsOfSize n k) ℂ :=
  fun T S => if S.val ⊆ T.val then 1 else 0

private theorem sum_indicator_card {A : Type*} [Fintype A] (P : A → Prop) [DecidablePred P] :
    (∑ x : A, if P x then (1 : ℂ) else 0) = (Fintype.card {x // P x} : ℂ) := by
  rw [Fintype.card_subtype]
  simp [Finset.sum_filter]

private theorem upper_neighbors_count (n k : ℕ) (s t : SubsetsOfSize n k) :
    ((unsignedSubsetIncidence n k).transpose * unsignedSubsetIncidence n k) s t =
      if h : (s.val ∪ t.val).card ≤ k + 1 then
        ((n - (s.val ∪ t.val).card).choose (k + 1 - (s.val ∪ t.val).card) : ℂ)
      else 0 := by
  classical
  simp only [Matrix.mul_apply, Matrix.transpose_apply, unsignedSubsetIncidence]
  simp_rw [ite_mul, one_mul, zero_mul, ← ite_and, ← union_subset_iff]
  by_cases h : (s.val ∪ t.val).card ≤ k + 1
  · rw [dite_eq_left h, sum_indicator_card, card_supersets _ h]
  · rw [dite_eq_right h]
    apply Finset.sum_eq_zero
    intro u _
    apply if_neg
    exact fun hu => h ((card_le_card hu).trans_eq u.property)

private theorem lower_neighbors_count (n k : ℕ) (s t : SubsetsOfSize n (k + 1)) :
    (unsignedSubsetIncidence n k * (unsignedSubsetIncidence n k).transpose) s t =
      ((s.val ∩ t.val).card.choose k : ℂ) := by
  classical
  simp only [Matrix.mul_apply, Matrix.transpose_apply, unsignedSubsetIncidence]
  simp_rw [ite_mul, one_mul, zero_mul, ← ite_and, ← subset_inter_iff]
  rw [sum_indicator_card, card_subsets]

/-- Consecutive unsigned up and down incidence operators commute up to
the scalar difference of the diagonal neighbor counts. -/
theorem unsignedSubsetIncidence_commutation (n k : ℕ) (hn : k + 1 ≤ n) :
    (unsignedSubsetIncidence n (k + 1)).transpose * unsignedSubsetIncidence n (k + 1) =
      unsignedSubsetIncidence n k * (unsignedSubsetIncidence n k).transpose +
        ((n : ℂ) - 2 * (k + 1 : ℂ)) • (1 : Matrix (SubsetsOfSize n (k + 1)) _ ℂ) := by
  classical
  ext s t
  rw [Matrix.add_apply, Matrix.smul_apply, upper_neighbors_count, lower_neighbors_count]
  by_cases h : s = t
  · subst t
    rw [Matrix.one_apply_eq, smul_eq_mul, mul_one, union_self, inter_self, s.property]
    rw [dite_eq_left (Nat.le_succ _), Nat.add_sub_cancel_left, Nat.choose_one_right,
      Nat.choose_succ_self_right]
    push_cast [Nat.cast_sub hn]
    ring
  · rw [Matrix.one_apply_ne h, smul_zero, add_zero]
    have hsum := card_union_add_card_inter s.val t.val
    rw [s.property, t.property] at hsum
    have hlt : (s.val ∩ t.val).card < k + 1 := by
      by_contra! he
      have h₁ : s.val ∩ t.val = s.val := eq_of_subset_of_card_le inter_subset_left (by rw [s.property]; exact he)
      have h₂ : s.val ∩ t.val = t.val := eq_of_subset_of_card_le inter_subset_right (by rw [t.property]; exact he)
      exact h (Subtype.ext (h₁.symm.trans h₂))
    by_cases he : (s.val ∩ t.val).card = k
    · have hu : (s.val ∪ t.val).card = k + 1 + 1 := by omega
      rw [dite_eq_left hu.le, hu, Nat.sub_self, Nat.choose_zero_right, he, Nat.choose_self]
    · have hu : ¬ (s.val ∪ t.val).card ≤ k + 1 + 1 := by omega
      rw [dite_eq_right hu, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
