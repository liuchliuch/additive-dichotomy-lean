import AdditiveDichotomyRebuild.NativePlacementNormBound
import AdditiveDichotomyRebuild.NativeLocalMatrixLogCoordinates

/-! Entrywise numerical errors imply errors in the genuine Euclidean
operator norm used by the native logarithm and control construction.
The bound reuses the already proved spectator-padding contraction. -/
namespace AdditiveDichotomyRebuild.NativeFixedMatrixEntryError
open NativePlacementNormBound NativeLocalMatrixLog
open scoped BigOperators
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem operatorNorm_le_entry_sum (A : Matrix ι ι ℂ) :
    operatorNorm A ≤ ∑ i, ∑ j, ‖A i j‖ := by
  let e : ι ↪ Unit × ι := ⟨fun i => ((),i),by intro i j h; exact congrArg Prod.snd h⟩
  have he : principalRestriction e (spectatorPadding (S := Unit) A) = A := by
    ext i j
    simp [principalRestriction,spectatorPadding,e]
  have h := norm_principalRestriction_le (spectatorPadding (S := Unit) A) e
  rw [he] at h
  exact h.trans (norm_spectatorPadding_le (S := Unit) A)

theorem operatorNorm_sub_le_of_entries (A B : Matrix ι ι ℂ) (ε : ℝ)
    (h : ∀ i j, ‖A i j-B i j‖ ≤ ε) :
    operatorNorm (A-B) ≤ (Fintype.card ι:ℝ)^2*ε := by
  apply (operatorNorm_le_entry_sum (A-B)).trans
  calc
    _ ≤ ∑ _i : ι, ∑ _j : ι, ε := by
      apply Finset.sum_le_sum
      intro i _
      exact Finset.sum_le_sum (fun j _ => h i j)
    _ = _ := by simp [sq,mul_assoc]

theorem operatorNorm_sub_le_of_fin_entries (d : ℕ) (A B : Matrix (Fin d) (Fin d) ℂ)
    (ε : ℝ) (h : ∀ i j, ‖A i j-B i j‖ ≤ ε) :
    operatorNorm (A-B) ≤ (d:ℝ)^2*ε := by
  simpa only [Fintype.card_fin] using operatorNorm_sub_le_of_entries A B ε h

end
end AdditiveDichotomyRebuild.NativeFixedMatrixEntryError
