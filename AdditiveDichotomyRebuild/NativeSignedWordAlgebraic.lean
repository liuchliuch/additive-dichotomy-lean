import AdditiveDichotomyRebuild.PositiveWordSubstitution
import AdditiveDichotomyRebuild.CollectiveAlgebraicFrame

/-! Actual algebraic entries of original signed native words. Ordered
placement, literal scalar phases and formal adjoints are all retained. -/
namespace AdditiveDichotomyRebuild.NativeSignedWordAlgebraic
open GateSemantics CollectiveConservation PositiveWordSubstitution
noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem matrix_one_algebraic (ι : Type*) [DecidableEq ι] :
    AlgebraicMatrix (1 : Matrix ι ι ℂ) := by
  intro i j
  by_cases h : i = j
  · subst j
    simpa only [Matrix.one_apply_eq] using (isAlgebraic_one : IsAlgebraic ℚ (1:ℂ))
  · simpa only [Matrix.one_apply_ne h] using (isAlgebraic_zero : IsAlgebraic ℚ (0:ℂ))

theorem application_algebraic {G : GateLibrary} {n : ℕ} (a : GateApplication G n) :
    AlgebraicMatrix a.matrix := by
  classical
  intro y x
  by_cases h : AgreeOff a.placement y x
  · simpa only [GateApplication.matrix,place,ite_eq_left h] using
      G.algebraic a.gate (restrict a.placement y) (restrict a.placement x)
  · simpa only [GateApplication.matrix,place,ite_eq_right h] using
      (isAlgebraic_zero : IsAlgebraic ℚ (0:ℂ))

theorem signed_application_algebraic {G : GateLibrary} {n : ℕ} (a : SignedApplication G n) :
    AlgebraicMatrix a.matrix := by
  unfold SignedApplication.matrix
  split
  · intro y x
    exact algebraic_star (application_algebraic a.application x y)
  · exact application_algebraic a.application

theorem evaluateSigned_algebraic {G : GateLibrary} {n : ℕ} (w : SignedWord G n) :
    AlgebraicMatrix (evaluateSigned w) := by
  induction w with
  | nil => exact matrix_one_algebraic _
  | cons a w ih => exact ih.mul (signed_application_algebraic a)

end
end AdditiveDichotomyRebuild.NativeSignedWordAlgebraic
