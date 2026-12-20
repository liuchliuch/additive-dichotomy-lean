import AdditiveDichotomyRebuild.TransverseControlReductionAssembly

namespace AdditiveDichotomyRebuild.UnaryAxisCases
open OneSitePauliAlgebra TransverseControlReduction
noncomputable section

/-- The three geometric cases used by unary-control classification. -/
theorem unit_axis_cases (u : Coordinates) (hu : normSq u=1) :
    IsEquatorialAxis (axis u) ∨ (axis u=pauliZ ∨ axis u= -pauliZ) ∨
      (0 < |u.z| ∧ |u.z| < 1) := by
  have hP : IsUnaryAxis (axis u) := (isUnaryAxis_iff _).mpr ⟨u,hu,rfl⟩
  have hnorm : u.x^2+u.y^2+u.z^2=1 := by
    simpa only [normSq, dot, pow_two] using hu
  by_cases hz : u.z=0
  · left
    refine ⟨hP, u.x, u.y, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [axis, matrix, hz, pauliX, pauliY]
  · right
    have ha : |u.z| ≤ 1 := by
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg u.x, sq_nonneg u.y]
    by_cases he : |u.z|=1
    · left
      have hsq : u.z^2=1 := by nlinarith [sq_abs u.z]
      have hx : u.x=0 := by nlinarith [sq_nonneg u.y]
      have hy : u.y=0 := by nlinarith [sq_nonneg u.x]
      have hzz : u.z=1 ∨ u.z= -1 := sq_eq_one_iff.mp hsq
      rcases hzz with hzz | hzz
      · left
        ext i j
        fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
          simp [axis, matrix, hx, hy, hzz, pauliZ]
      · right
        ext i j
        fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
          simp [axis, matrix, hx, hy, hzz, pauliZ]
    · exact Or.inr ⟨abs_pos.mpr hz, lt_of_le_of_ne ha he⟩

end
end AdditiveDichotomyRebuild.UnaryAxisCases
