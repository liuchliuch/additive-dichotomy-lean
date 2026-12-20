import AdditiveDichotomyRebuild.TransverseControlReduction

/-! Two noncommuting Hermitian unary controls generate every unary
Hermitian matrix by real linear combinations, identity and one bracket. -/
namespace AdditiveDichotomyRebuild.NoncommutingUnaryGeneration
open OneSitePauliAlgebra
open TransverseControlReduction (hermitianBracket)
noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

/-- Explicit coordinates in the real basis u,v,u×v. -/
theorem coordinates_span_of_cross_ne_zero (u v w : Coordinates)
    (h : cross u v ≠ zeroCoordinates) :
    ∃ a b c : ℝ, w = vecAdd (vecAdd (scale a u) (scale b v)) (scale c (cross u v)) := by
  let D := normSq (cross u v)
  have hD : D ≠ 0 := ne_of_gt (normSq_pos_of_ne_zero h)
  let a := (normSq v * dot u w - dot u v * dot v w) / D
  let b := (normSq u * dot v w - dot u v * dot u w) / D
  let c := dot (cross u v) w / D
  refine ⟨a, b, c, ?_⟩
  apply Coordinates.ext <;> dsimp only [vecAdd, scale, a, b, c]
  all_goals
    field_simp [hD]
    dsimp only [D, normSq, dot, cross]
    ring

theorem matrix_vecAdd (s a b : ℝ) (u v : Coordinates) :
    matrix s (vecAdd (scale a u) (scale b v)) =
      (s : ℂ) • (1 : UnaryMatrix) + (a : ℂ) • axis u + (b : ℂ) • axis v := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [matrix, axis, vecAdd, scale] <;> ring

theorem hermitianBracket_matrix (a b : ℝ) (u v : Coordinates) :
    hermitianBracket (matrix a u) (matrix b v) = (-2 : ℂ) • axis (cross u v) := by
  change Complex.I • commutator (matrix a u) (matrix b v) = _
  rw [matrix_commutator, smul_smul]
  congr 1
  calc
    Complex.I * (2 * Complex.I) = 2 * (Complex.I * Complex.I) := by ring
    _ = -2 := by rw [Complex.I_mul_I]; norm_num

/-- Identity accounts for scalar parts; no axis normalization or chosen
frame is needed. The construction contains exactly one actual bracket. -/
theorem noncommuting_hermitian_generate {A B : UnaryMatrix}
    (hA : Hermitian A) (hB : Hermitian B) (hcomm : A * B ≠ B * A)
    (C : UnaryMatrix) (hC : Hermitian C) :
    ∃ s a b c : ℝ, C = (s : ℂ) • (1 : UnaryMatrix) +
      (a : ℂ) • A + (b : ℂ) • B + (c : ℂ) • hermitianBracket A B := by
  obtain ⟨a₀, u, rfl⟩ := (hermitian_iff_coordinates A).mp hA
  obtain ⟨b₀, v, rfl⟩ := (hermitian_iff_coordinates B).mp hB
  obtain ⟨s₀, w, rfl⟩ := (hermitian_iff_coordinates C).mp hC
  have hc : cross u v ≠ zeroCoordinates := by
    intro hc
    exact hcomm ((matrix_commute_iff a₀ b₀ u v).mpr hc)
  obtain ⟨a, b, c, hw⟩ := coordinates_span_of_cross_ne_zero u v w hc
  refine ⟨s₀ - a * a₀ - b * b₀, a, b, -c / 2, ?_⟩
  rw [hermitianBracket_matrix, hw]
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [matrix, axis, vecAdd, scale] <;> ring

end
end AdditiveDichotomyRebuild.NoncommutingUnaryGeneration
