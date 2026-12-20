import AdditiveDichotomyRebuild.PlacementUnitary

/-!
# Monomial support of a unitary matrix

Every row and column of a unitary matrix has a nonzero entry. If
each column has at most one, orthogonality forces the same property
for each row, so the matrix is monomial.
-/
namespace AdditiveDichotomyRebuild.OneAxisNormalizerMonomial
open GateSemantics
open scoped BigOperators
noncomputable section

/-- A unitary column cannot vanish. -/
theorem exists_nonzero_in_column {n : ℕ} {U : QubitMatrix n}
    (hU : IsUnitary U) (x : Bits n) : ∃ y, U y x ≠ 0 := by
  classical
  by_contra h
  push_neg at h
  have hn := hU.sum_norm_sq x
  simp [h] at hn

theorem exists_nonzero_in_row {n : ℕ} {U : QubitMatrix n}
    (hU : IsUnitary U) (y : Bits n) : ∃ x, U y x ≠ 0 := by
  have hstar : IsUnitary U.conjTranspose := by
    constructor
    · simpa only [Matrix.conjTranspose_conjTranspose] using hU.2
    · simpa only [Matrix.conjTranspose_conjTranspose] using hU.1
  obtain ⟨x, hx⟩ := exists_nonzero_in_column hstar y
  exact ⟨x, by simpa only [Matrix.conjTranspose_apply, star_ne_zero] using hx⟩

/-- Column uniqueness plus actual orthogonality derives row uniqueness. -/
theorem monomial_of_column_unique {n : ℕ} {U : QubitMatrix n}
    (hU : IsUnitary U)
    (hc : ∀ x y z, U y x ≠ 0 → U z x ≠ 0 → y = z) :
    IsMonomialUnitary U := by
  classical
  refine ⟨hU, ?_, ?_⟩
  · intro y
    obtain ⟨x, hx⟩ := exists_nonzero_in_row hU y
    refine ⟨x, hx, ?_⟩
    intro z hz
    by_contra hzx
    have hxz : x ≠ z := Ne.symm hzx
    have hs : (U.conjTranspose * U) x z = star (U y x) * U y z := by
      rw [Matrix.mul_apply]
      apply Finset.sum_eq_single y
      · intro w hw hwy
        have hwx : U w x = 0 := by
          by_contra hn
          exact hwy (hc x w y hn hx)
        simp [Matrix.conjTranspose_apply, hwx]
      · simp
    rw [hU.1, Matrix.one_apply, if_neg hxz] at hs
    exact (mul_ne_zero (star_ne_zero.mpr hx) hz) hs.symm
  · intro x
    obtain ⟨y, hy⟩ := exists_nonzero_in_column hU x
    exact ⟨y, hy, fun z hz => hc x z y hz hy⟩

end
end AdditiveDichotomyRebuild.OneAxisNormalizerMonomial
