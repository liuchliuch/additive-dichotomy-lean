import AdditiveDichotomyRebuild.ComputationalSlicingMinimal

/-!
# Computational slicing of a nonscalar Hermitian qubit matrix

This is the actual finite-matrix conclusion of manuscript
`lem:ic-computational-slicing`. The minimum-distance entry, retained sites,
constant diagonal, and vanishing edge entries are all derived here.
The source's effective-control closure is a separate compiler statement.
-/
namespace AdditiveDichotomyRebuild.ComputationalSlicing
open GateSemantics
noncomputable section

/-- Under the absence of nonscalar unary slices, subtracting the derived
real scalar diagonal leaves an actual nonzero zero-diagonal matrix whose
Hamming-distance-one entries vanish. -/
theorem residual_matrix_of_scalar_unary_slices {n : ℕ} {A : QubitMatrix n}
    (hH : A.conjTranspose = A) (hA : ¬ IsScalar A)
    (hU : ∀ i z, IsScalar (unarySlice A i z)) :
    ∃ c : ℝ, let B := A - (c : ℂ) • (1 : QubitMatrix n)
      B ≠ 0 ∧ B.conjTranspose = B ∧
      (∀ x, B x x = 0) ∧ (∀ x y, hammingDist x y = 1 → B x y = 0) := by
  let z : Bits n := fun _ => 0
  have hstar : star (A z z) = A z z :=
    congrArg (fun M : QubitMatrix n => M z z) hH
  have him : (A z z).im = 0 := by
    have hi := congrArg Complex.im hstar
    change -(A z z).im = (A z z).im at hi
    linarith
  have hc : ((A z z).re : ℂ) = A z z := by
    apply Complex.ext <;> simp [him]
  refine ⟨(A z z).re, ?_, ?_, ?_, ?_⟩
  · intro hz
    exact hA ⟨((A z z).re : ℂ), sub_eq_zero.mp hz⟩
  · simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, hH, Complex.star_def, Complex.conj_ofReal]
  · intro x
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one, hc, scalar_unary_constant_diagonal hU x z, sub_self]
  · intro x y hxy
    have hne : x ≠ y := by
      intro he
      subst y
      simp at hxy
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne hne,
      smul_zero, sub_zero, scalar_unary_distance_one_zero hU hxy]

/-- Source computational slicing, at literal complete computational
endpoints. The transverse branch is obtained by one compression after
subtracting a real scalar. The unary branch retains the zero-diagonal
promise as an explicit real X/Y expansion. No slicing or support witness
is supplied as a premise. -/
theorem computational_slicing {n : ℕ} {A : QubitMatrix n}
    (hH : A.conjTranspose = A) (hA : ¬ IsScalar A) :
    (∃ i : Fin n, ∃ z : Bits n,
      ¬ IsScalar (unarySlice A i z) ∧
      (unarySlice A i z).conjTranspose = unarySlice A i z ∧
      ((∀ x, A x x = 0) → ∃ a b : ℝ,
        unarySlice A i z = (a : ℂ) • OneSitePauliAlgebra.pauliX +
          (b : ℂ) • OneSitePauliAlgebra.pauliY)) ∨
    (∃ c : ℝ, ∃ s : Finset (Fin n), ∃ z : Bits n,
      2 ≤ s.card ∧
      let B := computationalSlice (A - (c : ℂ) • (1 : QubitMatrix n)) s z
      B ≠ 0 ∧ B.conjTranspose = B ∧ IsTransverse B) := by
  classical
  by_cases hU : ∀ i z, IsScalar (unarySlice A i z)
  · right
    obtain ⟨c, hB, hBH, hBD, hBE⟩ := residual_matrix_of_scalar_unary_slices hH hA hU
    obtain ⟨s, z, hs, hn, hh, ht⟩ :=
      zero_diagonal_distance_one_transverse_slice hB hBH hBD hBE
    exact ⟨c, s, z, hs, hn, hh, ht⟩
  · push Not at hU
    obtain ⟨i, z, hi⟩ := hU
    exact Or.inl ⟨i, z, hi, unarySlice_hermitian hH i z,
      fun hD => unarySlice_equatorial_of_zero_diagonal hH hD i z⟩

end
end AdditiveDichotomyRebuild.ComputationalSlicing
