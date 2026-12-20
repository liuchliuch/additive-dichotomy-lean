import AdditiveDichotomyRebuild.ComputationalSlicingCoordinates

namespace AdditiveDichotomyRebuild.ComputationalSlicing
open GateSemantics
noncomputable section

/-- Literal scalarity of a finite matrix. -/
def IsScalar {ι : Type*} [DecidableEq ι] (A : Matrix ι ι ℂ) : Prop :=
  ∃ c : ℂ, A = c • 1

/-- Invariance under every single coordinate change forces constancy on
all complete computational strings, including the empty register. -/
theorem constant_of_update_invariant {n : ℕ} {α : Type*} (f : Bits n → α)
    (hf : ∀ z i b, f (Function.update z i b) = f z) (x y : Bits n) : f x = f y := by
  classical
  have h (s : Finset (Fin n)) : f (s.piecewise x y) = f y := by
    induction s using Finset.induction_on with
    | empty => simpa using (rfl : f y = f y)
    | @insert i s hi ih => rw [Finset.piecewise_insert, hf, ih]
  simpa using h Finset.univ

theorem scalar_unary_diagonal_update {n : ℕ} {A : QubitMatrix n}
    (h : ∀ i z, IsScalar (unarySlice A i z)) (z : Bits n) (i : Fin n) (b : Bit) :
    A (Function.update z i b) (Function.update z i b) = A z z := by
  obtain ⟨c, hc⟩ := h i z
  have hb := congrArg (fun M : Matrix Bit Bit ℂ => M b b) hc
  have hz := congrArg (fun M : Matrix Bit Bit ℂ => M (z i) (z i)) hc
  simp only [unarySlice, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at hb hz
  simpa only [Function.update_eq_self] using hb.trans hz.symm

theorem scalar_unary_constant_diagonal {n : ℕ} {A : QubitMatrix n}
    (h : ∀ i z, IsScalar (unarySlice A i z)) (x y : Bits n) : A x x = A y y :=
  constant_of_update_invariant (fun z => A z z) (scalar_unary_diagonal_update h) x y

theorem hamming_one_update {n : ℕ} {x y : Bits n} (h : hammingDist x y = 1) :
    ∃ i : Fin n, x i ≠ y i ∧ Function.update x i (y i) = y := by
  classical
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h
  have hi' : x i ≠ y i := by
    have := show i ∈ Finset.univ.filter (fun j => x j ≠ y j) by rw [hi]; simp
    exact (Finset.mem_filter.mp this).2
  refine ⟨i, hi', ?_⟩
  funext j
  by_cases hji : j = i
  · subst j
    simp
  · rw [Function.update_of_ne hji]
    by_contra hne
    have hj : j ∈ Finset.univ.filter (fun k => x k ≠ y k) := by simp [hne]
    rw [hi, Finset.mem_singleton] at hj
    exact hji hj

theorem scalar_unary_distance_one_zero {n : ℕ} {A : QubitMatrix n}
    (h : ∀ i z, IsScalar (unarySlice A i z)) {x y : Bits n}
    (hxy : hammingDist x y = 1) : A x y = 0 := by
  obtain ⟨i, hne, he⟩ := hamming_one_update hxy
  obtain ⟨c, hc⟩ := h i x
  have hv := congrArg (fun M : Matrix Bit Bit ℂ => M (x i) (y i)) hc
  simpa only [unarySlice, Function.update_eq_self, he, Matrix.smul_apply,
    Matrix.one_apply_ne hne, smul_zero] using hv

/-- A zero-diagonal Hermitian unary matrix is an actual real X/Y combination. -/
theorem zero_diagonal_unary_equatorial {A : Matrix Bit Bit ℂ}
    (hH : A.conjTranspose = A) (hD : ∀ b, A b b = 0) :
    ∃ a b : ℝ, A = (a : ℂ) • OneSitePauliAlgebra.pauliX +
      (b : ℂ) • OneSitePauliAlgebra.pauliY := by
  have h10 : A 1 0 = star (A 0 1) := by
    exact (congrArg (fun M : Matrix Bit Bit ℂ => M 1 0) hH).symm
  refine ⟨(A 0 1).re, -(A 0 1).im, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [OneSitePauliAlgebra.pauliX, OneSitePauliAlgebra.pauliY,
      hD, h10, Matrix.smul_apply, Complex.mul_re, Complex.mul_im]

theorem unarySlice_equatorial_of_zero_diagonal {n : ℕ} {A : QubitMatrix n}
    (hH : A.conjTranspose = A) (hD : ∀ x, A x x = 0) (i : Fin n) (z : Bits n) :
    ∃ a b : ℝ, unarySlice A i z = (a : ℂ) • OneSitePauliAlgebra.pauliX +
      (b : ℂ) • OneSitePauliAlgebra.pauliY :=
  zero_diagonal_unary_equatorial (unarySlice_hermitian hH i z)
    (fun b => hD (Function.update z i b))

end
end AdditiveDichotomyRebuild.ComputationalSlicing
