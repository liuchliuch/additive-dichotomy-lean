import AdditiveDichotomyRebuild.OneSiteCoefficientExtraction

/-!
# Hermitian expansions with linearly independent factors

For a Hermitian matrix indexed by `Fin 2 × α`, the four Pauli coefficients
are Hermitian matrices indexed by `α`. Choosing a real basis of their span
and regrouping the coordinates gives an expansion with Hermitian unary
coefficients and linearly independent Hermitian factors on `α`.

The construction works for arbitrary `α` and requires no orthonormality.
The subsequent matrix products in the overlap argument use finite `α`.
-/

namespace AdditiveDichotomyRebuild.HermitianSchmidtExpansion

open scoped BigOperators Matrix
open OneSitePauliAlgebra OneSiteCoefficientExtraction

noncomputable section

/-! ## The real subspace of actual Hermitian matrices -/

private theorem real_smul_entry {m n : Type*} (r : ℝ)
    (M : Matrix m n ℂ) (i : m) (j : n) :
    (r • M) i j = (r : ℂ) * M i j := by
  change r • (M i j) = (r : ℂ) * M i j
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]

private theorem hermitian_entry {α : Type*} {M : Matrix α α ℂ}
    (hM : TailHermitian M) (i j : α) : star (M j i) = M i j := by
  have h := congrArg (fun N : Matrix α α ℂ => N i j) hM
  simpa only [Matrix.conjTranspose_apply] using h

/-- Hermiticity is a real-linear condition, not a complex-linear one. -/
def hermitianSubmodule (α : Type*) : Submodule ℝ (Matrix α α ℂ) where
  carrier := {M | TailHermitian M}
  zero_mem' := by
    unfold TailHermitian
    apply Matrix.ext
    intro i j
    simp [Matrix.conjTranspose_apply]
  add_mem' := by
    intro M N hM hN
    unfold TailHermitian
    apply Matrix.ext
    intro i j
    simp only [Matrix.conjTranspose_apply, Matrix.add_apply, star_add,
      hermitian_entry hM, hermitian_entry hN]
  smul_mem' := by
    intro r M hM
    unfold TailHermitian
    apply Matrix.ext
    intro i j
    simp only [Matrix.conjTranspose_apply, real_smul_entry, star_mul]
    rw [hermitian_entry hM]
    simp [mul_comm]

/-- Any finite Hermitian family can be expressed in a real-independent
Hermitian family. The new family is a basis of the old family's real span,
not an additional input. Empty and zero spans are allowed. -/
theorem exists_hermitian_basis_coordinates
    {κ α : Type*} [Fintype κ] (D : κ → Matrix α α ℂ)
    (hD : ∀ k, TailHermitian (D k)) :
    ∃ r : ℕ, ∃ B : Fin r → Matrix α α ℂ, ∃ c : κ → Fin r → ℝ,
      (∀ i, TailHermitian (B i)) ∧ LinearIndependent ℝ B ∧
      ∀ k, D k = ∑ i, c k i • B i := by
  classical
  let W : Submodule ℝ (Matrix α α ℂ) :=
    Submodule.span ℝ (Set.range D)
  letI : FiniteDimensional ℝ W :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range D)
  let b := Module.finBasis ℝ W
  let v : κ → W := fun k => ⟨D k, Submodule.subset_span ⟨k, rfl⟩⟩
  let B : Fin (Module.finrank ℝ W) → Matrix α α ℂ :=
    fun i => (b i : Matrix α α ℂ)
  let c : κ → Fin (Module.finrank ℝ W) → ℝ :=
    fun k i => b.repr (v k) i
  have hWH : W ≤ hermitianSubmodule α := by
    apply Submodule.span_le.mpr
    rintro M ⟨k, rfl⟩
    exact hD k
  have hBH : ∀ i, TailHermitian (B i) := by
    intro i
    exact hWH (b i).property
  have hBI : LinearIndependent ℝ B := by
    exact b.linearIndependent.map_injOn W.subtype
      (by intro x hx y hy h; exact Subtype.ext h)
  refine ⟨Module.finrank ℝ W, B, c, hBH, hBI, ?_⟩
  intro k
  change (v k : Matrix α α ℂ) =
    ∑ i, b.repr (v k) i • (b i : Matrix α α ℂ)
  have h := congrArg W.subtype (b.sum_repr (v k))
  simpa only [map_sum, map_smul, Submodule.subtype_apply] using h.symm

/-! ## Four explicit Pauli blocks -/

/-- Identity, X, Y, Z, in the physical sign convention of the unary module. -/
def pauliFamily : Fin 4 → UnaryMatrix := ![1, pauliX, pauliY, pauliZ]

/-- The four tail blocks extracted directly from T. In particular the Y
block is `i (T₀₁ - T₁₀) / 2`, with the sign fixed by the physical Pauli Y. -/
def pauliTail {α : Type*}
    (T : Matrix (Fin 2 × α) (Fin 2 × α) ℂ) : Fin 4 → Matrix α α ℂ :=
  ![fun r s => ((1 / 2 : ℝ) : ℂ) * (T (0, r) (0, s) + T (1, r) (1, s)),
    fun r s => ((1 / 2 : ℝ) : ℂ) * (T (0, r) (1, s) + T (1, r) (0, s)),
    fun r s => ((1 / 2 : ℝ) : ℂ) * Complex.I *
      (T (0, r) (1, s) - T (1, r) (0, s)),
    fun r s => ((1 / 2 : ℝ) : ℂ) * (T (0, r) (0, s) - T (1, r) (1, s))]

/-- The raw four-term expansion is exact for every complex matrix. -/
theorem pauli_block_expansion {α : Type*}
    (T : Matrix (Fin 2 × α) (Fin 2 × α) ℂ) :
    T = expandedOperator pauliFamily (pauliTail T) := by
  apply Matrix.ext
  rintro ⟨i, r⟩ ⟨j, s⟩
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [expandedOperator, pauliFamily, pauliTail, pauliX, pauliY, pauliZ,
      Fin.sum_univ_succ, Matrix.one_apply, Complex.mul_re, Complex.mul_im] <;> ring

/-- Actual Hermiticity of T makes all four extracted tail blocks Hermitian. -/
theorem pauliTail_hermitian {α : Type*}
    (T : Matrix (Fin 2 × α) (Fin 2 × α) ℂ) (hT : TailHermitian T)
    (k : Fin 4) : TailHermitian (pauliTail T k) := by
  unfold TailHermitian
  apply Matrix.ext
  intro r s
  change star (pauliTail T k s r) = pauliTail T k r s
  fin_cases k <;>
    simp [pauliTail, star_add, star_sub,
      star_mul, hermitian_entry hT] <;> ring

/-! ## Regroup the real tail coordinates into unary Hermitian matrices -/

def regroupedUnary {ι : Type*} (c : Fin 4 → ι → ℝ) (i : ι) : UnaryMatrix :=
  matrix (c 0 i) ⟨c 1 i, c 2 i, c 3 i⟩

theorem regroupedUnary_hermitian {ι : Type*} (c : Fin 4 → ι → ℝ) (i : ι) :
    Hermitian (regroupedUnary c i) :=
  matrix_hermitian _ _

theorem regroupedUnary_eq_sum {ι : Type*} (c : Fin 4 → ι → ℝ) (i : ι) :
    regroupedUnary c i = ∑ k, (c k i : ℂ) • pauliFamily k := by
  unfold regroupedUnary
  rw [matrix_eq_pauli_expansion]
  simp [pauliFamily, Fin.sum_univ_succ, add_assoc]

/-- Interchange the two finite sums, retaining the ordinary real coordinates
of each tail. No tensor-product identity is assumed. -/
theorem expandedOperator_regroup {ι α : Type*} [Fintype ι]
    (D : Fin 4 → Matrix α α ℂ) (B : ι → Matrix α α ℂ)
    (c : Fin 4 → ι → ℝ) (hc : ∀ k, D k = ∑ i, c k i • B i) :
    expandedOperator pauliFamily D = expandedOperator (regroupedUnary c) B := by
  classical
  apply Matrix.ext
  intro p q
  simp only [expandedOperator]
  calc
    (∑ k, pauliFamily k p.1 q.1 * D k p.2 q.2) =
        ∑ k, ∑ i, pauliFamily k p.1 q.1 * ((c k i : ℂ) * B i p.2 q.2) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [hc k]
      simp only [Matrix.sum_apply, real_smul_entry, Finset.mul_sum]
    _ = ∑ i, ∑ k, pauliFamily k p.1 q.1 * ((c k i : ℂ) * B i p.2 q.2) :=
      Finset.sum_comm
    _ = ∑ i, regroupedUnary c i p.1 q.1 * B i p.2 q.2 := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [regroupedUnary_eq_sum]
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k hk
      ring

/-- Every actual Hermitian input has the expansion required by coefficient
extraction, with ordinary real-linear independence of its Hermitian tails.
There is no expansion or independence premise. The finite index can be empty. -/
theorem exists_hermitian_independent_tail_expansion {α : Type*}
    (T : Matrix (Fin 2 × α) (Fin 2 × α) ℂ) (hT : TailHermitian T) :
    ∃ r : ℕ, ∃ A : Fin r → UnaryMatrix, ∃ B : Fin r → Matrix α α ℂ,
      (∀ i, Hermitian (A i)) ∧ (∀ i, TailHermitian (B i)) ∧
      LinearIndependent ℝ B ∧ T = expandedOperator A B := by
  obtain ⟨r, B, c, hBH, hBI, hc⟩ :=
    exists_hermitian_basis_coordinates (pauliTail T) (pauliTail_hermitian T hT)
  refine ⟨r, regroupedUnary c, B, regroupedUnary_hermitian c, hBH, hBI, ?_⟩
  exact (pauli_block_expansion T).trans (expandedOperator_regroup _ B c hc)

/-! ## The zero and empty-index boundaries -/

theorem empty_expansion_eq_zero {α : Type*}
    (A : Fin 0 → UnaryMatrix) (B : Fin 0 → Matrix α α ℂ) :
    expandedOperator A B = 0 := by
  apply Matrix.ext
  intro p q
  simp [expandedOperator]

/-- Zero has an empty independent-tail expansion; no fake nonzero factor is
introduced to handle it. -/
theorem zero_has_empty_hermitian_expansion {α : Type*} :
    ∃ A : Fin 0 → UnaryMatrix, ∃ B : Fin 0 → Matrix α α ℂ,
      (∀ i, Hermitian (A i)) ∧ (∀ i, TailHermitian (B i)) ∧
      LinearIndependent ℝ B ∧
      (0 : Matrix (Fin 2 × α) (Fin 2 × α) ℂ) = expandedOperator A B := by
  let A : Fin 0 → UnaryMatrix := Fin.elim0
  let B : Fin 0 → Matrix α α ℂ := Fin.elim0
  refine ⟨A, B, (fun i => Fin.elim0 i), (fun i => Fin.elim0 i), ?_,
    (empty_expansion_eq_zero A B).symm⟩
  apply (finiteIndependent_iff_linearIndependent B).mp
  intro c hc i
  exact Fin.elim0 i

/-- An empty tail *index type* gives the zero-dimensional matrix space.
This differs from an empty list of tail wires, whose index type is Unit. -/
theorem operator_eq_zero_of_isEmpty_tail {α : Type*} [IsEmpty α]
    (T : Matrix (Fin 2 × α) (Fin 2 × α) ℂ) : T = 0 := by
  apply Matrix.ext
  intro p q
  exact isEmptyElim p.2

/-! ## Actual Hermitian T: no given-expansion hypothesis remains -/

/-- For a nonzero Hermitian T, a signed self-overlap relation can only have
the positive sign. The required expansion is constructed inside the proof. -/
theorem hermitian_self_overlap_sign_eq_one
    {α : Type*} [Fintype α] [DecidableEq α]
    (T : Matrix (Fin 2 × α) (Fin 2 × α) ℂ) (hT : TailHermitian T)
    (hne : T ≠ 0) (ε : ℂ) (hε : ε = 1 ∨ ε = -1)
    (hoverlap : placeLeft (n := α) T * placeRight (m := α) T =
      ε • (placeRight (m := α) T * placeLeft (n := α) T)) : ε = 1 := by
  obtain ⟨r, A, B, hAH, hBH, hBI, hexp⟩ :=
    exists_hermitian_independent_tail_expansion T hT
  have hBR := (finiteIndependent_iff_linearIndependent B).mpr hBI
  rw [hexp] at hne
  rw [hexp, placeLeft_expandedOperator, placeRight_expandedOperator] at hoverlap
  exact self_overlap_sign_eq_one A B hAH hBH hBR hne ε hε hoverlap

/-- The first-paragraph conclusion at the displayed selected port, now for
an arbitrary actual nonzero Hermitian T rather than a supplied expansion.
The entire local real span lies in one identity/axis plane. -/
theorem hermitian_self_overlap_exists_axis_plane
    {α : Type*} [Fintype α] [DecidableEq α]
    (T : Matrix (Fin 2 × α) (Fin 2 × α) ℂ) (hT : TailHermitian T)
    (hne : T ≠ 0)
    (hoverlap :
      placeLeft (n := α) T * placeRight (m := α) T =
        placeRight (m := α) T * placeLeft (n := α) T ∨
      placeLeft (n := α) T * placeRight (m := α) T =
        -(placeRight (m := α) T * placeLeft (n := α) T)) :
    ∃ r : ℕ, ∃ A : Fin r → UnaryMatrix, ∃ B : Fin r → Matrix α α ℂ,
      ∃ P : UnaryMatrix,
        T = expandedOperator A B ∧
        (∀ i, Hermitian (A i)) ∧ (∀ i, TailHermitian (B i)) ∧
        LinearIndependent ℝ B ∧ IsUnaryAxis P ∧
        (∀ i, ∃ a b : ℝ,
          A i = (a : ℂ) • (1 : UnaryMatrix) + (b : ℂ) • P) ∧
        Submodule.span ℝ (Set.range A) ≤
          Submodule.span ℝ ({(1 : UnaryMatrix), P} : Set UnaryMatrix) := by
  obtain ⟨r, A, B, hAH, hBH, hBI, hexp⟩ :=
    exists_hermitian_independent_tail_expansion T hT
  obtain ⟨P, hP, hplane⟩ := one_site_self_overlap_axis_plane
    T A B hexp hne hAH hBH hBI hoverlap
  exact ⟨r, A, B, P, hexp, hAH, hBH, hBI, hP, hplane,
    local_span_le_axis_plane A P hplane⟩

end

end AdditiveDichotomyRebuild.HermitianSchmidtExpansion
