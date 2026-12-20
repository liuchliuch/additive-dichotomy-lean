import AdditiveDichotomyRebuild.GateSemantics
import AdditiveDichotomyRebuild.OneSitePauliAlgebra

/-! Literal Pauli tensor core extracted from PauliSamplingCoordinates.
Definitions, names, conventions, and statement bodies are preserved. This
module proves the foundational identities independently of the estimator. -/
namespace AdditiveDichotomyRebuild.PauliSamplingCoordinates
open GateSemantics
open OneSitePauliAlgebra (pauliX pauliY pauliZ)
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable

abbrev Label (n : ℕ) := Fin n → Fin 4

def unaryPauli : Fin 4 → UnaryMatrix := ![1, pauliX, pauliY, pauliZ]

/-- Heterogeneous tensors: the factor may depend on the physical wire. -/
def tensor {n : ℕ} (A : Fin n → UnaryMatrix) : QubitMatrix n :=
  fun y x => ∏ i, A i (y i) (x i)

def pauli {n : ℕ} (p : Label n) : QubitMatrix n := tensor (fun i => unaryPauli (p i))

def rootTwo : ℂ := (Real.sqrt 2 : ℝ)

theorem rootTwo_sq : rootTwo ^ 2 = 2 := by
  unfold rootTwo
  exact_mod_cast (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2))

theorem rootTwo_ne_zero : rootTwo ≠ 0 := by
  intro h
  have := rootTwo_sq
  rw [h] at this
  norm_num at this

@[simp] theorem star_rootTwo : star rootTwo = rootTwo := by simp [rootTwo]

def unaryBasis (j : Fin 4) : UnaryMatrix := rootTwo⁻¹ • unaryPauli j

/-- The orthonormal Hermitian basis 2^(-n/2) P, including its n=0 member. -/
def basisMatrix {n : ℕ} (p : Label n) : QubitMatrix n :=
  tensor (fun i => unaryBasis (p i))

theorem tensor_mul {n : ℕ} (A B : Fin n → UnaryMatrix) :
    tensor (fun i => A i * B i) = tensor A * tensor B := by
  ext y x
  simp only [tensor, Matrix.mul_apply, ← Finset.prod_mul_distrib]
  rw [Fintype.prod_sum]

@[simp] theorem tensor_one (n : ℕ) : tensor (fun _ : Fin n => (1 : UnaryMatrix)) = 1 :=
  tensorPower_one n

theorem tensor_trace {n : ℕ} (A : Fin n → UnaryMatrix) :
    Matrix.trace (tensor A) = ∏ i, Matrix.trace (A i) := by
  simp only [Matrix.trace, Matrix.diag_apply, tensor]
  rw [Fintype.prod_sum]

theorem tensor_trace_mul {n : ℕ} (A B : Fin n → UnaryMatrix) :
    Matrix.trace (tensor A * tensor B) = ∏ i, Matrix.trace (A i * B i) := by
  rw [← tensor_mul, tensor_trace]

theorem tensor_conjTranspose {n : ℕ} (A : Fin n → UnaryMatrix) :
    (tensor A).conjTranspose = tensor (fun i => (A i).conjTranspose) := by
  ext y x
  simp [tensor, Matrix.conjTranspose_apply]

@[simp] theorem unaryPauli_hermitian (j : Fin 4) :
    (unaryPauli j).conjTranspose = unaryPauli j := by
  ext y x
  fin_cases j <;> fin_cases y <;> fin_cases x <;>
    simp [unaryPauli, pauliX, pauliY, pauliZ, Matrix.conjTranspose_apply]

@[simp] theorem unaryPauli_square (j : Fin 4) :
    unaryPauli j * unaryPauli j = 1 := by
  ext y x
  fin_cases j <;> fin_cases y <;> fin_cases x <;>
    simp [unaryPauli, pauliX, pauliY, pauliZ, Matrix.mul_apply,
      Fin.sum_univ_succ, Matrix.one_apply]

@[simp] theorem pauli_hermitian {n : ℕ} (p : Label n) :
    (pauli p).conjTranspose = pauli p := by
  simp [pauli, tensor_conjTranspose]

@[simp] theorem pauli_square {n : ℕ} (p : Label n) : pauli p * pauli p = 1 := by
  simp only [pauli, ← tensor_mul, unaryPauli_square, tensor_one]

@[simp] theorem basisMatrix_hermitian {n : ℕ} (p : Label n) :
    (basisMatrix p).conjTranspose = basisMatrix p := by
  simp [basisMatrix, tensor_conjTranspose, unaryBasis, Matrix.conjTranspose_smul]

theorem basisMatrix_eq_scale_pauli {n : ℕ} (p : Label n) :
    basisMatrix p = (rootTwo⁻¹) ^ n • pauli p := by
  ext y x
  simp [basisMatrix, tensor, unaryBasis, pauli, Finset.prod_mul_distrib]

/-! ## Trace orthogonality and entrywise completeness -/

theorem unaryPauli_trace_orthogonal (p q : Fin 4) :
    Matrix.trace (unaryPauli p * unaryPauli q) = if p = q then 2 else 0 := by
  fin_cases p <;> fin_cases q <;>
    simp [unaryPauli, pauliX, pauliY, pauliZ, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Fin.sum_univ_succ, Matrix.one_apply] <;> norm_num

theorem pauli_trace_orthogonal {n : ℕ} (p q : Label n) :
    Matrix.trace (pauli p * pauli q) = if p = q then (2 : ℂ) ^ n else 0 := by
  rw [pauli, pauli, tensor_trace_mul]
  simp only [unaryPauli_trace_orthogonal]
  by_cases h : p = q
  · subst q
    simp
  · obtain ⟨i, hi⟩ : ∃ i, p i ≠ q i := Function.ne_iff.mp h
    rw [ite_eq_right h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

theorem unaryBasis_trace_orthogonal (p q : Fin 4) :
    Matrix.trace (unaryBasis p * unaryBasis q) = if p = q then 1 else 0 := by
  have hr := rootTwo_sq
  by_cases h : p = q
  · subst q
    simp only [unaryBasis, smul_mul_assoc, mul_smul_comm, smul_smul,
      Matrix.trace_smul, unaryPauli_trace_orthogonal, ite_true, smul_eq_mul]
    field_simp [rootTwo_ne_zero]
    linear_combination -hr
  · simp [unaryBasis, smul_mul_assoc, mul_smul_comm, smul_smul,
      Matrix.trace_smul, unaryPauli_trace_orthogonal, h]

theorem basisMatrix_trace_orthogonal {n : ℕ} (p q : Label n) :
    Matrix.trace (basisMatrix p * basisMatrix q) = if p = q then 1 else 0 := by
  rw [basisMatrix, basisMatrix, tensor_trace_mul]
  simp only [unaryBasis_trace_orthogonal]
  by_cases h : p = q
  · subst q
    simp
  · obtain ⟨i, hi⟩ : ∃ i, p i ≠ q i := Function.ne_iff.mp h
    rw [ite_eq_right h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- No Hermitian premise: this is completeness in the entire matrix space. -/
theorem unaryPauli_kernel (y x u v : Bit) :
    (∑ j : Fin 4, unaryPauli j y x * unaryPauli j u v) =
      if y = v ∧ x = u then 2 else 0 := by
  fin_cases y <;> fin_cases x <;> fin_cases u <;> fin_cases v <;>
    simp [unaryPauli, pauliX, pauliY, pauliZ, Fin.sum_univ_succ, Matrix.one_apply] <;> norm_num

theorem unaryBasis_kernel (y x u v : Bit) :
    (∑ j : Fin 4, unaryBasis j y x * unaryBasis j u v) =
      if y = v ∧ x = u then 1 else 0 := by
  have hf : (∑ j : Fin 4, unaryBasis j y x * unaryBasis j u v) =
      (rootTwo⁻¹ * rootTwo⁻¹) *
        (∑ j : Fin 4, unaryPauli j y x * unaryPauli j u v) := by
    simp only [unaryBasis, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [hf, unaryPauli_kernel]
  split_ifs
  · field_simp [rootTwo_ne_zero]
    linear_combination -rootTwo_sq
  · simp

theorem basisMatrix_kernel {n : ℕ} (y x u v : Bits n) :
    (∑ p : Label n, basisMatrix p y x * basisMatrix p u v) =
      if y = v ∧ x = u then 1 else 0 := by
  simp only [basisMatrix, tensor, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (i : Fin n) (j : Fin 4) =>
    unaryBasis j (y i) (x i) * unaryBasis j (u i) (v i))]
  simp only [unaryBasis_kernel]
  by_cases h : y = v ∧ x = u
  · rcases h with ⟨rfl, rfl⟩
    simp
  · have hi : ∃ i, ¬ (y i = v i ∧ x i = u i) := by
      by_contra hnot
      push Not at hnot
      exact h ⟨funext (fun i => (hnot i).1), funext (fun i => (hnot i).2)⟩
    obtain ⟨i, hi⟩ := hi
    rw [ite_eq_right h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

def coefficient {n : ℕ} (A : QubitMatrix n) (p : Label n) : ℂ :=
  Matrix.trace (basisMatrix p * A)

/-- Exactly the normalization in the displayed formula in the source. -/
theorem coefficient_formula {n : ℕ} (A : QubitMatrix n) (p : Label n) :
    coefficient A p = (rootTwo⁻¹) ^ n * Matrix.trace (pauli p * A) := by
  simp only [coefficient, basisMatrix_eq_scale_pauli, smul_mul_assoc,
    Matrix.trace_smul, smul_eq_mul]

theorem trace_mul_entries {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℂ) :
    Matrix.trace (A * B) = ∑ y, ∑ x, A y x * B x y := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]

/-- Every matrix is reconstructed, not just matrices already given in a basis. -/
theorem pauli_complete {n : ℕ} (A : QubitMatrix n) :
    A = ∑ p : Label n, coefficient A p • basisMatrix p := by
  ext y x
  simp only [coefficient, trace_mul_entries, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, Finset.sum_mul]
  symm
  calc
    (∑ p : Label n, ∑ u : Bits n, ∑ v : Bits n,
        basisMatrix p u v * A v u * basisMatrix p y x) =
      ∑ u : Bits n, ∑ v : Bits n,
        (∑ p : Label n, basisMatrix p y x * basisMatrix p u v) * A v u := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro u hu
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro v hv
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro p hp
      ring
    _ = A y x := by simp [basisMatrix_kernel, ite_and, ite_mul]

theorem trace_sum_smul_mul {ι κ : Type*} [Fintype ι] [Fintype κ]
    (c : κ → ℂ) (A : κ → Matrix ι ι ℂ) (B : Matrix ι ι ℂ) :
    Matrix.trace ((∑ k, c k • A k) * B) = ∑ k, c k * Matrix.trace (A k * B) := by
  simp only [Finset.sum_mul, Matrix.trace_sum, smul_mul_assoc,
    Matrix.trace_smul, smul_eq_mul]

/-- The bilinear trace Parseval identity; reality follows separately. -/
theorem pauli_parseval {n : ℕ} (A B : QubitMatrix n) :
    Matrix.trace (A * B) = ∑ p : Label n, coefficient A p * coefficient B p := by
  conv_lhs => rw [pauli_complete A]
  rw [trace_sum_smul_mul]
  rfl

theorem trace_mul_star_of_hermitian {ι : Type*} [Fintype ι]
    (A B : Matrix ι ι ℂ) (hA : A.conjTranspose = A) (hB : B.conjTranspose = B) :
    star (Matrix.trace (A * B)) = Matrix.trace (A * B) := by
  have hAe (x y : ι) : star (A x y) = A y x :=
    congrFun (congrFun hA y) x
  have hBe (x y : ι) : star (B x y) = B y x :=
    congrFun (congrFun hB y) x
  simp only [trace_mul_entries, star_sum, star_mul, hAe, hBe]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y hy
  apply Finset.sum_congr rfl
  intro x hx
  ring

theorem coefficient_star {n : ℕ} (A : QubitMatrix n)
    (hA : A.conjTranspose = A) (p : Label n) : star (coefficient A p) = coefficient A p :=
  trace_mul_star_of_hermitian _ A (basisMatrix_hermitian p) hA

def realCoefficient {n : ℕ} (A : QubitMatrix n) (p : Label n) : ℝ :=
  (coefficient A p).re

theorem realCoefficient_cast {n : ℕ} (A : QubitMatrix n)
    (hA : A.conjTranspose = A) (p : Label n) :
    (realCoefficient A p : ℂ) = coefficient A p := by
  have him := congrArg Complex.im (coefficient_star A hA p)
  apply Complex.ext
  · rfl
  · simp only [Complex.ofReal_im, Complex.star_def, Complex.conj_im] at him ⊢
    linarith


end
end AdditiveDichotomyRebuild.PauliSamplingCoordinates
