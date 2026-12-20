import AdditiveDichotomyRebuild.BellProjectorTangentCore
import AdditiveDichotomyRebuild.OneSitePauliAlgebra

/-!
# Vectorization in the normalized Hermitian Pauli basis

The Pauli tensors scaled by `2^(-n/2)` form an orthonormal basis.
Under vectorization, the action of `conjugateEntries U ⊗ U` corresponds
to conjugation by `conjugateEntries U`. The resulting matrix in Pauli
coordinates has real entries.
-/

namespace AdditiveDichotomyRebuild.BellPauliVectorization

open OneSitePauliAlgebra (UnaryMatrix pauliX pauliY pauliZ)
open scoped BigOperators Matrix.Norms.Elementwise
set_option backward.isDefEq.respectTransparency false
noncomputable section
attribute [local instance] Classical.propDecidable

abbrev Bit := Fin 2
abbrev Bits (n : ℕ) := Fin n → Bit
abbrev QubitMatrix (n : ℕ) := Matrix (Bits n) (Bits n) ℂ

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
  by
    classical
    ext y x
    by_cases h : y = x
    · subst x
      simp [tensor, Matrix.one_apply]
    · obtain ⟨i, hi⟩ : ∃ i, y i ≠ x i := Function.ne_iff.mp h
      simp only [tensor, Matrix.one_apply, if_neg h]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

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
    simp [unaryPauli, pauliX, pauliY, pauliZ, Matrix.trace, Matrix.mul_apply,
      Fin.sum_univ_succ, Matrix.one_apply] <;> norm_num

theorem pauli_trace_orthogonal {n : ℕ} (p q : Label n) :
    Matrix.trace (pauli p * pauli q) = if p = q then (2 : ℂ) ^ n else 0 := by
  rw [pauli, pauli, tensor_trace_mul]
  simp only [unaryPauli_trace_orthogonal]
  by_cases h : p = q
  · subst q
    simp
  · obtain ⟨i, hi⟩ : ∃ i, p i ≠ q i := Function.ne_iff.mp h
    rw [if_neg h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

theorem unaryBasis_trace_orthogonal (p q : Fin 4) :
    Matrix.trace (unaryBasis p * unaryBasis q) = if p = q then 1 else 0 := by
  have hr := rootTwo_sq
  by_cases h : p = q
  · subst q
    simp only [unaryBasis, smul_mul_assoc, mul_smul_comm, smul_smul,
      Matrix.trace_smul, unaryPauli_trace_orthogonal, eq_self, ite_true, smul_eq_mul]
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
    rw [if_neg h]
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
  rw [← Fintype.prod_sum (fun (i : Fin n) (a : Fin 4) =>
    unaryBasis a (y i) (x i) * unaryBasis a (u i) (v i))]
  simp only [unaryBasis_kernel]
  by_cases h : y = v ∧ x = u
  · rcases h with ⟨rfl, rfl⟩
    simp
  · have hi : ∃ i, ¬ (y i = v i ∧ x i = u i) := by
      by_contra hnot
      push_neg at hnot
      exact h ⟨funext (fun i => (hnot i).1), funext (fun i => (hnot i).2)⟩
    obtain ⟨i, hi⟩ := hi
    rw [if_neg h]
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
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hA, hB,
    Matrix.trace_mul_comm]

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

/-! ## An actual coordinate equivalence on arbitrary complex matrices -/

def encode {n : ℕ} (c : Label n → ℂ) : QubitMatrix n := ∑ p, c p • basisMatrix p

theorem encode_coefficient {n : ℕ} (X : QubitMatrix n) :
    encode (coefficient X) = X := (pauli_complete X).symm

theorem coefficient_encode {n : ℕ} (c : Label n → ℂ) :
    coefficient (encode c) = c := by
  funext p
  simp [coefficient, encode, Matrix.mul_sum, mul_smul_comm, Matrix.trace_sum,
    Matrix.trace_smul, basisMatrix_trace_orthogonal]

theorem coefficient_injective {n : ℕ} : Function.Injective (@coefficient n) := by
  intro X Y h
  simpa only [encode_coefficient] using congrArg encode h

theorem encode_injective {n : ℕ} : Function.Injective (@encode n) := by
  intro c d h
  simpa only [coefficient_encode] using congrArg coefficient h

@[simp] theorem coefficient_add {n : ℕ} (X Y : QubitMatrix n) :
    coefficient (X + Y) = coefficient X + coefficient Y := by
  funext p
  simp [coefficient, mul_add]

@[simp] theorem coefficient_smul {n : ℕ} (c : ℂ) (X : QubitMatrix n) :
    coefficient (c • X) = c • coefficient X := by
  funext p
  simp [coefficient, mul_smul_comm, Matrix.trace_smul]

/-- A genuine linear equivalence, with both inverses proved from Pauli entries. -/
def coordinates (n : ℕ) : QubitMatrix n ≃ₗ[ℂ] (Label n → ℂ) where
  toFun := coefficient
  invFun := encode
  left_inv := encode_coefficient
  right_inv := coefficient_encode
  map_add' := coefficient_add
  map_smul' := coefficient_smul

/-! ## Literal vectorization and the conjugate native action -/

variable {ι : Type*} [Fintype ι]

def vec (X : Matrix ι ι ℂ) : (ι × ι) → ℂ := fun x => X x.1 x.2

def pairAction (A B : Matrix ι ι ℂ) : Matrix (ι × ι) (ι × ι) ℂ :=
  fun y x => A y.1 x.1 * B y.2 x.2

def conjugateEntries (A : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  fun y x => star (A y x)

/-- Vectorization is an entrywise identity, with the transpose in its
correct position. The two tensor factors need not be unitary. -/
theorem pairAction_vec (A B X : Matrix ι ι ℂ) :
    (pairAction A B).mulVec (vec X) = vec (A * X * B.transpose) := by
  funext y
  simp only [pairAction, vec, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem conjugateEntries_conjTranspose (A : Matrix ι ι ℂ) :
    (conjugateEntries A).conjTranspose = A.transpose := by
  ext y x
  simp [conjugateEntries, Matrix.conjTranspose_apply]

/-- Exactly the source's `conjugate U tensor U = Ad_(conjugate U)`
under vec. It is not a new physical gate or a representation oracle. -/
theorem conjugate_native_vectorization (U X : Matrix ι ι ℂ) :
    (pairAction (conjugateEntries U) U).mulVec (vec X) =
      vec (conjugateEntries U * X * (conjugateEntries U).conjTranspose) := by
  rw [pairAction_vec, conjugateEntries_conjTranspose]

/-! ## The actual adjoint matrix in the normalized Hermitian basis -/

def conjugation {n : ℕ} (U X : QubitMatrix n) : QubitMatrix n :=
  U * X * U.conjTranspose

def adjointCoordinates {n : ℕ} (U : QubitMatrix n) : Matrix (Label n) (Label n) ℂ :=
  fun p q => coefficient (conjugation U (basisMatrix q)) p

theorem conjugation_hermitian {n : ℕ} (U X : QubitMatrix n)
    (hX : X.conjTranspose = X) : (conjugation U X).conjTranspose = conjugation U X := by
  simp only [conjugation, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    hX, mul_assoc]

theorem adjointCoordinates_real {n : ℕ} (U : QubitMatrix n) (p q : Label n) :
    star (adjointCoordinates U p q) = adjointCoordinates U p q :=
  coefficient_star _ (conjugation_hermitian U _ (basisMatrix_hermitian q)) p

/-- The matrix is defined by coefficients; its action on EVERY matrix is
proved by expanding that matrix in the complete normalized Pauli basis. -/
theorem adjointCoordinates_mulVec {n : ℕ} (U X : QubitMatrix n) :
    (adjointCoordinates U).mulVec (coefficient X) = coefficient (conjugation U X) := by
  funext p
  conv_rhs => rw [pauli_complete X]
  simp only [Matrix.mulVec, dotProduct, adjointCoordinates, coefficient,
    conjugation, Matrix.mul_sum, Matrix.sum_mul, mul_smul_comm,
    smul_mul_assoc, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro q hq
  ring

theorem encode_adjointCoordinates {n : ℕ} (U : QubitMatrix n) (c : Label n → ℂ) :
    encode ((adjointCoordinates U).mulVec c) = conjugation U (encode c) := by
  have he := congrArg encode (adjointCoordinates_mulVec U (encode c))
  simpa only [coefficient_encode, encode_coefficient] using he

/-- Direct connection from the physical doubled action to the real Pauli
coordinate matrix used by the Bell-point argument. -/
theorem conjugate_native_pauli_dictionary {n : ℕ} (U X : QubitMatrix n) :
    (pairAction (conjugateEntries U) U).mulVec (vec X) =
      vec (encode ((adjointCoordinates (conjugateEntries U)).mulVec (coefficient X))) := by
  rw [conjugate_native_vectorization, encode_adjointCoordinates, encode_coefficient]
  rfl

@[simp] theorem adjointCoordinates_one (n : ℕ) :
    adjointCoordinates (1 : QubitMatrix n) = 1 := by
  ext p q
  simp [adjointCoordinates, conjugation, coefficient, basisMatrix_trace_orthogonal,
    Matrix.one_apply]

theorem conjugation_mul {n : ℕ} (U V X : QubitMatrix n) :
    conjugation (U * V) X = conjugation U (conjugation V X) := by
  simp only [conjugation, Matrix.conjTranspose_mul, mul_assoc]

theorem adjointCoordinates_mul {n : ℕ} (U V : QubitMatrix n) :
    adjointCoordinates (U * V) = adjointCoordinates U * adjointCoordinates V := by
  apply Matrix.mulVec_injective
  funext c
  apply encode_injective
  rw [← Matrix.mulVec_mulVec, encode_adjointCoordinates, encode_adjointCoordinates,
    encode_adjointCoordinates, conjugation_mul]

/-- The two actual inverse identities, without assuming a coordinate action. -/
theorem adjointCoordinates_inverse {n : ℕ} (U : QubitMatrix n)
    (hl : U.conjTranspose * U = 1) (hr : U * U.conjTranspose = 1) :
    adjointCoordinates U.conjTranspose * adjointCoordinates U = 1 ∧
    adjointCoordinates U * adjointCoordinates U.conjTranspose = 1 := by
  constructor
  · rw [← adjointCoordinates_mul, hl, adjointCoordinates_one]
  · rw [← adjointCoordinates_mul, hr, adjointCoordinates_one]

end

end AdditiveDichotomyRebuild.BellPauliVectorization
