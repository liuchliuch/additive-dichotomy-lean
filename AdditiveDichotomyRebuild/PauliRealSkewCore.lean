import AdditiveDichotomyRebuild.PauliTensorCore

/-! Real-matrix and transpose helpers for the finite odd-Y certificate. -/
namespace AdditiveDichotomyRebuild.PauliRealSkewCore
open GateSemantics PauliSamplingCoordinates
open OneSitePauliAlgebra (pauliX pauliY pauliZ)
open scoped BigOperators Matrix
noncomputable section

abbrev RealQubitMatrix (n : ℕ) := Matrix (Bits n) (Bits n) ℝ

def complexify {n : ℕ} (A : RealQubitMatrix n) : QubitMatrix n :=
  fun y x => (A y x : ℂ)

def realPart {n : ℕ} (A : QubitMatrix n) : RealQubitMatrix n :=
  fun y x => (A y x).re

def realSkew (n : ℕ) : Submodule ℝ (RealQubitMatrix n) where
  carrier := {A | A.transpose = -A}
  zero_mem' := by simp
  add_mem' := by intro A B hA hB; simp_all [Matrix.transpose_add, add_comm]
  smul_mem' := by intro r A hA; simp_all [Matrix.transpose_smul, smul_neg]

@[simp] theorem mem_realSkew {n : ℕ} (A : RealQubitMatrix n) :
    A ∈ realSkew n ↔ A.transpose = -A := Iff.rfl

@[simp] theorem realPart_complexify {n : ℕ} (A : RealQubitMatrix n) :
    realPart (complexify A) = A := by ext y x; simp [realPart, complexify]

theorem complexify_injective {n : ℕ} : Function.Injective (@complexify n) := by
  intro A B h
  simpa using congrArg realPart h

@[simp] theorem complexify_zero {n : ℕ} : complexify (0 : RealQubitMatrix n) = 0 := by
  ext y x; simp [complexify]

@[simp] theorem complexify_smul {n : ℕ} (r : ℝ) (A : RealQubitMatrix n) :
    complexify (r • A) = r • complexify A := by
  ext y x; simp [complexify, Complex.real_smul]

@[simp] theorem complexify_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (A : ι → RealQubitMatrix n) : complexify (∑ i ∈ s, A i) = ∑ i ∈ s, complexify (A i) := by
  ext y x; simp [complexify, Matrix.sum_apply]

@[simp] theorem realPart_add {n : ℕ} (A B : QubitMatrix n) :
    realPart (A + B) = realPart A + realPart B := by ext y x; simp [realPart]

@[simp] theorem realPart_smul {n : ℕ} (r : ℝ) (A : QubitMatrix n) :
    realPart (r • A) = r • realPart A := by ext y x; simp [realPart]

@[simp] theorem realPart_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (A : ι → QubitMatrix n) : realPart (∑ i ∈ s, A i) = ∑ i ∈ s, realPart (A i) := by
  ext y x; simp [realPart, Matrix.sum_apply]

def transposeSign (j : Fin 4) : ℂ := if j = 2 then -1 else 1

theorem unary_transpose (j : Fin 4) :
    (unaryPauli j).transpose = transposeSign j • unaryPauli j := by
  fin_cases j <;> ext y x <;> fin_cases y <;> fin_cases x <;>
    simp [unaryPauli, transposeSign, pauliX, pauliY, pauliZ, Matrix.transpose_apply]

theorem pauli_transpose {n : ℕ} (p : Label n) :
    (pauli p).transpose = (∏ i, transposeSign (p i)) • pauli p := by
  ext y x
  simp only [Matrix.transpose_apply, pauli, tensor, Matrix.smul_apply, smul_eq_mul]
  have h (i : Fin n) := congrFun (congrFun (unary_transpose (p i)) (y i)) (x i)
  simp only [Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul] at h
  simp only [h, Finset.prod_mul_distrib]

theorem basisMatrix_eq_real_scale {n : ℕ} (p : Label n) :
    basisMatrix p = ((Real.sqrt 2)⁻¹ ^ n : ℝ) • pauli p := by
  rw [basisMatrix_eq_scale_pauli]
  ext y x
  simp [rootTwo, Complex.real_smul]

theorem hermitian_of_real_skew {n : ℕ} (A : RealQubitMatrix n)
    (hA : A ∈ realSkew n) :
    ((-Complex.I) • complexify A).conjTranspose = (-Complex.I) • complexify A := by
  have he (y x : Bits n) : A x y = -A y x := congrFun (congrFun hA y) x
  ext y x
  simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, complexify]
  rw [he y x]
  simp

theorem transpose_of_real_skew {n : ℕ} (A : RealQubitMatrix n)
    (hA : A ∈ realSkew n) :
    ((-Complex.I) • complexify A).transpose = -((-Complex.I) • complexify A) := by
  have he (y x : Bits n) : A x y = -A y x := congrFun (congrFun hA y) x
  ext y x
  simp only [Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul, complexify, Matrix.neg_apply]
  rw [he y x]
  simp

theorem trace_mul_zero_of_symmetric_skew {n : ℕ} (B A : QubitMatrix n)
    (hB : B.transpose = B) (hA : A.transpose = -A) : Matrix.trace (B * A) = 0 := by
  have h : Matrix.trace (B * A) = -Matrix.trace (B * A) := by
    calc
      Matrix.trace (B * A) = Matrix.trace ((B * A).transpose) := (Matrix.trace_transpose _).symm
      _ = -Matrix.trace (A * B) := by rw [Matrix.transpose_mul, hA, hB, neg_mul, Matrix.trace_neg]
      _ = -Matrix.trace (B * A) := by rw [Matrix.trace_mul_comm]
  have : (2 : ℂ) * Matrix.trace (B * A) = 0 := by linear_combination h
  exact (mul_eq_zero.mp this).resolve_left (by norm_num)

theorem pauli_i_real {n : ℕ} (p : Label n) (hp : (pauli p).transpose = -pauli p) :
    complexify (realPart (Complex.I • pauli p)) = Complex.I • pauli p := by
  ext y x
  have ht : pauli p x y = -pauli p y x := congrFun (congrFun hp y) x
  have hh : star (pauli p y x) = pauli p x y :=
    congrFun (congrFun (pauli_hermitian p) x) y
  have hz : (pauli p y x).re = 0 := by
    have hr := congrArg Complex.re hh
    rw [ht] at hr
    simp only [Complex.star_def, Complex.conj_re, Complex.neg_re] at hr
    linarith
  apply Complex.ext
  · simp [complexify, realPart]
  · simp [complexify, hz]

theorem pauli_i_real_skew {n : ℕ} (p : Label n)
    (hp : (pauli p).transpose = -pauli p) :
    realPart (Complex.I • pauli p) ∈ realSkew n := by
  have ht (y x : Bits n) : pauli p x y = -pauli p y x := congrFun (congrFun hp y) x
  ext y x
  change (Complex.I * pauli p x y).re = -(Complex.I * pauli p y x).re
  rw [ht y x]
  simp

/-- Completeness for every real skew matrix, with explicit real coefficients. -/
theorem real_skew_expansion {n : ℕ} (A : RealQubitMatrix n)
    (hA : A ∈ realSkew n) :
    A = ∑ p : Label n,
      (realCoefficient ((-Complex.I) • complexify A) p * (Real.sqrt 2)⁻¹ ^ n) •
        realPart (Complex.I • pauli p) := by
  let B := (-Complex.I) • complexify A
  have hB : B.conjTranspose = B := hermitian_of_real_skew A hA
  have he := congrArg (fun M : QubitMatrix n => realPart (Complex.I • M))
    (pauli_complete B)
  have hc (p : Label n) : coefficient B p • basisMatrix p =
      (realCoefficient B p * (Real.sqrt 2)⁻¹ ^ n) • pauli p := by
    rw [basisMatrix_eq_real_scale, ← realCoefficient_cast B hB p]
    ext y x
    simp [Complex.real_smul, mul_assoc]
  simp only [hc, Finset.smul_sum, realPart_sum] at he
  have hl : realPart (Complex.I • B) = A := by
    ext y x
    simp [realPart, B, complexify, Complex.mul_re, Complex.mul_im]
  rw [hl] at he
  convert he using 1
  apply Finset.sum_congr rfl
  intro p hp
  rw [smul_comm, realPart_smul]

/-- Purely even/symmetric tensor labels have zero coordinates in a skew matrix. -/
theorem realCoefficient_zero_of_symmetric {n : ℕ} (A : RealQubitMatrix n)
    (hA : A ∈ realSkew n) (p : Label n) (hp : (pauli p).transpose = pauli p) :
    realCoefficient ((-Complex.I) • complexify A) p = 0 := by
  have hb : (basisMatrix p).transpose = basisMatrix p := by
    rw [basisMatrix_eq_real_scale, Matrix.transpose_smul, hp]
  have ht := trace_mul_zero_of_symmetric_skew (basisMatrix p)
    ((-Complex.I) • complexify A) hb (transpose_of_real_skew A hA)
  simp only [realCoefficient, coefficient, ht, Complex.zero_re]

end
end AdditiveDichotomyRebuild.PauliRealSkewCore
