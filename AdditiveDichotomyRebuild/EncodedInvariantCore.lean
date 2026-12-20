import AdditiveDichotomyRebuild.NativePolynomialCleanControl

/-!
# Literal computational encodings and invariant generator restrictions

An encoding is an injection of computational basis labels. The invariant
relation is rectangular matrix intertwining, including all off-code rows.
It is stronger than a principal-submatrix equality and is closed under
actual products, sums, and Hermitian brackets.
-/
namespace AdditiveDichotomyRebuild.EncodedInvariantCore
open GateSemantics WeakCompressionBounds
open scoped BigOperators
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- Literal zero extension of computational basis columns. -/
def encodingMatrix (e : I ↪ J) : Matrix J I ℂ := fun y x => if e x = y then 1 else 0

/-- Every column, including every off-code row, is specified. -/
def Represents (e : I ↪ J) (P : Matrix J J ℂ) (A : Matrix I I ℂ) : Prop :=
  P * encodingMatrix e = encodingMatrix e * A

@[simp] theorem mul_encodingMatrix (e : I ↪ J) (P : Matrix J J ℂ) (y : J) (x : I) :
    (P * encodingMatrix e) y x = P y (e x) := by
  simp [Matrix.mul_apply, encodingMatrix, mul_ite]

@[simp] theorem encodingMatrix_mul_on (e : I ↪ J) (A : Matrix I I ℂ) (y x : I) :
    (encodingMatrix e * A) (e y) x = A y x := by
  simp [Matrix.mul_apply, encodingMatrix, e.injective.eq_iff, ite_mul]

@[simp] theorem encodingMatrix_mul_off (e : I ↪ J) (A : Matrix I I ℂ)
    (y : J) (hy : y ∉ Set.range e) (x : I) :
    (encodingMatrix e * A) y x = 0 := by
  have hne : ∀ z, e z ≠ y := by intro z hz; exact hy ⟨z, hz⟩
  simp [Matrix.mul_apply, encodingMatrix, hne]

theorem represents_iff (e : I ↪ J) (P : Matrix J J ℂ) (A : Matrix I I ℂ) :
    Represents e P A ↔
      (∀ y x, P (e y) (e x) = A y x) ∧
      (∀ y, y ∉ Set.range e → ∀ x, P y (e x) = 0) := by
  constructor
  · intro h
    constructor
    · intro y x
      have h' := congrFun (congrFun h (e y)) x
      simpa using h'
    · intro y hy x
      have h' := congrFun (congrFun h y) x
      simpa [encodingMatrix_mul_off e A y hy x] using h'
  · rintro ⟨hon, hoff⟩
    ext y x
    by_cases hy : y ∈ Set.range e
    · obtain ⟨z, rfl⟩ := hy
      simpa using hon z x
    · simpa [encodingMatrix_mul_off e A y hy x] using hoff y hy x

theorem Represents.add {e : I ↪ J} {P Q : Matrix J J ℂ} {A B : Matrix I I ℂ}
    (hP : Represents e P A) (hQ : Represents e Q B) : Represents e (P + Q) (A + B) := by
  unfold Represents at *
  rw [Matrix.add_mul, Matrix.mul_add, hP, hQ]

theorem Represents.smul {e : I ↪ J} {P : Matrix J J ℂ} {A : Matrix I I ℂ}
    (h : Represents e P A) (c : ℂ) : Represents e (c • P) (c • A) := by
  unfold Represents at *
  rw [Matrix.smul_mul, Matrix.mul_smul, h]

theorem Represents.real_smul {e : I ↪ J} {P : Matrix J J ℂ} {A : Matrix I I ℂ}
    (h : Represents e P A) (r : ℝ) : Represents e (r • P) (r • A) := by
  convert h.smul (r : ℂ) using 1 <;> ext y x <;> simp [Complex.real_smul]

theorem Represents.mul {e : I ↪ J} {P Q : Matrix J J ℂ} {A B : Matrix I I ℂ}
    (hP : Represents e P A) (hQ : Represents e Q B) : Represents e (P * Q) (A * B) := by
  unfold Represents at *
  rw [Matrix.mul_assoc, hQ, ← Matrix.mul_assoc, hP, Matrix.mul_assoc]

theorem Represents.sub {e : I ↪ J} {P Q : Matrix J J ℂ} {A B : Matrix I I ℂ}
    (hP : Represents e P A) (hQ : Represents e Q B) : Represents e (P - Q) (A - B) := by
  unfold Represents at *
  rw [Matrix.sub_mul, Matrix.mul_sub, hP, hQ]

theorem represents_one (e : I ↪ J) : Represents e 1 1 := by
  simp [Represents]

theorem Represents.pow {e : I ↪ J} {P : Matrix J J ℂ} {A : Matrix I I ℂ}
    (h : Represents e P A) (m : ℕ) : Represents e (P ^ m) (A ^ m) := by
  induction m with
  | zero => simpa using represents_one e
  | succ m ih => simpa only [pow_succ] using ih.mul h

/-- Rectangular tensor products expose the physical pair decomposition. -/
def tensorMatrix {n : ℕ} {R C : Type*} (M : Fin n → Matrix R C ℂ) :
    Matrix (Fin n → R) (Fin n → C) ℂ := fun y x => ∏ i, M i (y i) (x i)

theorem tensorMatrix_mul {n : ℕ} {R C S : Type*} [Fintype C]
    (M : Fin n → Matrix R C ℂ) (N : Fin n → Matrix C S ℂ) :
    tensorMatrix (fun i => M i * N i) = tensorMatrix M * tensorMatrix N := by
  ext y x
  simp only [tensorMatrix, Matrix.mul_apply, ← Finset.prod_mul_distrib]
  rw [Fintype.prod_sum]

/-- Local rectangular intertwinings tensor exactly, without an assumption
about intermediate dynamics remaining inside the code. -/
theorem tensorMatrix_intertwines {n : ℕ} {R C : Type*} [Fintype R] [Fintype C]
    (P : Fin n → Matrix R R ℂ) (A : Fin n → Matrix C C ℂ)
    (E : Fin n → Matrix R C ℂ) (h : ∀ i, P i * E i = E i * A i) :
    tensorMatrix P * tensorMatrix E = tensorMatrix E * tensorMatrix A := by
  rw [← tensorMatrix_mul, ← tensorMatrix_mul]
  congr 1
  funext i
  exact h i

end
end AdditiveDichotomyRebuild.EncodedInvariantCore
