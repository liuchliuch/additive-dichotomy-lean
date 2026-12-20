import AdditiveDichotomyRebuild.TransverseControlReductionCoordinates

namespace AdditiveDichotomyRebuild.TransverseControlReduction
open GateSemantics PauliSamplingCoordinates
open OneSitePauliAlgebra hiding UnaryMatrix
open scoped BigOperators Matrix Kronecker
noncomputable section
set_option maxHeartbeats 800000

def xyPauli (b : Bit) : UnaryMatrix := if b = 0 then pauliX else pauliY

def xyWord {n : ℕ} (p : Bits n) : QubitMatrix n := tensor (fun i => xyPauli (p i))

def xyCoefficient {n : ℕ} (A : QubitMatrix n) (p : Bits n) : ℂ :=
  (2 : ℂ)⁻¹ ^ n * Matrix.trace (xyWord p * A)

def realXYCoefficient {n : ℕ} (A : QubitMatrix n) (p : Bits n) : ℝ := (xyCoefficient A p).re

theorem xyPauli_hermitian (b : Bit) : (xyPauli b).conjTranspose = xyPauli b := by
  fin_cases b
  · simpa [xyPauli, unaryPauli] using unaryPauli_hermitian 1
  · simpa [xyPauli, unaryPauli] using unaryPauli_hermitian 2

theorem xyWord_hermitian {n : ℕ} (p : Bits n) : (xyWord p).conjTranspose = xyWord p := by
  simp only [xyWord, tensor_conjTranspose, xyPauli_hermitian]

theorem xyCoefficient_real {n : ℕ} {A : QubitMatrix n}
    (hH : A.conjTranspose = A) (p : Bits n) :
    (realXYCoefficient A p : ℂ) = xyCoefficient A p := by
  have hr : star (xyCoefficient A p) = xyCoefficient A p := by
    simp [xyCoefficient, trace_mul_star_of_hermitian (xyWord p) A (xyWord_hermitian p) hH]
  have hi := congrArg Complex.im hr
  simp only [Complex.star_def, Complex.conj_im] at hi
  apply Complex.ext
  · rfl
  · change 0 = (xyCoefficient A p).im
    linarith

theorem xyPauli_kernel (y x u v : Bit) :
    (∑ b : Bit, xyPauli b y x * xyPauli b u v) =
      if y = v ∧ x = u ∧ y ≠ x then 2 else 0 := by
  fin_cases y <;> fin_cases x <;> fin_cases u <;> fin_cases v <;>
    norm_num [xyPauli, pauliX, pauliY, Fin.sum_univ_two]

theorem xyWord_kernel {n : ℕ} (y x u v : Bits n) :
    (∑ p : Bits n, xyWord p y x * xyWord p u v) =
      if y = v ∧ x = u ∧ ∀ i, y i ≠ x i then (2 : ℂ) ^ n else 0 := by
  simp only [xyWord, tensor, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (i : Fin n) (b : Bit) =>
    xyPauli b (y i) (x i) * xyPauli b (u i) (v i))]
  simp only [xyPauli_kernel]
  by_cases h : y = v ∧ x = u ∧ ∀ i, y i ≠ x i
  · obtain ⟨rfl, rfl, h⟩ := h
    simp [h]
  · rw [if_neg h]
    obtain ⟨i, hi⟩ : ∃ i, ¬ (y i = v i ∧ x i = u i ∧ y i ≠ x i) := by
      by_contra hn
      push Not at hn
      exact h ⟨funext (fun i => (hn i).1), funext (fun i => (hn i).2.1), fun i => (hn i).2.2⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

/-- Completeness in the literal full-antidiagonal matrix space. -/
theorem transverse_xy_complete {n : ℕ} {A : QubitMatrix n}
    (hT : ComputationalSlicing.IsTransverse A) :
    A = ∑ p : Bits n, xyCoefficient A p • xyWord p := by
  ext y x
  simp only [xyCoefficient, trace_mul_entries, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  have he : (∑ p : Bits n, ∑ u : Bits n, ∑ v : Bits n,
        (2 : ℂ)⁻¹ ^ n * (xyWord p u v * A v u) * xyWord p y x) =
      (2 : ℂ)⁻¹ ^ n * ∑ u : Bits n, ∑ v : Bits n,
        (∑ p : Bits n, xyWord p y x * xyWord p u v) * A v u := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro u hu
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro v hv
    apply Finset.sum_congr rfl
    intro p hp
    ring
  rw [he]
  by_cases hxy : ∀ i, y i ≠ x i
  · simp [xyWord_kernel, hxy, ite_and, ite_mul, inv_pow, mul_assoc]
  · have hz : A y x = 0 := hT y x (by simpa using hxy)
    simp [xyWord_kernel, hxy, hz]

/-- Real tensor coefficients for every actual transverse Hermitian matrix. -/
theorem transverse_real_xy_complete {n : ℕ} {A : QubitMatrix n}
    (hT : ComputationalSlicing.IsTransverse A) (hH : A.conjTranspose = A) :
    A = ∑ p : Bits n, (realXYCoefficient A p : ℂ) • xyWord p := by
  simpa only [xyCoefficient_real hH] using transverse_xy_complete hT

theorem realXYCoefficient_ne_zero {n : ℕ} {A : QubitMatrix n}
    (hT : ComputationalSlicing.IsTransverse A) (hH : A.conjTranspose = A) (hA : A ≠ 0) :
    realXYCoefficient A ≠ 0 := by
  intro hz
  apply hA
  rw [transverse_real_xy_complete hT hH, hz]
  simp

theorem xyWord_port {n : ℕ} (p : Bits (n + 1)) (i : Fin (n + 1)) :
    portMatrix (xyWord p) i = xyPauli (p i) ⊗ₖ xyWord (Fin.removeNth i p) := by
  ext ⟨b,y⟩ ⟨c,x⟩
  change (∏ j, xyPauli (p j) (Fin.insertNth (α := fun _ => Bit) i b y j) (Fin.insertNth (α := fun _ => Bit) i c x j)) = _
  rw [Fin.prod_univ_succAbove _ i]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove,
    Matrix.kronecker_apply, xyWord, tensor, Fin.removeNth]

theorem trace_portMatrix {n : ℕ} (A : QubitMatrix (n + 1)) (i : Fin (n + 1)) :
    Matrix.trace (portMatrix A i) = Matrix.trace A := by
  simp only [Matrix.trace, Matrix.diag_apply, portMatrix, Matrix.submatrix_apply]
  exact Equiv.sum_comp (portEquiv i) (fun x => A x x)

theorem xyPauli_trace_X (b : Bit) :
    Matrix.trace (xyPauli b * pauliX) = if b = 0 then 2 else 0 := by
  fin_cases b <;> norm_num [xyPauli, pauliX, pauliY, Matrix.trace, Matrix.diag,
    Matrix.mul_apply, Fin.sum_univ_two]

theorem xyPauli_trace_Y (b : Bit) :
    Matrix.trace (xyPauli b * pauliY) = if b = 0 then 0 else 2 := by
  fin_cases b <;> norm_num [xyPauli, pauliX, pauliY, Matrix.trace, Matrix.diag,
    Matrix.mul_apply, Fin.sum_univ_two]

theorem xyCoefficient_port {n : ℕ} {A : QubitMatrix (n + 1)}
    (hT : ComputationalSlicing.IsTransverse A) (i : Fin (n + 1)) (b : Bit) (p : Bits n) :
    xyCoefficient A (Fin.insertNth i b p) =
      if b = 0 then xyCoefficient (portX A i) p else xyCoefficient (portY A i) p := by
  unfold xyCoefficient
  rw [← trace_portMatrix _ i, portMatrix_mul, xyWord_port, transverse_port_decomposition hT,
    Fin.insertNth_apply_same, Fin.removeNth_insertNth]
  simp only [headTail, mul_add, Matrix.trace_add, ← Matrix.mul_kronecker_mul,
    Matrix.trace_kronecker, xyPauli_trace_X, xyPauli_trace_Y]
  by_cases hb : b = 0 <;> simp [hb, pow_succ] <;> ring

@[simp] theorem realXYCoefficient_portX {n : ℕ} {A : QubitMatrix (n + 1)}
    (hT : ComputationalSlicing.IsTransverse A) (i : Fin (n + 1)) (p : Bits n) :
    realXYCoefficient A (Fin.insertNth i 0 p) = realXYCoefficient (portX A i) p := by
  simp [realXYCoefficient, xyCoefficient_port hT]

@[simp] theorem realXYCoefficient_portY {n : ℕ} {A : QubitMatrix (n + 1)}
    (hT : ComputationalSlicing.IsTransverse A) (i : Fin (n + 1)) (p : Bits n) :
    realXYCoefficient A (Fin.insertNth i 1 p) = realXYCoefficient (portY A i) p := by
  simp [realXYCoefficient, xyCoefficient_port hT]

end
end AdditiveDichotomyRebuild.TransverseControlReduction
