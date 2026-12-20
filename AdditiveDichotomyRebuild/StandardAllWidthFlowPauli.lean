import AdditiveDichotomyRebuild.PauliRealSkewCore
import AdditiveDichotomyRebuild.TwoReplicaTensorEigenbasis

/-! Pauli tensor identities for extending an actual Lie direction by one
port, together with real Pauli coordinates for the traceless skew space. -/
namespace AdditiveDichotomyRebuild.StandardAllWidthFlow

open GateSemantics PauliSamplingCoordinates
open OneSitePauliAlgebra (pauliX pauliY pauliZ)
open scoped BigOperators Matrix Matrix.Norms.L2Operator
attribute [local instance] LieRing.ofAssociativeRing
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

theorem unaryPauli_cyclic_factors {a : Fin 4} (ha : a ≠ 0) :
    ∃ b c : Fin 4, b ≠ 0 ∧ c ≠ 0 ∧
      unaryPauli b * unaryPauli c = Complex.I • unaryPauli a ∧
      unaryPauli c * unaryPauli b = (-Complex.I) • unaryPauli a := by
  let b : Fin 4 → Fin 4 := ![0, 2, 3, 1]
  let c : Fin 4 → Fin 4 := ![0, 3, 1, 2]
  refine ⟨b a, c a, ?_, ?_, ?_, ?_⟩
  · fin_cases a <;> first | exact (ha rfl).elim | decide
  · fin_cases a <;> first | exact (ha rfl).elim | decide
  all_goals fin_cases a <;> try exact (ha rfl).elim
  all_goals ext y x
  all_goals fin_cases y <;> fin_cases x <;>
    norm_num [b, c, unaryPauli, pauliX, pauliY, pauliZ, Matrix.mul_apply,
      Fin.sum_univ_two, Complex.I_mul_I]

/-- If precisely one tensor factor contributes a phase in the product,
then the product of the physical matrices acquires that single phase. -/
theorem pauli_mul_of_local_phase {n : ℕ} (p q r : Label n) (i : Fin n) (z : ℂ)
    (hi : unaryPauli (p i) * unaryPauli (q i) = z • unaryPauli (r i))
    (hoff : ∀ j, j ≠ i → unaryPauli (p j) * unaryPauli (q j) = unaryPauli (r j)) :
    pauli p * pauli q = z • pauli r := by
  classical
  change tensor (fun j => unaryPauli (p j)) * tensor (fun j => unaryPauli (q j)) =
    z • tensor (fun j => unaryPauli (r j))
  rw [← tensor_mul]
  have he : (fun j => unaryPauli (p j)*unaryPauli (q j)) =
      fun j => (if j=i then z else 1) • unaryPauli (r j) := by
    funext j
    by_cases h : j=i
    · subst j
      simpa only [ite_true] using hi
    · simpa only [ite_eq_right h, one_smul] using hoff j h
  rw [he, TwoReplicaTensorEigenbasis.tensor_family_smul]
  simp

theorem pauli_skew_bracket_of_local_phase {n : ℕ} (p q r : Label n) (i : Fin n)
    (hpq : unaryPauli (p i) * unaryPauli (q i) = Complex.I • unaryPauli (r i))
    (hqp : unaryPauli (q i) * unaryPauli (p i) = (-Complex.I) • unaryPauli (r i))
    (hoff : ∀ j, j ≠ i → unaryPauli (p j) * unaryPauli (q j) = unaryPauli (r j) ∧
      unaryPauli (q j) * unaryPauli (p j) = unaryPauli (r j)) :
    ⁅Complex.I • pauli p, Complex.I • pauli q⁆ = (-2 : ℝ) • (Complex.I • pauli r) := by
  have hp := pauli_mul_of_local_phase p q r i Complex.I hpq (fun j hj => (hoff j hj).1)
  have hq := pauli_mul_of_local_phase q p r i (-Complex.I) hqp (fun j hj => (hoff j hj).2)
  change (Complex.I • pauli p) * (Complex.I • pauli q) -
    (Complex.I • pauli q) * (Complex.I • pauli p) = _
  simp only [smul_mul_smul, Complex.I_mul_I, hp, hq, neg_smul]
  module

@[simp] theorem pauli_zero_label (n : ℕ) : pauli (0 : Label n) = 1 := by
  change tensor (fun _ : Fin n => (1 : UnaryMatrix)) = 1
  exact tensor_one n

/-- A traceless skew-adjoint matrix expands in the imaginary Pauli tensors
with real coefficients, and the identity tensor has coefficient zero. -/
theorem traceless_skew_pauli_expansion {n : ℕ} {A : QubitMatrix n}
    (hskew : Aᴴ = -A) (htrace : Matrix.trace A = 0) :
    ∃ c : Label n → ℝ, c 0 = 0 ∧ A = ∑ p : Label n, c p • (Complex.I • pauli p) := by
  let B := (-Complex.I) • A
  have hB : Bᴴ = B := by
    simp only [B, neg_smul, Matrix.conjTranspose_neg, Matrix.conjTranspose_smul,
      Complex.star_def, Complex.conj_I, hskew, smul_neg, neg_neg]
  have hBT : Matrix.trace B = 0 := by simp only [B, Matrix.trace_smul, htrace, smul_zero]
  let c (p : Label n) := realCoefficient B p * (Real.sqrt 2)⁻¹ ^ n
  have hc0 : c 0 = 0 := by
    have hc : coefficient B 0 = 0 := by
      rw [coefficient_formula, pauli_zero_label, one_mul, hBT, mul_zero]
    simp only [c, realCoefficient, hc, Complex.zero_re, zero_mul]
  have hBpauli : B = ∑ p : Label n, c p • pauli p := by
    conv_lhs => rw [pauli_complete B]
    apply Finset.sum_congr rfl
    intro p _
    rw [PauliRealSkewCore.basisMatrix_eq_real_scale, ← realCoefficient_cast B hB p]
    ext y x
    simp [c, Matrix.smul_apply, Complex.real_smul, mul_assoc]
  refine ⟨c, hc0, ?_⟩
  calc
    A = Complex.I • B := by
      change A = Complex.I • ((-Complex.I) • A)
      rw [smul_smul]
      norm_num [Complex.I_mul_I]
    _ = ∑ p : Label n, c p • (Complex.I • pauli p) := by
      conv_lhs => rw [hBpauli, Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro p _
      rw [smul_comm]

end
end AdditiveDichotomyRebuild.StandardAllWidthFlow
