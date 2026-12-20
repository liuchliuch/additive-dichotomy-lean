import AdditiveDichotomyRebuild.TransverseControlReductionPauli
import AdditiveDichotomyRebuild.TransverseControlReductionFactorization
import AdditiveDichotomyRebuild.TransverseControlReductionAntisymmetric

namespace AdditiveDichotomyRebuild.TransverseControlReduction
open GateSemantics PauliSamplingCoordinates
open OneSitePauliAlgebra hiding UnaryMatrix
open scoped BigOperators Matrix Kronecker
noncomputable section
set_option maxHeartbeats 800000

def realXYLinear (n : ℕ) : QubitMatrix n →ₗ[ℝ] (Bits n → ℝ) where
  toFun := realXYCoefficient
  map_add' A B := by
    funext p
    simp [realXYCoefficient, xyCoefficient, mul_add, Matrix.trace_add, Complex.add_re]
  map_smul' c A := by
    funext p
    simp [realXYCoefficient, xyCoefficient, mul_smul_comm, Matrix.trace_smul,
      smul_eq_mul, Complex.mul_re]
    ring

theorem independent_coefficient_slices_independent_matrices {n : ℕ}
    {A : QubitMatrix (n + 1)} (hT : ComputationalSlicing.IsTransverse A)
    (i : Fin (n + 1))
    (h : LinearIndependent ℝ ![coefficientPortSlice (realXYCoefficient A) i 0,
      coefficientPortSlice (realXYCoefficient A) i 1]) :
    LinearIndependent ℝ ![portX A i, portY A i] := by
  apply LinearIndependent.of_comp (realXYLinear n)
  convert h using 1
  funext b p
  fin_cases b <;>
    simp [Function.comp_apply, realXYLinear, coefficientPortSlice,
      realXYCoefficient_portX hT, realXYCoefficient_portY hT]

/-- Nonsimplicity of the literal real X/Y coefficient tensor yields a
linearly independent pair of actual matrix slices at a real physical port. -/
theorem nonsimple_transverse_independent_port {n : ℕ} {A : QubitMatrix (n + 1)}
    (hT : ComputationalSlicing.IsTransverse A)
    (hn : ¬ IsSimpleRealTensor (realXYCoefficient A)) :
    ∃ i : Fin (n + 1), LinearIndependent ℝ ![portX A i, portY A i] := by
  obtain ⟨i, hi⟩ := not_simple_exists_independent_port hn
  exact ⟨i, independent_coefficient_slices_independent_matrices hT i hi⟩

/-- The transverse nonsimple branch now starts only from nonsimplicity,
not a supplied independent-port or Schmidt-decomposition witness. -/
theorem nonsimple_transverse_actual_two_stage_hopping {n : ℕ} {A : QubitMatrix (n + 2)}
    (hT : ComputationalSlicing.IsTransverse A) (hH : A.conjTranspose = A)
    (hn : ¬ IsSimpleRealTensor (realXYCoefficient A)) :
    ∃ i : Fin (n + 2), ∃ W : QubitMatrix ((n + 1) + (n + 1)),
      W = (-1 / 2 : ℂ) • pinHeadQubits
        (hermitianBracket (firstTailOverlap A i) (secondTailOverlap A i)) 0 ∧
      ComputationalSlicing.IsTransverse W ∧ W.conjTranspose = W ∧ W ≠ 0 ∧ ¬ IsUnit W ∧
      ∃ j : Fin ((n + 1) + (n + 1)), ∃ s : Bits ((n + 1) + n), ∃ c : ℝ, c ≠ 0 ∧
        (c⁻¹ : ℂ) • pinTail (hermitianBracket (firstOverlap (n := (n + 1) + n) W j)
          (secondOverlap (n := (n + 1) + n) W j)) s = DualRailHopping.hopping := by
  obtain ⟨i, hi⟩ := nonsimple_transverse_independent_port hT hn
  obtain ⟨hx, hind⟩ := real_independent_slice_conditions hi
  exact ⟨i, independent_port_actual_two_stage_hopping hT hH i hx hind⟩

def equatorialVector (v : Bit → ℝ) : UnaryMatrix := ∑ b : Bit, (v b : ℂ) • xyPauli b

theorem equatorialVector_formula (v : Bit → ℝ) :
    equatorialVector v = (v 0 : ℂ) • pauliX + (v 1 : ℂ) • pauliY := by
  simp [equatorialVector, Fin.sum_univ_two, xyPauli]

theorem equatorialVector_nonzero {v : Bit → ℝ} (hv : v ≠ 0) : equatorialVector v ≠ 0 := by
  intro hz
  have he := congrArg (fun A : UnaryMatrix => A 0 1) hz
  rw [equatorialVector_formula] at he
  have hre := congrArg Complex.re he
  have him := congrArg Complex.im he
  simp [pauliX, pauliY] at hre him
  apply hv
  funext b
  fin_cases b <;> simp_all

theorem tensor_equatorialVector_expand {n : ℕ} (c : ℝ) (v : Fin n → Bit → ℝ) :
    (c : ℂ) • tensor (fun i => equatorialVector (v i)) =
      ∑ p : Bits n, ((c * ∏ i, v i (p i) : ℝ) : ℂ) • xyWord p := by
  ext y x
  simp only [Matrix.smul_apply, smul_eq_mul, tensor, equatorialVector, Matrix.sum_apply,
    Complex.ofReal_mul, Complex.ofReal_prod, xyWord]
  rw [Fintype.prod_sum]
  simp only [Finset.mul_sum, Finset.prod_mul_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  ring

/-- The simple coefficient case reconstructs an actual product of
nonzero equatorial Hermitian unary factors, with a nonzero real scalar. -/
theorem simple_transverse_matrix_factorization {n : ℕ} {A : QubitMatrix n}
    (hT : ComputationalSlicing.IsTransverse A) (hH : A.conjTranspose = A) (hA : A ≠ 0)
    (hs : IsSimpleRealTensor (realXYCoefficient A)) :
    ∃ (c : ℝ) (v : Fin n → Bit → ℝ), c ≠ 0 ∧ (∀ i, v i ≠ 0) ∧
      (∀ i, equatorialVector (v i) ≠ 0) ∧
      A = (c : ℂ) • tensor (fun i => equatorialVector (v i)) := by
  obtain ⟨base, hb, _, hv, hf⟩ := nonzero_simple_normalized_factorization hs
    (realXYCoefficient_ne_zero hT hH hA)
  refine ⟨realXYCoefficient A base, pivotFactors (realXYCoefficient A) base,
    hb, hv, fun i => equatorialVector_nonzero (hv i), ?_⟩
  calc
    A = ∑ p : Bits n, (realXYCoefficient A p : ℂ) • xyWord p :=
      transverse_real_xy_complete hT hH
    _ = ∑ p : Bits n, ((realXYCoefficient A base *
        ∏ i, pivotFactors (realXYCoefficient A) base i (p i) : ℝ) : ℂ) • xyWord p := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [hf p]
    _ = _ := (tensor_equatorialVector_expand _ _).symm

end
end AdditiveDichotomyRebuild.TransverseControlReduction
