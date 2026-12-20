import AdditiveDichotomyRebuild.TransverseControlReductionSwap

namespace AdditiveDichotomyRebuild.TransverseControlReduction
open GateSemantics PauliSamplingCoordinates
open OneSitePauliAlgebra hiding UnaryMatrix
open scoped BigOperators Matrix
noncomputable section
set_option maxHeartbeats 1000000

theorem xyPauli_trace_equatorialVector (b : Bit) (v : Bit → ℝ) :
    Matrix.trace (xyPauli b * equatorialVector v) = 2 * (v b : ℂ) := by
  rw [equatorialVector_formula]
  simp only [mul_add, mul_smul_comm, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
    xyPauli_trace_X, xyPauli_trace_Y]
  fin_cases b <;> simp <;> ring

theorem xyCoefficient_scaled_product {n : ℕ} (c : ℝ) (v : Fin n → Bit → ℝ) (p : Bits n) :
    xyCoefficient ((c : ℂ) • tensor (fun i => equatorialVector (v i))) p =
      ((realProductTensor c v p : ℝ) : ℂ) := by
  simp only [xyCoefficient, xyWord, mul_smul_comm, Matrix.trace_smul, smul_eq_mul,
    tensor_trace_mul, xyPauli_trace_equatorialVector, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, realProductTensor,
    Complex.ofReal_mul, Complex.ofReal_prod]
  have hn : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [inv_pow]
  field_simp

theorem realXYCoefficient_scaled_product {n : ℕ} (c : ℝ) (v : Fin n → Bit → ℝ) :
    realXYCoefficient ((c : ℂ) • tensor (fun i => equatorialVector (v i))) =
      realProductTensor c v := by
  funext p
  simp only [realXYCoefficient, xyCoefficient_scaled_product, Complex.ofReal_re]

/-- Literal exchange of the two ordered physical qubit ports. -/
def exchangePorts {n : ℕ} (A : QubitMatrix n) (i j : Fin n) : QubitMatrix n :=
  A.submatrix (fun x => x ∘ Equiv.swap i j) (fun x => x ∘ Equiv.swap i j)

theorem exchangePorts_tensor {n : ℕ} (F : Fin n → UnaryMatrix) (i j : Fin n) :
    exchangePorts (tensor F) i j = tensor (fun k => F (Equiv.swap i j k)) := by
  ext y x
  have h := Equiv.prod_comp (Equiv.swap i j)
    (fun k => F k (y (Equiv.swap i j k)) (x (Equiv.swap i j k)))
  simpa only [exchangePorts, Matrix.submatrix_apply, tensor, Function.comp_apply,
    Equiv.swap_apply_self] using h.symm

theorem exchangePorts_smul {n : ℕ} (A : QubitMatrix n) (i j : Fin n) (c : ℂ) :
    exchangePorts (c • A) i j = c • exchangePorts A i j := rfl

theorem exchangePorts_hermitian {n : ℕ} {A : QubitMatrix n}
    (hH : A.conjTranspose = A) (i j : Fin n) :
    (exchangePorts A i j).conjTranspose = exchangePorts A i j := by
  simp only [exchangePorts, Matrix.conjTranspose_submatrix, hH]

theorem exchangePorts_transverse {n : ℕ} {A : QubitMatrix n}
    (hT : ComputationalSlicing.IsTransverse A) (i j : Fin n) :
    ComputationalSlicing.IsTransverse (exchangePorts A i j) := by
  rintro y x ⟨k, hk⟩
  apply hT _ _
  exact ⟨Equiv.swap i j k, by simpa only [Function.comp_apply, Equiv.swap_apply_self] using hk⟩

theorem add_transverse {n : ℕ} {A B : QubitMatrix n}
    (hA : ComputationalSlicing.IsTransverse A) (hB : ComputationalSlicing.IsTransverse B) :
    ComputationalSlicing.IsTransverse (A + B) := by
  intro y x h
  simp only [Matrix.add_apply, hA y x h, hB y x h, add_zero]

theorem realXYCoefficient_swap_sum {n : ℕ} (c : ℝ) (v : Fin n → Bit → ℝ) (i j : Fin n) :
    realXYCoefficient ((c : ℂ) • tensor (fun k => equatorialVector (v k)) +
      exchangePorts ((c : ℂ) • tensor (fun k => equatorialVector (v k))) i j) =
        swapProductSum c v i j := by
  rw [exchangePorts_smul, exchangePorts_tensor]
  change realXYLinear n (_ + _) = _
  rw [map_add]
  change realXYCoefficient _ + realXYCoefficient _ = _
  rw [realXYCoefficient_scaled_product, realXYCoefficient_scaled_product]
  rfl

/-- The homogeneous exception has one actual unit equatorial Pauli axis. -/
def IsEquatorialAxis (P : UnaryMatrix) : Prop :=
  IsUnaryAxis P ∧ ∃ a b : ℝ, P = (a : ℂ) • pauliX + (b : ℂ) • pauliY

theorem equatorialVector_eq_axis (v : Bit → ℝ) :
    equatorialVector v = axis ⟨v 0, v 1, 0⟩ := by
  rw [equatorialVector_formula]
  ext y x
  fin_cases y <;> fin_cases x <;> apply Complex.ext <;>
    simp [axis, matrix, pauliX, pauliY]

theorem equatorialVector_normalize {v : Bit → ℝ} (hv : v ≠ 0) :
    ∃ (s : ℝ) (P : UnaryMatrix), s ≠ 0 ∧ IsEquatorialAxis P ∧
      equatorialVector v = (s : ℂ) • P := by
  let u : Coordinates := ⟨v 0, v 1, 0⟩
  have hu : u ≠ zeroCoordinates := by
    intro h
    apply hv
    have hx := congrArg Coordinates.x h
    have hy := congrArg Coordinates.y h
    funext b
    fin_cases b
    · simpa [u, zeroCoordinates] using hx
    · simpa [u, zeroCoordinates] using hy
  let s : ℝ := Real.sqrt (normSq u)
  have hs : s ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (normSq_pos_of_ne_zero hu))
  refine ⟨s, axis (normalizedCoordinates u), hs, ?_, ?_⟩
  · refine ⟨(isUnaryAxis_iff _).mpr ⟨normalizedCoordinates u, normSq_normalized hu, rfl⟩,
      s⁻¹ * v 0, s⁻¹ * v 1, ?_⟩
    ext y x
    fin_cases y <;> fin_cases x <;> apply Complex.ext <;>
      simp [normalizedCoordinates, scale, u, axis, matrix, pauliX, pauliY, s]
  · rw [equatorialVector_eq_axis]
    change axis u = (s : ℂ) • axis (scale s⁻¹ u)
    rw [axis_scale, smul_smul]
    simp [hs]

theorem tensor_constant_smul_eq {n : ℕ} (s : ℂ) (P : UnaryMatrix) :
    tensor (fun _ : Fin n => s • P) = s ^ n • tensor (fun _ : Fin n => P) := by
  ext y x
  simp [tensor, Finset.prod_mul_distrib]

theorem homogeneous_product_normalize {n : ℕ} {d : ℝ} (hd : d ≠ 0)
    {w : Bit → ℝ} (hw : w ≠ 0) :
    ∃ (c : ℝ) (P : UnaryMatrix), c ≠ 0 ∧ IsEquatorialAxis P ∧
      (d : ℂ) • tensor (fun _ : Fin n => equatorialVector w) =
        (c : ℂ) • tensor (fun _ : Fin n => P) := by
  obtain ⟨s, P, hs, hP, he⟩ := equatorialVector_normalize hw
  refine ⟨d * s ^ n, P, mul_ne_zero hd (pow_ne_zero _ hs), hP, ?_⟩
  simp only [he, tensor_constant_smul_eq, smul_smul, Complex.ofReal_mul, Complex.ofReal_pow]

/-- A finite syntax of actual matrices. Every constructor is one of the
literal copies, brackets, computational pins, ordered exchanges, sums or
real rescalings used by the source's fixed-depth transverse argument.
No compiler or availability predicate is smuggled into this definition. -/
inductive TransverseMatrixRecipe {m : ℕ} (A : QubitMatrix m) : {n : ℕ} → QubitMatrix n → Prop
  | initial : TransverseMatrixRecipe A A
  | scale {n : ℕ} {B : QubitMatrix n} (c : ℝ) :
      TransverseMatrixRecipe A B → TransverseMatrixRecipe A ((c : ℂ) • B)
  | exchangeAdd {n : ℕ} {B : QubitMatrix n} (i j : Fin n) :
      TransverseMatrixRecipe A B → TransverseMatrixRecipe A (B + exchangePorts B i j)
  | commonTail {n : ℕ} {B : QubitMatrix (n + 1)} (i : Fin (n + 1)) (s : Bits n) :
      TransverseMatrixRecipe A B → TransverseMatrixRecipe A
        (pinTail (hermitianBracket (firstOverlap B i) (secondOverlap B i)) s)
  | commonHead {n : ℕ} {B : QubitMatrix (n + 1)} (i : Fin (n + 1)) :
      TransverseMatrixRecipe A B → TransverseMatrixRecipe A
        (pinHeadQubits (hermitianBracket (firstTailOverlap B i) (secondTailOverlap B i)) 0)

theorem singular_transverse_recipe {m n : ℕ} {A : QubitMatrix m} {B : QubitMatrix (n + 1)}
    (hT : ComputationalSlicing.IsTransverse B) (hH : B.conjTranspose = B)
    (hB : B ≠ 0) (hs : ¬ IsUnit B) (hr : TransverseMatrixRecipe A B) :
    TransverseMatrixRecipe A DualRailHopping.hopping := by
  obtain ⟨i, s, c, hc, he⟩ := singular_transverse_actual_overlap_hopping hT hH hB hs
  have h := TransverseMatrixRecipe.scale c⁻¹ (TransverseMatrixRecipe.commonTail i s hr)
  simpa only [Complex.ofReal_inv, he] using h

theorem nonsimple_transverse_recipe {m n : ℕ} {A : QubitMatrix m} {B : QubitMatrix (n + 2)}
    (hT : ComputationalSlicing.IsTransverse B) (hH : B.conjTranspose = B)
    (hn : ¬ IsSimpleRealTensor (realXYCoefficient B)) (hr : TransverseMatrixRecipe A B) :
    TransverseMatrixRecipe A DualRailHopping.hopping := by
  obtain ⟨i, W, he, ht, hh, hz, hs, _⟩ := nonsimple_transverse_actual_two_stage_hopping hT hH hn
  have hw : TransverseMatrixRecipe A W := by
    rw [he]
    simpa only [Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_one,
      Complex.ofReal_ofNat] using
      TransverseMatrixRecipe.scale (-1 / 2) (TransverseMatrixRecipe.commonHead i hr)
  exact singular_transverse_recipe ht hh hz hs hw

/-- Complete matrix-level transverse reduction, with the actual homogeneous
axis exception and a finite recipe ending at the original hopping matrix. -/
theorem transverse_alternatives {n : ℕ} {A : QubitMatrix (n + 2)}
    (hT : ComputationalSlicing.IsTransverse A) (hH : A.conjTranspose = A) (hA : A ≠ 0) :
    (∃ (c : ℝ) (P : UnaryMatrix), c ≠ 0 ∧ IsEquatorialAxis P ∧
      A = (c : ℂ) • tensor (fun _ : Fin (n + 2) => P)) ∨
      TransverseMatrixRecipe A DualRailHopping.hopping := by
  by_cases hs : IsSimpleRealTensor (realXYCoefficient A)
  · obtain ⟨c, v, hc, hv, _, hfactor⟩ := simple_transverse_matrix_factorization hT hH hA hs
    by_cases hd : ∀ i j, binaryDet (v i) (v j) = 0
    · left
      obtain ⟨d, w, hd, hw, he⟩ := all_binaryDet_zero_homogeneous hc v hv hd
      obtain ⟨a, P, ha, hP, hnorm⟩ := homogeneous_product_normalize (n := n + 2) hd hw
      refine ⟨a, P, ha, hP, ?_⟩
      apply Eq.trans _ hnorm
      rw [hfactor, tensor_equatorialVector_expand, tensor_equatorialVector_expand]
      apply Finset.sum_congr rfl
      intro p hp
      exact congrArg (fun z : ℝ => (z : ℂ) • xyWord p) (congrFun he p)
    · push Not at hd
      obtain ⟨i, j, hij⟩ := hd
      right
      apply nonsimple_transverse_recipe (add_transverse hT (exchangePorts_transverse hT i j))
        (by simp only [Matrix.conjTranspose_add, hH, exchangePorts_hermitian hH])
        (B := A + exchangePorts A i j)
      · rw [hfactor, realXYCoefficient_swap_sum]
        exact heterogeneous_swap_sum_not_simple hc v hv i j hij
      · exact TransverseMatrixRecipe.exchangeAdd i j TransverseMatrixRecipe.initial
  · exact Or.inr (nonsimple_transverse_recipe hT hH hs TransverseMatrixRecipe.initial)

end
end AdditiveDichotomyRebuild.TransverseControlReduction
