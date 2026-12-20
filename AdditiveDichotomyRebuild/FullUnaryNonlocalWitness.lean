import AdditiveDichotomyRebuild.FullLocalNormalizerProduct
import AdditiveDichotomyRebuild.PauliTensorCore

/-!
# A native nonlocal Pauli coefficient from failure of product preservation

If every conjugated one-site Pauli has only one-site Pauli coefficients,
Hermitian Pauli completeness reconstructs the full local real Lie space.
Finite-dimensional injectivity upgrades its forward invariance to actual
normalization, which forces the original pure-product condition. Taking
the contrapositive supplies a native gate and a genuinely nonlocal word.
-/
namespace AdditiveDichotomyRebuild.FullUnaryNonlocalWitness

open GateSemantics
open OneSitePauliAlgebra hiding UnaryMatrix
open PauliSamplingCoordinates GlobalCommonDiagonal AxisLineNormalization
open LocalAdjointProductRigidity OneAxisNormalizerMonomial FullLocalNormalizerProduct
open scoped BigOperators Matrix

noncomputable section

/-- The word acts nontrivially on two distinct physical ports. -/
def Nonlocal {n : ℕ} (p : Label n) : Prop :=
  ∃ j l, j ≠ l ∧ p j ≠ 0 ∧ p l ≠ 0

theorem unaryPauli_mem_tracelessHermitian {a : Fin 4} (ha : a ≠ 0) :
    unaryPauli a ∈ tracelessHermitian := by
  refine ⟨unaryPauli_hermitian _, ?_⟩
  fin_cases a <;> simp_all [unaryPauli, Matrix.trace, Matrix.diag,
    Fin.sum_univ_succ, pauliX, pauliY, pauliZ]

theorem basisMatrix_one_site {n : ℕ} (p : Label n) (i : Fin n)
    (hi : p i ≠ 0) (hothers : ∀ j, j ≠ i → p j = 0) :
    basisMatrix p ∈ siteSpace tracelessHermitian n := by
  classical
  have hpa : pauli p = siteOperator i (unaryPauli (p i)) := by
    change tensor (fun k => unaryPauli (p k)) =
      tensor (fun k => if k = i then unaryPauli (p i) else 1)
    congr 1
    funext k
    by_cases hk : k = i
    · subst k; simp
    · simp [hothers k hk, hk, unaryPauli]
  rw [basisMatrix_eq_scale_pauli, hpa]
  have hc : (rootTwo⁻¹) ^ n = (((Real.sqrt 2)⁻¹ ^ n : ℝ) : ℂ) := by simp [rootTwo]
  rw [hc]
  change (((Real.sqrt 2)⁻¹ ^ n : ℝ) • siteOperator i (unaryPauli (p i))) ∈ _
  exact Submodule.smul_mem _ _
    (site_mem_siteSpace _ i (unaryPauli_mem_tracelessHermitian hi))

theorem coefficient_zero_word {n : ℕ} {A : QubitMatrix n}
    (ht : Matrix.trace A = 0) : coefficient A (fun _ => 0) = 0 := by
  rw [coefficient_formula]
  have hz : pauli (fun _ : Fin n => 0) = 1 := by
    simp [pauli, unaryPauli]
  rw [hz, one_mul, ht, mul_zero]

/-- Completeness and reality reconstruct the actual real local subspace. -/
theorem mem_siteSpace_of_nonlocal_coefficients_zero {n : ℕ} {A : QubitMatrix n}
    (hH : A.conjTranspose = A) (ht : Matrix.trace A = 0)
    (hzero : ∀ p, Nonlocal p → coefficient A p = 0) :
    A ∈ siteSpace tracelessHermitian n := by
  classical
  rw [pauli_complete A]
  apply Submodule.sum_mem
  intro p hp
  by_cases hn : Nonlocal p
  · rw [hzero p hn, zero_smul]
    exact Submodule.zero_mem _
  by_cases hz : ∀ i, p i = 0
  · have he : p = fun _ => 0 := funext hz
    rw [he, coefficient_zero_word ht, zero_smul]
    exact Submodule.zero_mem _
  push Not at hz
  obtain ⟨i, hi⟩ := hz
  have hothers : ∀ j, j ≠ i → p j = 0 := by
    intro j hji
    by_contra hj
    exact hn ⟨i, j, Ne.symm hji, hi, hj⟩
  rw [← realCoefficient_cast A hH p]
  change (realCoefficient A p : ℝ) • basisMatrix p ∈ _
  exact Submodule.smul_mem _ _ (basisMatrix_one_site p i hi hothers)

theorem conjugated_site_pauli_hermitian {n : ℕ} (U : QubitMatrix n)
    (i : Fin n) (a : Fin 4) :
    (U * siteOperator i (unaryPauli a) * U.conjTranspose).conjTranspose =
      U * siteOperator i (unaryPauli a) * U.conjTranspose := by
  have hs : (siteOperator i (unaryPauli a)).conjTranspose = siteOperator i (unaryPauli a) := by
    change (tensor (fun k => if k = i then unaryPauli a else 1)).conjTranspose =
      tensor (fun k => if k = i then unaryPauli a else 1)
    rw [tensor_conjTranspose]
    congr 1
    funext k
    by_cases hk : k = i <;> simp [hk]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hs, Matrix.mul_assoc]

theorem conjugated_site_pauli_trace_zero {n : ℕ} {U : QubitMatrix n}
    (hU : IsUnitary U) (i : Fin n) (a : Fin 4) (ha : a ≠ 0) :
    Matrix.trace (U * siteOperator i (unaryPauli a) * U.conjTranspose) = 0 := by
  classical
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU.1, one_mul]
  change Matrix.trace (tensor (fun k => if k = i then unaryPauli a else 1)) = 0
  rw [tensor_trace]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simpa using (unaryPauli_mem_tracelessHermitian ha).2

theorem tracelessHermitian_xyz {A : UnaryMatrix} (hA : A ∈ tracelessHermitian) :
    A = (vectorPart A).x • unaryPauli 1 + (vectorPart A).y • unaryPauli 2 +
      (vectorPart A).z • unaryPauli 3 := by
  calc
    A = axis (vectorPart A) := axis_eq_of_mem_tracelessHermitian hA
    _ = (vectorPart A).x • pauliX + (vectorPart A).y • pauliY +
        (vectorPart A).z • pauliZ := by
      simpa only [axis, Complex.ofReal_zero, zero_smul, zero_add,
        ← real_smul_unary_eq] using matrix_eq_pauli_expansion 0 (vectorPart A)
    _ = _ := rfl

/-- Forward locality of all three unary Pauli directions already gives
normalization: the inverse direction follows from finite dimension. -/
theorem normalizes_local_space_of_coefficients_zero {n : ℕ} {U : QubitMatrix n}
    (hU : IsUnitary U)
    (hz : ∀ i a, a ≠ 0 → ∀ p, Nonlocal p →
      coefficient (U * siteOperator i (unaryPauli a) * U.conjTranspose) p = 0) :
    (siteSpace tracelessHermitian n).map (conjugationLinear U) =
      siteSpace tracelessHermitian n := by
  classical
  have hpauli (i : Fin n) (a : Fin 4) (ha : a ≠ 0) :
      conjugationLinear U (siteOperator i (unaryPauli a)) ∈ siteSpace tracelessHermitian n :=
    mem_siteSpace_of_nonlocal_coefficients_zero
      (conjugated_site_pauli_hermitian U i a)
      (conjugated_site_pauli_trace_zero hU i a ha) (hz i a ha)
  have hgen (i : Fin n) (A : UnaryMatrix) (hA : A ∈ tracelessHermitian) :
      conjugationLinear U (siteOperator i A) ∈ siteSpace tracelessHermitian n := by
    change conjugationLinear U (siteLinear i A) ∈ _
    rw [tracelessHermitian_xyz hA]
    simp only [map_add, map_smul]
    exact Submodule.add_mem _
      (Submodule.add_mem _ (Submodule.smul_mem _ _ (hpauli i 1 (by decide)))
        (Submodule.smul_mem _ _ (hpauli i 2 (by decide))))
      (Submodule.smul_mem _ _ (hpauli i 3 (by decide)))
  apply Submodule.eq_of_le_of_finrank_eq
  · apply Submodule.map_le_iff_le_comap.mpr
    apply Submodule.span_le.mpr
    rintro _ ⟨i, A, hA, rfl⟩
    exact hgen i A hA
  · let e : QubitMatrix n ≃ₗ[ℝ] QubitMatrix n :=
      { toLinearMap := conjugationLinear U
        invFun := conjugationLinear U.conjTranspose
        left_inv := conjugation_inverse_left hU
        right_inv := conjugation_inverse_right hU }
    exact e.finrank_map_eq _

/-- The conclusion refers to an actual finite native gate, an actual input
port, a nonidentity unary Pauli, and a nonzero actual Pauli coefficient. -/
theorem native_nonlocal_pauli_witness (G : GateLibrary)
    (hP : ¬ SatisfiesProductCondition G) :
    ∃ g : Fin G.size, ∃ i : Fin (G.arity g), ∃ a : Fin 4, a ≠ 0 ∧
      ∃ p : Label (G.arity g),
        coefficient (G.matrix g * siteOperator i (unaryPauli a) * (G.matrix g).conjTranspose) p ≠ 0 ∧
        ∃ j l, j ≠ l ∧ p j ≠ 0 ∧ p l ≠ 0 := by
  classical
  by_contra hn
  apply hP
  intro g
  apply full_local_normalizer_preserves_products (G.unitary g)
  apply normalizes_local_space_of_coefficients_zero (G.unitary g)
  intro i a ha p hp
  by_contra hc
  exact hn ⟨g, i, a, ha, p, hc, hp⟩

end
end AdditiveDichotomyRebuild.FullUnaryNonlocalWitness
