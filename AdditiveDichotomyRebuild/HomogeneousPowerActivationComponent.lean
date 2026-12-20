import AdditiveDichotomyRebuild.UnaryAxisDiagonalNormalizer
import AdditiveDichotomyRebuild.PauliTensorCore

/-! Actual Pauli components of a native conjugated site operator. -/

namespace AdditiveDichotomyRebuild.HomogeneousPowerActivation

open GateSemantics OneSitePauliAlgebra CommonUnaryFrame GlobalCommonDiagonal
open UnaryAxisTensorAlgebra UnaryAxisDiagonalNormalizer PauliSamplingCoordinates
open PortTensorFactorization
open scoped BigOperators

noncomputable section

/-- `0`, `1`, `2` denote the local I, X, and YZ subspaces. -/
def localKind (j : Fin 4) : Fin 3 := if j = 0 then 0 else if j = 1 then 1 else 2

def componentPattern {n : ℕ} (p : Label n) : Fin n → Fin 3 := fun i => localKind (p i)

/-- The literal finite Pauli expansion restricted to one I/X/YZ pattern. -/
def pauliComponent {n : ℕ} (A : QubitMatrix n) (k : Fin n → Fin 3) : QubitMatrix n :=
  ∑ p : Label n, (if componentPattern p = k then coefficient A p else 0) • basisMatrix p

@[simp] theorem localKind_eq_two (j : Fin 4) :
    localKind j = 2 ↔ j = 2 ∨ j = 3 := by
  fin_cases j <;> simp [localKind]

theorem coefficient_pauli_expansion {n : ℕ} (c : Label n → ℂ) (q : Label n) :
    coefficient (∑ p : Label n, c p • basisMatrix p) q = c q := by
  unfold coefficient
  rw [Matrix.trace_mul_comm, trace_sum_smul_mul]
  simp [basisMatrix_trace_orthogonal]

@[simp] theorem coefficient_pauliComponent {n : ℕ} (A : QubitMatrix n)
    (k : Fin n → Fin 3) (p : Label n) :
    coefficient (pauliComponent A k) p =
      if componentPattern p = k then coefficient A p else 0 :=
  coefficient_pauli_expansion _ _

theorem pauliComponent_ne_zero {n : ℕ} (A : QubitMatrix n) (p : Label n)
    (hp : coefficient A p ≠ 0) : pauliComponent A (componentPattern p) ≠ 0 := by
  intro h
  apply hp
  have hh := congrArg (fun B => coefficient B p) h
  rw [coefficient_pauliComponent, ite_eq_left rfl] at hh
  simpa [coefficient] using hh

theorem pauliComponent_hermitian {n : ℕ} (A : QubitMatrix n)
    (hA : A.conjTranspose = A) (k : Fin n → Fin 3) :
    (pauliComponent A k).conjTranspose = pauliComponent A k := by
  classical
  simp only [pauliComponent, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul,
    basisMatrix_hermitian]
  apply Finset.sum_congr rfl
  intro p _
  split_ifs <;> simp [coefficient_star A hA]

theorem sum_pauliComponent {n : ℕ} (A : QubitMatrix n) :
    (∑ k : Fin n → Fin 3, pauliComponent A k) = A := by
  classical
  calc
    _ = ∑ p : Label n, coefficient A p • basisMatrix p := by
      simp only [pauliComponent]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro p _
      simp [ite_smul]
    _ = A := (pauli_complete A).symm

theorem pauli_mem_X_algebra {n : ℕ} (p : Label n)
    (hp : ∀ i, p i = 0 ∨ p i = 1) : pauli p ∈ axisTensorAlgebra pauliX n := by
  apply tensorFactors_mem_axisTensorAlgebra
  intro i
  rcases hp i with h | h
  · simpa [unaryPauli, h] using one_mem_unaryAxisSpan pauliX
  · simpa [unaryPauli, h] using axis_mem_unaryAxisSpan pauliX

/-- Completeness of the actual Pauli basis detects an off-axis factor. -/
theorem outside_X_algebra_has_YZ_coefficient {n : ℕ} (A : QubitMatrix n)
    (hA : A ∉ axisTensorAlgebra pauliX n) :
    ∃ p : Label n, coefficient A p ≠ 0 ∧ ∃ i, p i = 2 ∨ p i = 3 := by
  classical
  by_contra! h
  apply hA
  rw [pauli_complete A]
  apply Submodule.sum_mem
  intro p _
  by_cases hp : coefficient A p = 0
  · simp [hp]
  · apply Submodule.smul_mem
    rw [basisMatrix_eq_scale_pauli]
    apply Submodule.smul_mem
    apply pauli_mem_X_algebra
    intro i
    have hi := h p hp i
    generalize hpi : p i = j at hi ⊢
    fin_cases j <;> simp_all

theorem outside_X_algebra_has_nonzero_YZ_component {n : ℕ} (A : QubitMatrix n)
    (hA : A ∉ axisTensorAlgebra pauliX n) :
    ∃ k : Fin n → Fin 3, pauliComponent A k ≠ 0 ∧ ∃ i, k i = 2 := by
  obtain ⟨p, hp, i, hi⟩ := outside_X_algebra_has_YZ_coefficient A hA
  exact ⟨componentPattern p, pauliComponent_ne_zero A p hp, i,
    (localKind_eq_two (p i)).mpr hi⟩

theorem pauliX_isUnaryAxis : IsUnaryAxis pauliX := by
  apply (isUnaryAxis_iff pauliX).mpr
  exact ⟨east, east_normSq, axis_east.symm⟩

theorem native_X_hermitian (G : GateLibrary) (g : Fin G.size)
    (i : Fin (G.arity g)) :
    (G.matrix g * siteOperator i pauliX * (G.matrix g).conjTranspose).conjTranspose =
      G.matrix g * siteOperator i pauliX * (G.matrix g).conjTranspose := by
  have hs : (siteOperator i pauliX).conjTranspose = siteOperator i pauliX := by
    simp only [siteOperator, tensorFactors_conjTranspose]
    congr 1
    funext j
    dsimp [siteFactors]
    split_ifs
    · exact pauliX_isUnaryAxis.1
    · simp
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hs, mul_assoc]

/-- A native gate and its original ordered port, without any support hypothesis. -/
theorem native_X_has_nonzero_YZ_component (G : GateLibrary)
    (hm : ¬ SatisfiesMonomialCondition G) :
    ∃ (g : Fin G.size) (i : Fin (G.arity g)) (k : Fin (G.arity g) → Fin 3),
      pauliComponent (G.matrix g * siteOperator i pauliX * (G.matrix g).conjTranspose) k ≠ 0 ∧
      ∃ j, k j = 2 := by
  obtain ⟨g, i, hi⟩ := native_forward_axis_outside_algebra G hm pauliX_isUnaryAxis
  obtain ⟨k, hk, hj⟩ := outside_X_algebra_has_nonzero_YZ_component _ hi
  exact ⟨g, i, k, hk, hj⟩

theorem native_X_has_nonzero_hermitian_YZ_component (G : GateLibrary)
    (hm : ¬ SatisfiesMonomialCondition G) :
    ∃ (g : Fin G.size) (i : Fin (G.arity g)) (k : Fin (G.arity g) → Fin 3),
      let B := pauliComponent
        (G.matrix g * siteOperator i pauliX * (G.matrix g).conjTranspose) k
      B ≠ 0 ∧ B.conjTranspose = B ∧ ∃ j, k j = 2 := by
  obtain ⟨g, i, k, hk, hj⟩ := native_X_has_nonzero_YZ_component G hm
  exact ⟨g, i, k, hk, pauliComponent_hermitian _ (native_X_hermitian G g i) k, hj⟩

end
end AdditiveDichotomyRebuild.HomogeneousPowerActivation
