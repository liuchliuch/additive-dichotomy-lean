import AdditiveDichotomyRebuild.HomogeneousPowerActivationComponent

namespace AdditiveDichotomyRebuild.HomogeneousPowerActivation

open GateSemantics OneSitePauliAlgebra GlobalCommonDiagonal
open PauliSamplingCoordinates PortTensorFactorization
open scoped BigOperators

noncomputable section

/-- Local conjugation on the specified original wire. -/
def wireAdX {n : ℕ} (i : Fin n) (A : QubitMatrix n) : QubitMatrix n :=
  siteOperator i pauliX * A * siteOperator i pauliX

/-- Average of the two complete computational pins, with an identity
reinserted on the pinned wire. -/
def wireProjectI {n : ℕ} (i : Fin n) (A : QubitMatrix n) : QubitMatrix n :=
  fun y x => if y i = x i then
    (1 / 2 : ℂ) * (A (Function.update y i 0) (Function.update x i 0) +
      A (Function.update y i 1) (Function.update x i 1)) else 0

def wireProjectX {n : ℕ} (i : Fin n) (A : QubitMatrix n) : QubitMatrix n :=
  (1 / 2 : ℂ) • (A + wireAdX i A) - wireProjectI i A

def wireProjectYZ {n : ℕ} (i : Fin n) (A : QubitMatrix n) : QubitMatrix n :=
  (1 / 2 : ℂ) • (A - wireAdX i A)

def wireProject {n : ℕ} (i : Fin n) (k : Fin 3) (A : QubitMatrix n) :
    QubitMatrix n := ![wireProjectI i A, wireProjectX i A, wireProjectYZ i A] k

theorem tensor_update_entries {n : ℕ} (F : Fin n → GateSemantics.UnaryMatrix) (i : Fin n)
    (y x : Bits n) (a b : Bit) :
    tensor F (Function.update y i a) (Function.update x i b) =
      (∏ j ∈ Finset.univ.erase i, F j (y j) (x j)) * F i a b := by
  classical
  unfold tensor
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  simp only [Function.update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  have hji := (Finset.mem_erase.mp hj).1
  simp [Function.update_of_ne hji]

theorem tensor_split_entries {n : ℕ} (F : Fin n → GateSemantics.UnaryMatrix) (i : Fin n)
    (y x : Bits n) :
    tensor F y x = (∏ j ∈ Finset.univ.erase i, F j (y j) (x j)) * F i (y i) (x i) := by
  classical
  exact (Finset.prod_erase_mul _ _ (Finset.mem_univ i)).symm

theorem wireProjectI_pauli {n : ℕ} (i : Fin n) (p : Label n) :
    wireProjectI i (pauli p) = if p i = 0 then pauli p else 0 := by
  classical
  ext y x
  have he : (if p i = 0 then pauli p else 0) y x =
      if p i = 0 then pauli p y x else 0 := by split_ifs <;> rfl
  rw [he]
  simp only [wireProjectI, pauli, tensor_update_entries]
  rw [tensor_split_entries (fun j => unaryPauli (p j)) i y x]
  generalize p i = a
  generalize y i = b
  generalize x i = c
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp [unaryPauli, pauliX, pauliY, pauliZ, Matrix.one_apply] <;> ring

theorem unary_X_conjugation (a : Fin 4) :
    pauliX * unaryPauli a * pauliX =
      (if localKind a = 2 then (-1 : ℂ) else 1) • unaryPauli a := by
  ext y x
  fin_cases a <;> fin_cases y <;> fin_cases x <;>
    simp [localKind, unaryPauli, pauliX, pauliY, pauliZ, Matrix.mul_apply,
      Fin.sum_univ_succ, Matrix.one_apply] <;> ring

theorem wireAdX_pauli {n : ℕ} (i : Fin n) (p : Label n) :
    wireAdX i (pauli p) =
      (if localKind (p i) = 2 then (-1 : ℂ) else 1) • pauli p := by
  classical
  change tensor (siteFactors i pauliX) * tensor (fun j => unaryPauli (p j)) *
      tensor (siteFactors i pauliX) = _
  rw [← tensor_mul, ← tensor_mul]
  ext y x
  simp only [tensor, Matrix.smul_apply, smul_eq_mul]
  calc
    _ = ∏ j : Fin n,
        (if j = i then (if localKind (p i) = 2 then (-1 : ℂ) else 1) else 1) *
          unaryPauli (p j) (y j) (x j) := by
      apply Finset.prod_congr rfl
      intro j _
      by_cases h : j = i
      · subst j
        simp [siteFactors, unary_X_conjugation]
      · simp [siteFactors, h]
    _ = _ := by rw [Finset.prod_mul_distrib]; simp [pauli, tensor]

theorem wireProjectI_add {n : ℕ} (i : Fin n) (A B : QubitMatrix n) :
    wireProjectI i (A + B) = wireProjectI i A + wireProjectI i B := by
  ext y x
  simp only [wireProjectI, Matrix.add_apply]
  split_ifs <;> ring

theorem wireProjectI_smul {n : ℕ} (i : Fin n) (c : ℂ) (A : QubitMatrix n) :
    wireProjectI i (c • A) = c • wireProjectI i A := by
  ext y x
  simp only [wireProjectI, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> ring

def wireProjection {n : ℕ} (i : Fin n) (k : Fin 3) :
    QubitMatrix n →ₗ[ℂ] QubitMatrix n where
  toFun := wireProject i k
  map_add' A B := by
    fin_cases k <;>
      simp [wireProject, wireProjectX, wireProjectYZ, wireAdX, add_mul, mul_add,
        wireProjectI_add] <;> module
  map_smul' c A := by
    fin_cases k <;>
      simp [wireProject, wireProjectX, wireProjectYZ, wireAdX, smul_mul_assoc,
        mul_smul_comm, wireProjectI_smul] <;> module

theorem wireProject_pauli {n : ℕ} (i : Fin n) (k : Fin 3) (p : Label n) :
    wireProject i k (pauli p) = if localKind (p i) = k then pauli p else 0 := by
  simp only [wireProject, wireProjectX, wireProjectYZ, wireProjectI_pauli, wireAdX_pauli]
  generalize p i = a
  fin_cases k <;> fin_cases a <;> simp [localKind] <;> module

theorem wireProject_basisMatrix {n : ℕ} (i : Fin n) (k : Fin 3) (p : Label n) :
    wireProject i k (basisMatrix p) =
      if localKind (p i) = k then basisMatrix p else 0 := by
  rw [basisMatrix_eq_scale_pauli]
  change wireProjection i k (_ • pauli p) = _
  rw [map_smul]
  change _ • wireProject i k (pauli p) = _
  rw [wireProject_pauli]
  split_ifs <;> simp

theorem wireProject_expansion {n : ℕ} (i : Fin n) (k : Fin 3) (A : QubitMatrix n) :
    wireProject i k A = ∑ p : Label n,
      (if localKind (p i) = k then coefficient A p else 0) • basisMatrix p := by
  conv_lhs => rw [pauli_complete A]
  change wireProjection i k (∑ p, coefficient A p • basisMatrix p) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [map_smul]
  change _ • wireProject i k (basisMatrix p) = _
  rw [wireProject_basisMatrix]
  split_ifs <;> simp

theorem coefficient_wireProject {n : ℕ} (i : Fin n) (k : Fin 3)
    (A : QubitMatrix n) (p : Label n) :
    coefficient (wireProject i k A) p =
      if localKind (p i) = k then coefficient A p else 0 := by
  rw [wireProject_expansion, coefficient_pauli_expansion]

theorem matrix_eq_of_pauli_coefficients {n : ℕ} {A B : QubitMatrix n}
    (h : ∀ p : Label n, coefficient A p = coefficient B p) : A = B := by
  calc
    A = ∑ p : Label n, coefficient A p • basisMatrix p := pauli_complete _
    _ = ∑ p : Label n, coefficient B p • basisMatrix p := by simp_rw [h]
    _ = B := (pauli_complete _).symm

theorem wireProject_pauliComponent {n : ℕ} (i : Fin n) (a : Fin 3)
    (k : Fin n → Fin 3) (A : QubitMatrix n) :
    wireProject i a (pauliComponent A k) =
      if k i = a then pauliComponent A k else 0 := by
  classical
  apply matrix_eq_of_pauli_coefficients
  intro p
  rw [coefficient_wireProject, coefficient_pauliComponent]
  by_cases hk : componentPattern p = k
  · have hi : localKind (p i) = k i := congrFun hk i
    simp only [hk, ite_true, hi]
    split_ifs
    · simp [coefficient_pauliComponent, hk]
    · simp [coefficient]
  · simp only [hk, ite_false, ite_self]
    split_ifs
    · simp [coefficient_pauliComponent, hk]
    · simp [coefficient]

theorem wireProject_pauliComponent_self {n : ℕ} (i : Fin n)
    (k : Fin n → Fin 3) (A : QubitMatrix n) :
    wireProject i (k i) (pauliComponent A k) = pauliComponent A k := by
  simp [wireProject_pauliComponent]

/-- A finite sequence of literal wire projections. -/
def projectWires {n : ℕ} (is : List (Fin n)) (k : Fin n → Fin 3)
    (A : QubitMatrix n) : QubitMatrix n :=
  is.foldr (fun i B => wireProject i (k i) B) A

theorem coefficient_projectWires {n : ℕ} (is : List (Fin n)) (k : Fin n → Fin 3)
    (A : QubitMatrix n) (p : Label n) :
    coefficient (projectWires is k A) p =
      if ∀ i ∈ is, localKind (p i) = k i then coefficient A p else 0 := by
  classical
  induction is with
  | nil => simp [projectWires]
  | cons i is ih =>
    change coefficient (wireProject i (k i) (projectWires is k A)) p = _
    rw [coefficient_wireProject, ih]
    by_cases hi : localKind (p i) = k i
    · simp [hi]
    · simp [hi]

def projectAllWires {n : ℕ} (k : Fin n → Fin 3) (A : QubitMatrix n) : QubitMatrix n :=
  projectWires (List.ofFn (fun i : Fin n => i)) k A

/-- Iterating the actual pin/conjugation projections yields exactly the
grouped Pauli component, with all original physical indices preserved. -/
theorem projectAllWires_eq_pauliComponent {n : ℕ} (k : Fin n → Fin 3)
    (A : QubitMatrix n) : projectAllWires k A = pauliComponent A k := by
  classical
  have hc (p : Label n) :
      coefficient (projectAllWires k A) p = coefficient (pauliComponent A k) p := by
    simp only [projectAllWires, coefficient_projectWires, coefficient_pauliComponent]
    congr 1
    simp [List.mem_ofFn, componentPattern, funext_iff]
  calc
    _ = ∑ p : Label n, coefficient (projectAllWires k A) p • basisMatrix p := pauli_complete _
    _ = ∑ p : Label n, coefficient (pauliComponent A k) p • basisMatrix p := by simp_rw [hc]
    _ = _ := (pauli_complete _).symm

theorem native_X_has_nonzero_actual_YZ_projection (G : GateLibrary)
    (hm : ¬ SatisfiesMonomialCondition G) :
    ∃ (g : Fin G.size) (i : Fin (G.arity g)) (k : Fin (G.arity g) → Fin 3),
      let B := projectAllWires k
        (G.matrix g * siteOperator i pauliX * (G.matrix g).conjTranspose)
      B ≠ 0 ∧ B.conjTranspose = B ∧ ∃ j, k j = 2 := by
  simp only [projectAllWires_eq_pauliComponent]
  exact native_X_has_nonzero_hermitian_YZ_component G hm

end
end AdditiveDichotomyRebuild.HomogeneousPowerActivation
