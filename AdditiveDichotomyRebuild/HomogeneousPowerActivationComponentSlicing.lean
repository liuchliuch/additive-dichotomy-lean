import AdditiveDichotomyRebuild.HomogeneousPowerActivationComponentProjection

namespace AdditiveDichotomyRebuild.HomogeneousPowerActivation

open GateSemantics OneSitePauliAlgebra GlobalCommonDiagonal PauliSamplingCoordinates
open scoped BigOperators
noncomputable section

/-- The actual local Pauli coefficient, with an identity reinserted at
the extracted wire. For Y and Z this reads exactly the four local blocks. -/
def wireSlice {n : ℕ} (i : Fin n) (a : Fin 4) (A : QubitMatrix n) : QubitMatrix n :=
  fun y x => if y i = x i then (1 / 2 : ℂ) *
    ∑ b : Bit, ∑ c : Bit, unaryPauli a b c *
      A (Function.update y i c) (Function.update x i b) else 0

theorem wireSlice_Y_apply {n : ℕ} (i : Fin n) (A : QubitMatrix n) (y x : Bits n) :
    wireSlice i 2 A y x = if y i = x i then
      (Complex.I / 2) * (A (Function.update y i 0) (Function.update x i 1) -
        A (Function.update y i 1) (Function.update x i 0)) else 0 := by
  simp only [wireSlice, unaryPauli, Fin.sum_univ_succ]
  split_ifs <;> simp [pauliY] <;> ring

theorem wireSlice_Z_apply {n : ℕ} (i : Fin n) (A : QubitMatrix n) (y x : Bits n) :
    wireSlice i 3 A y x = if y i = x i then
      (1 / 2 : ℂ) * (A (Function.update y i 0) (Function.update x i 0) -
        A (Function.update y i 1) (Function.update x i 1)) else 0 := by
  simp only [wireSlice, unaryPauli, Fin.sum_univ_succ]
  split_ifs <;> simp [pauliZ] <;> ring

def wireSlicing {n : ℕ} (i : Fin n) (a : Fin 4) :
    QubitMatrix n →ₗ[ℂ] QubitMatrix n where
  toFun := wireSlice i a
  map_add' A B := by
    ext y x
    simp only [wireSlice, Matrix.add_apply, mul_add, Finset.sum_add_distrib]
    split_ifs <;> ring
  map_smul' c A := by
    ext y x
    simp only [wireSlice, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs
    · simp only [Fin.sum_univ_succ]
      ring
    · ring

@[simp] theorem wireSlice_zero {n : ℕ} (i : Fin n) (a : Fin 4) :
    wireSlice i a (0 : QubitMatrix n) = 0 := map_zero (wireSlicing i a)

@[simp] theorem wireProject_zero {n : ℕ} (i : Fin n) (a : Fin 3) :
    wireProject i a (0 : QubitMatrix n) = 0 := map_zero (wireProjection i a)

theorem pauli_update_zero_entries {n : ℕ} (i : Fin n) (p : Label n) (y x : Bits n) :
    pauli (Function.update p i 0) y x =
      (∏ j ∈ Finset.univ.erase i, unaryPauli (p j) (y j) (x j)) *
        unaryPauli 0 (y i) (x i) := by
  classical
  unfold pauli
  rw [tensor_split_entries (fun j => unaryPauli (Function.update p i 0 j)) i]
  simp only [Function.update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  simp [Function.update_of_ne (Finset.mem_erase.mp hj).1]

theorem wireSlice_pauli {n : ℕ} (i : Fin n) (a : Fin 4) (p : Label n) :
    wireSlice i a (pauli p) =
      if p i = a then pauli (Function.update p i 0) else 0 := by
  classical
  ext y x
  have he : (if p i = a then pauli (Function.update p i 0) else 0) y x =
      if p i = a then pauli (Function.update p i 0) y x else 0 := by
    split_ifs <;> rfl
  rw [he, pauli_update_zero_entries]
  simp only [wireSlice, pauli, tensor_update_entries]
  generalize p i = b
  generalize y i = c
  generalize x i = d
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [unaryPauli, pauliX, pauliY, pauliZ, Fin.sum_univ_succ] <;>
      ring_nf <;> simp [Complex.I_sq]

theorem wireSlice_basisMatrix {n : ℕ} (i : Fin n) (a : Fin 4) (p : Label n) :
    wireSlice i a (basisMatrix p) =
      if p i = a then basisMatrix (Function.update p i 0) else 0 := by
  rw [basisMatrix_eq_scale_pauli]
  change wireSlicing i a (_ • pauli p) = _
  rw [map_smul]
  change _ • wireSlice i a (pauli p) = _
  rw [wireSlice_pauli]
  split_ifs <;> simp [basisMatrix_eq_scale_pauli]

theorem wireSlice_hermitian {n : ℕ} (i : Fin n) (a : Fin 4)
    (A : QubitMatrix n) (hA : A.conjTranspose = A) :
    (wireSlice i a A).conjTranspose = wireSlice i a A := by
  have he : wireSlice i a A = ∑ p : Label n,
      coefficient A p • wireSlice i a (basisMatrix p) := by
    conv_lhs => rw [pauli_complete A]
    change wireSlicing i a (∑ p, coefficient A p • basisMatrix p) = _
    simp only [map_sum, map_smul]
    rfl
  rw [he]
  simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, coefficient_star A hA]
  apply Finset.sum_congr rfl
  intro p _
  rw [wireSlice_basisMatrix]
  split_ifs <;> simp

/-- Actual local support invariant, stated by the three physical projections. -/
def HasWirePattern {n : ℕ} (A : QubitMatrix n) (k : Fin n → Fin 3) : Prop :=
  ∀ i, wireProject i (k i) A = A

theorem pauliComponent_hasWirePattern {n : ℕ} (A : QubitMatrix n)
    (k : Fin n → Fin 3) : HasWirePattern (pauliComponent A k) k :=
  fun i => wireProject_pauliComponent_self i k A

theorem linearMap_eq_on_basis {n : ℕ}
    (f g : QubitMatrix n →ₗ[ℂ] QubitMatrix n)
    (h : ∀ p : Label n, f (basisMatrix p) = g (basisMatrix p)) : f = g := by
  apply LinearMap.ext
  intro A
  rw [pauli_complete A]
  simp only [map_sum, map_smul, h]

theorem wireSlice_project_comm {n : ℕ} (i j : Fin n) (hij : i ≠ j)
    (a : Fin 4) (b : Fin 3) (A : QubitMatrix n) :
    wireProject j b (wireSlice i a A) = wireSlice i a (wireProject j b A) := by
  have hl : (wireProjection j b).comp (wireSlicing i a) =
      (wireSlicing i a).comp (wireProjection j b) := by
    apply linearMap_eq_on_basis
    intro p
    change wireProject j b (wireSlice i a (basisMatrix p)) =
      wireSlice i a (wireProject j b (basisMatrix p))
    rw [wireSlice_basisMatrix, wireProject_basisMatrix]
    by_cases h : p i = a
    · simp only [h, ite_true]
      rw [wireProject_basisMatrix]
      simp only [Function.update_of_ne hij.symm]
      split_ifs <;> simp [wireSlice_basisMatrix, h]
    · simp only [h, ite_false, wireProject_zero]
      split_ifs <;> simp [wireSlice_basisMatrix, h]
  exact LinearMap.congr_fun hl A

theorem wireSlice_identity_pattern {n : ℕ} (i : Fin n) (a : Fin 4)
    (A : QubitMatrix n) : wireProject i 0 (wireSlice i a A) = wireSlice i a A := by
  have hl : (wireProjection i 0).comp (wireSlicing i a) = wireSlicing i a := by
    apply linearMap_eq_on_basis
    intro p
    change wireProject i 0 (wireSlice i a (basisMatrix p)) = wireSlice i a (basisMatrix p)
    rw [wireSlice_basisMatrix]
    split_ifs
    · simp [wireProject_basisMatrix, localKind]
    · exact map_zero (wireProjection i 0)
  exact LinearMap.congr_fun hl A

theorem wireSlice_hasWirePattern {n : ℕ} (i : Fin n) (a : Fin 4)
    (A : QubitMatrix n) (k : Fin n → Fin 3) (hk : HasWirePattern A k) :
    HasWirePattern (wireSlice i a A) (Function.update k i 0) := by
  intro j
  by_cases hji : j = i
  · subst j
    simp only [Function.update_self]
    exact wireSlice_identity_pattern i a A
  · rw [Function.update_of_ne hji, wireSlice_project_comm i j (Ne.symm hji), hk]

theorem siteOperator_mul_basis_update {n : ℕ} (i : Fin n) (a : Fin 4)
    (p : Label n) : siteOperator i (unaryPauli a) *
      basisMatrix (Function.update p i 0) = basisMatrix (Function.update p i a) := by
  rw [basisMatrix_eq_scale_pauli, basisMatrix_eq_scale_pauli, mul_smul_comm]
  congr 1
  change tensor (siteFactors i (unaryPauli a)) *
      tensor (fun j => unaryPauli (Function.update p i 0 j)) = _
  rw [← tensor_mul]
  congr 1
  funext j
  by_cases h : j = i
  · subst j
    simp [siteFactors, unaryPauli]
  · simp [siteFactors, h, Function.update_of_ne h]

theorem wireProjectYZ_reconstruct {n : ℕ} (i : Fin n) (A : QubitMatrix n) :
    wireProject i 2 A = siteOperator i pauliY * wireSlice i 2 A +
      siteOperator i pauliZ * wireSlice i 3 A := by
  have hl : wireProjection i 2 =
      (LinearMap.mulLeft ℂ (siteOperator i pauliY)).comp (wireSlicing i 2) +
      (LinearMap.mulLeft ℂ (siteOperator i pauliZ)).comp (wireSlicing i 3) := by
    apply linearMap_eq_on_basis
    intro p
    change wireProject i 2 (basisMatrix p) =
      siteOperator i pauliY * wireSlice i 2 (basisMatrix p) +
        siteOperator i pauliZ * wireSlice i 3 (basisMatrix p)
    rw [wireProject_basisMatrix, wireSlice_basisMatrix, wireSlice_basisMatrix]
    have hY : pauliY = unaryPauli 2 := rfl
    have hZ : pauliZ = unaryPauli 3 := rfl
    rw [hY, hZ]
    generalize hp : p i = a
    fin_cases a <;> simp [localKind]
    all_goals rw [siteOperator_mul_basis_update]
    all_goals dsimp at hp
    all_goals have hu := Function.update_eq_self i p
    all_goals rw [hp] at hu
    all_goals rw [hu]
  exact LinearMap.congr_fun hl A

theorem patterned_YZ_has_nonzero_slice {n : ℕ} (A : QubitMatrix n)
    (k : Fin n → Fin 3) (hk : HasWirePattern A k) (hA : A ≠ 0)
    (i : Fin n) (hi : k i = 2) : wireSlice i 2 A ≠ 0 ∨ wireSlice i 3 A ≠ 0 := by
  by_contra! h
  apply hA
  have he := hk i
  rw [hi, wireProjectYZ_reconstruct, h.1, h.2, mul_zero, mul_zero, add_zero] at he
  exact he.symm

/-- A finite syntax containing only the actual Y and Z coefficient slices. -/
inductive WireSliceChain {n : ℕ} : QubitMatrix n → QubitMatrix n → Type
  | refl (A : QubitMatrix n) : WireSliceChain A A
  | y (i : Fin n) (A : QubitMatrix n) {B : QubitMatrix n} :
      WireSliceChain (wireSlice i 2 A) B → WireSliceChain A B
  | z (i : Fin n) (A : QubitMatrix n) {B : QubitMatrix n} :
      WireSliceChain (wireSlice i 3 A) B → WireSliceChain A B

def erasePattern {n : ℕ} (s : Finset (Fin n)) (k : Fin n → Fin 3) : Fin n → Fin 3 :=
  fun i => if i ∈ s then 0 else k i

/-- Every nonzero choice in this finite extraction is derived from the
actual two-slice reconstruction; no intermediate support is assumed. -/
theorem eliminate_YZ_sites {n : ℕ} (s : Finset (Fin n)) (A : QubitMatrix n)
    (k : Fin n → Fin 3) (hk : HasWirePattern A k) (hA : A ≠ 0)
    (hH : A.conjTranspose = A) (hs : ∀ i ∈ s, k i = 2) :
    ∃ B : QubitMatrix n, Nonempty (WireSliceChain A B) ∧ B ≠ 0 ∧
      B.conjTranspose = B ∧ HasWirePattern B (erasePattern s k) := by
  classical
  induction s using Finset.induction_on generalizing A k with
  | empty =>
    exact ⟨A, ⟨.refl A⟩, hA, hH, by simpa [HasWirePattern, erasePattern] using hk⟩
  | @insert i s hi ih =>
    have hki : k i = 2 := hs i (Finset.mem_insert_self i s)
    have hrest : ∀ j ∈ s, Function.update k i 0 j = 2 := by
      intro j hj
      have hji : j ≠ i := by intro he; subst j; exact hi hj
      simpa [Function.update_of_ne hji] using hs j (Finset.mem_insert_of_mem hj)
    have he : erasePattern s (Function.update k i 0) = erasePattern (insert i s) k := by
      funext j
      by_cases hji : j = i
      · subst j; simp [erasePattern]
      · simp [erasePattern, Function.update_of_ne hji, hji]
    rcases patterned_YZ_has_nonzero_slice A k hk hA i hki with hy | hz
    · obtain ⟨B, ⟨r⟩, hB, hBH, hBk⟩ := ih (wireSlice i 2 A)
        (Function.update k i 0) (wireSlice_hasWirePattern i 2 A k hk) hy
        (wireSlice_hermitian i 2 A hH) hrest
      exact ⟨B, ⟨.y i A r⟩, hB, hBH, he ▸ hBk⟩
    · obtain ⟨B, ⟨r⟩, hB, hBH, hBk⟩ := ih (wireSlice i 3 A)
        (Function.update k i 0) (wireSlice_hasWirePattern i 3 A k hk) hz
        (wireSlice_hermitian i 3 A hH) hrest
      exact ⟨B, ⟨.z i A r⟩, hB, hBH, he ▸ hBk⟩

end
end AdditiveDichotomyRebuild.HomogeneousPowerActivation
