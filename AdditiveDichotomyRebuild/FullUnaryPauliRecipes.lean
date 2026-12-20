import AdditiveDichotomyRebuild.SeededControlCalculus
import AdditiveDichotomyRebuild.HomogeneousPowerActivationComponentProjection

/-! Finite character projections implemented by actual full unary recipes. -/
namespace AdditiveDichotomyRebuild.FullUnaryPauliRecipes

open GateSemantics GlobalCommonDiagonal OneSitePauliAlgebra
open PauliSamplingCoordinates PortTensorFactorization HomogeneousPowerActivation
open scoped BigOperators
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

def HasFullUnaryRecipe (G : GateLibrary) {s : ℕ} (S : QubitMatrix s) : Prop :=
  ∀ A : QubitMatrix 1, A.conjTranspose = A → Nonempty (SeededControlRecipe G S A)

variable {G : GateLibrary} {s n : ℕ} {S : QubitMatrix s}

def siteRecipe (hFull : HasFullUnaryRecipe G S) (i : Fin n)
    (P : GateSemantics.UnaryMatrix) (hP : P.conjTranspose = P) :
    SeededControlRecipe G S (siteOperator i P) :=
  ((hFull (unaryQubitMatrix P) (by
    exact congrArg unaryQubitMatrix hP)).some.place (singlePort i)).cast
      (siteOperator_eq_place i P).symm

theorem nonempty_sum {α : Type*} (t : Finset α) (A : α → QubitMatrix n)
    (h : ∀ i ∈ t, Nonempty (SeededControlRecipe G S (A i))) :
    Nonempty (SeededControlRecipe G S (∑ i ∈ t, A i)) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
      have r := SeededControlRecipe.scale (G := G) (S := S) (0 : ℝ)
        (SeededControlRecipe.identity n)
      simpa using (show Nonempty (SeededControlRecipe G S ((0 : ℂ) • (1 : QubitMatrix n)))
        from ⟨r⟩)
  | @insert i t hi ih =>
      have ri := (h i (by simp)).some
      have rt := (ih (fun j hj => h j (by simp [hj]))).some
      simpa only [Finset.sum_insert hi] using
        (show Nonempty (SeededControlRecipe G S (A i + ∑ j ∈ t, A j)) from ⟨ri.add rt⟩)

def pauliSign (a b : Fin 4) : ℝ := if a = 0 ∨ b = 0 ∨ a = b then 1 else -1

theorem unaryPauli_conjugate (a b : Fin 4) :
    unaryPauli b * unaryPauli a * unaryPauli b = (pauliSign a b : ℂ) • unaryPauli a := by
  ext y x
  fin_cases a <;> fin_cases b <;> fin_cases y <;> fin_cases x <;>
    simp [pauliSign, unaryPauli, pauliX, pauliY, pauliZ, Matrix.mul_apply,
      Fin.sum_univ_succ, Matrix.one_apply]

theorem pauliSign_orthogonal (a c : Fin 4) :
    (1 / 4 : ℂ) * ∑ b : Fin 4, (pauliSign a b : ℂ) * (pauliSign c b : ℂ) =
      if a = c then 1 else 0 := by
  fin_cases a <;> fin_cases c <;> norm_num [Fin.sum_univ_succ, pauliSign]

def localConjugate (i : Fin n) (b : Fin 4) (A : QubitMatrix n) : QubitMatrix n :=
  siteOperator i (unaryPauli b) * A * siteOperator i (unaryPauli b)

theorem localConjugate_pauli (i : Fin n) (b : Fin 4) (p : Label n) :
    localConjugate i b (pauli p) = (pauliSign (p i) b : ℂ) • pauli p := by
  classical
  change tensor (siteFactors i (unaryPauli b)) * tensor (fun j => unaryPauli (p j)) *
    tensor (siteFactors i (unaryPauli b)) = _
  rw [← tensor_mul, ← tensor_mul]
  ext y x
  simp only [tensor, Matrix.smul_apply, smul_eq_mul]
  calc
    _ = ∏ j : Fin n,
        (if j = i then (pauliSign (p i) b : ℂ) else 1) *
          unaryPauli (p j) (y j) (x j) := by
      apply Finset.prod_congr rfl
      intro j _
      by_cases h : j = i
      · subst j
        simp [siteFactors, unaryPauli_conjugate]
      · simp [siteFactors, h]
    _ = _ := by rw [Finset.prod_mul_distrib]; simp [pauli, tensor]

def localProjection (i : Fin n) (a : Fin 4) : QubitMatrix n →ₗ[ℂ] QubitMatrix n where
  toFun A := (1 / 4 : ℂ) • ∑ b : Fin 4, (pauliSign a b : ℂ) • localConjugate i b A
  map_add' A B := by
    simp only [localConjugate, mul_add, add_mul, smul_add, Finset.sum_add_distrib]
  map_smul' c A := by
    ext y x
    simp only [localConjugate, mul_smul_comm, smul_mul_assoc, RingHom.id_apply,
      Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    ring

theorem localProjection_pauli (i : Fin n) (a : Fin 4) (p : Label n) :
    localProjection i a (pauli p) = if p i = a then pauli p else 0 := by
  change (1 / 4 : ℂ) • ∑ b : Fin 4, (pauliSign a b : ℂ) • localConjugate i b (pauli p) = _
  simp only [localConjugate_pauli, smul_smul, ← Finset.sum_smul]
  rw [pauliSign_orthogonal]
  by_cases h : p i = a <;> simp [h, Ne.symm]

theorem localProjection_basisMatrix (i : Fin n) (a : Fin 4) (p : Label n) :
    localProjection i a (basisMatrix p) = if p i = a then basisMatrix p else 0 := by
  rw [basisMatrix_eq_scale_pauli, map_smul, localProjection_pauli]
  split_ifs <;> simp

theorem localProjection_expansion (i : Fin n) (a : Fin 4) (A : QubitMatrix n) :
    localProjection i a A = ∑ p : Label n,
      (if p i = a then coefficient A p else 0) • basisMatrix p := by
  conv_lhs => rw [pauli_complete A]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [map_smul, localProjection_basisMatrix]
  split_ifs <;> simp

theorem coefficient_localProjection (i : Fin n) (a : Fin 4) (A : QubitMatrix n)
    (p : Label n) : coefficient (localProjection i a A) p =
      if p i = a then coefficient A p else 0 := by
  rw [localProjection_expansion, coefficient_pauli_expansion]

def localProjectionRecipe (hFull : HasFullUnaryRecipe G S) (i : Fin n) (a : Fin 4)
    {A : QubitMatrix n} (rA : SeededControlRecipe G S A) :
    SeededControlRecipe G S (localProjection i a A) := by
  have hr (b : Fin 4) : SeededControlRecipe G S (localConjugate i b A) := by
    apply SeededControlRecipe.involutionConjugate
      (siteRecipe hFull i (unaryPauli b) (unaryPauli_hermitian b)) rA
    change tensor (siteFactors i (unaryPauli b)) * tensor (siteFactors i (unaryPauli b)) = 1
    rw [← tensor_mul]
    have he : (fun j => siteFactors i (unaryPauli b) j * siteFactors i (unaryPauli b) j) =
        fun _ : Fin n => (1 : GateSemantics.UnaryMatrix) := by
      funext j
      by_cases h : j = i <;> simp [siteFactors, h]
    rw [he, tensor_one]
  convert SeededControlRecipe.scale (1 / 4)
    (nonempty_sum Finset.univ
      (fun b : Fin 4 => (pauliSign a b : ℂ) • localConjugate i b A)
      (fun b _ => ⟨SeededControlRecipe.scale (pauliSign a b) (hr b)⟩)).some using 1
  norm_num [localProjection]

def projectWires (is : List (Fin n)) (p : Label n) (A : QubitMatrix n) : QubitMatrix n :=
  is.foldr (fun i B => localProjection i (p i) B) A

theorem coefficient_projectWires (is : List (Fin n)) (p : Label n)
    (A : QubitMatrix n) (q : Label n) :
    coefficient (projectWires is p A) q =
      if ∀ i ∈ is, q i = p i then coefficient A q else 0 := by
  classical
  induction is with
  | nil => simp [projectWires]
  | cons i is ih =>
      change coefficient (localProjection i (p i) (projectWires is p A)) q = _
      rw [coefficient_localProjection, ih]
      by_cases hi : q i = p i <;> simp [hi]

def projectWiresRecipe (hFull : HasFullUnaryRecipe G S) (is : List (Fin n))
    (p : Label n) {A : QubitMatrix n} (rA : SeededControlRecipe G S A) :
    SeededControlRecipe G S (projectWires is p A) := by
  induction is with
  | nil => exact rA
  | cons i is ih => exact localProjectionRecipe hFull i (p i) ih

theorem projectAll_eq_coefficient (p : Label n) (A : QubitMatrix n) :
    projectWires (List.ofFn (fun i : Fin n => i)) p A = coefficient A p • basisMatrix p := by
  classical
  rw [pauli_complete (projectWires _ p A)]
  simp only [coefficient_projectWires, List.mem_ofFn, exists_eq, forall_const,
    ← funext_iff]
  simp

/-- The actual finite character projection isolates every nonzero Pauli
coefficient; its real normalization yields the literal Pauli word. -/
def pauliRecipe (hFull : HasFullUnaryRecipe G S) {A : QubitMatrix n}
    (hA : A.conjTranspose = A) (rA : SeededControlRecipe G S A)
    (p : Label n) (hp : coefficient A p ≠ 0) : SeededControlRecipe G S (pauli p) := by
  let c : ℝ := realCoefficient A p * (Real.sqrt 2)⁻¹ ^ n
  have hc : (c : ℂ) = coefficient A p * (rootTwo⁻¹) ^ n := by
    simp only [c, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_inv,
      realCoefficient_cast A hA, rootTwo]
  have hcn : c ≠ 0 := by
    intro hz
    have hn : coefficient A p * (rootTwo⁻¹) ^ n ≠ 0 :=
      mul_ne_zero hp (pow_ne_zero _ (inv_ne_zero rootTwo_ne_zero))
    exact hn (by rw [← hc, hz]; simp)
  have hr : SeededControlRecipe G S ((c : ℂ) • pauli p) :=
    (projectWiresRecipe hFull (List.ofFn (fun i : Fin n => i)) p rA).cast
      (by rw [projectAll_eq_coefficient, basisMatrix_eq_scale_pauli, smul_smul, hc])
  exact (hr.scale c⁻¹).cast (by
    rw [smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hcn, Complex.ofReal_one, one_smul])

end
end AdditiveDichotomyRebuild.FullUnaryPauliRecipes
