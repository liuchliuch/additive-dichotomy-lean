import AdditiveDichotomyRebuild.SingularTensorProjectors
import AdditiveDichotomyRebuild.LocalAdjointRigidity

/-!
# The one-site range of a correlation tensor

A normalized partial trace defines a linear map whose range is spanned
by the one-site placements of the Pauli combinations corresponding to
the columns of the correlation matrix. If every doubled gate commutes
with the collective correlation tensor, each native gate preserves this
range under conjugation. For a nonzero correlation matrix, one-site
rigidity then gives product preservation or a common monomial frame.
-/

namespace AdditiveDichotomyRebuild.TwoReplicaCorrelationRange

open GateSemantics TensorMonomialReflection TensorFrameReflection
open ReplicaTensorEquations SingularTensorProjectors TwoReplicaUnitaryRigidity
open OneSitePauliAlgebra hiding UnaryMatrix
open PauliSamplingCoordinates
open GlobalCommonDiagonal AxisLineNormalization OneAxisNormalizerMonomial
open LocalAdjointProductRigidity
open scoped BigOperators Matrix

noncomputable section
set_option backward.isDefEq.respectTransparency false

/-! ## A real-linear, literal partial-trace flattening -/

theorem real_smul_matrix {α β : Type*} (c : ℝ) (X : Matrix α β ℂ) :
    c • X = (c : ℂ) • X := by
  ext i j
  change c • X i j = (c : ℂ) * X i j
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]

def hermitianPart {α : Type*} [Fintype α] (X : Matrix α α ℂ) : Matrix α α ℂ :=
  (1 / 2 : ℂ) • (X + X.conjTranspose)

@[simp] theorem hermitianPart_hermitian {α : Type*} [Fintype α]
    (X : Matrix α α ℂ) : (hermitianPart X).conjTranspose = hermitianPart X := by
  simp [hermitianPart, Matrix.conjTranspose_smul, add_comm]

@[simp] theorem hermitianPart_of_hermitian {α : Type*} [Fintype α]
    {X : Matrix α α ℂ} (hX : X.conjTranspose = X) : hermitianPart X = X := by
  rw [hermitianPart, hX, ← two_smul ℂ X, smul_smul]
  norm_num

@[simp] theorem hermitianPart_add {α : Type*} [Fintype α]
    (X Y : Matrix α α ℂ) : hermitianPart (X + Y) = hermitianPart X + hermitianPart Y := by
  simp only [hermitianPart, Matrix.conjTranspose_add, smul_add]
  abel

@[simp] theorem hermitianPart_real_smul {α : Type*} [Fintype α]
    (c : ℝ) (X : Matrix α α ℂ) : hermitianPart (c • X) = c • hermitianPart X := by
  simp only [real_smul_matrix, hermitianPart, Matrix.conjTranspose_smul,
    Complex.star_def, Complex.conj_ofReal, ← smul_add]
  exact smul_comm _ _ _

theorem hermitianPart_conjugation {α : Type*} [Fintype α]
    (U X : Matrix α α ℂ) :
    hermitianPart (U * X * U.conjTranspose) = U * hermitianPart X * U.conjTranspose := by
  simp only [hermitianPart, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, mul_add, add_mul, mul_smul_comm,
    smul_mul_assoc, smul_add, mul_assoc]

theorem partialTrace_sum {α β κ : Type*} [Fintype β] [Fintype κ]
    (X : κ → Matrix (α × β) (α × β) ℂ) :
    partialTrace (∑ k, X k) = ∑ k, partialTrace (X k) := by
  ext i j
  simp only [partialTrace, Matrix.sum_apply]
  exact Finset.sum_comm

theorem pairTensor_second_add {α β : Type*} [DecidableEq α]
    (X Y : Matrix β β ℂ) :
    ReplicaTensorEquations.pairTensor (1 : Matrix α α ℂ) (X + Y) =
      ReplicaTensorEquations.pairTensor 1 X + ReplicaTensorEquations.pairTensor 1 Y := by
  ext i j
  simp [ReplicaTensorEquations.pairTensor, mul_add]

theorem pairTensor_second_smul {α β : Type*} [DecidableEq α]
    (c : ℂ) (X : Matrix β β ℂ) :
    ReplicaTensorEquations.pairTensor (1 : Matrix α α ℂ) (c • X) =
      c • ReplicaTensorEquations.pairTensor 1 X := by
  ext i j
  simp [ReplicaTensorEquations.pairTensor, mul_left_comm]

/-- The Hermitian-part projection lets this real-linear map have the full
matrix space as domain without losing the real Hermitian range. -/
def flattenRight {α : Type*} [Fintype α] [DecidableEq α]
    (K : Matrix (α × α) (α × α) ℂ) : Matrix α α ℂ →ₗ[ℝ] Matrix α α ℂ where
  toFun X := partialTrace (K * ReplicaTensorEquations.pairTensor 1 (hermitianPart X))
  map_add' X Y := by
    simp only [hermitianPart_add, pairTensor_second_add, mul_add, partialTrace_add]
  map_smul' c X := by
    change partialTrace (K * ReplicaTensorEquations.pairTensor 1 (hermitianPart (c • X))) =
      c • partialTrace (K * ReplicaTensorEquations.pairTensor 1 (hermitianPart X))
    rw [hermitianPart_real_smul]
    simp only [real_smul_matrix, pairTensor_second_smul, mul_smul_comm, partialTrace_smul]

/-- Invariance of the actual tensor implies covariance of its actual
flattening, by cyclic partial trace, not an assumed operator-space action. -/
theorem flattenRight_covariance {α : Type*} [Fintype α] [DecidableEq α]
    {U : Matrix α α ℂ} (hU : IsUnitary U)
    {K : Matrix (α × α) (α × α) ℂ}
    (hK : ReplicaTensorEquations.pairTensor U U * K =
      K * ReplicaTensorEquations.pairTensor U U) (X : Matrix α α ℂ) :
    flattenRight K (U * X * U.conjTranspose) =
      U * flattenRight K X * U.conjTranspose := by
  have he : ReplicaTensorEquations.pairTensor (1 : Matrix α α ℂ)
      (hermitianPart (U * X * U.conjTranspose)) =
      ReplicaTensorEquations.pairTensor U U *
        ReplicaTensorEquations.pairTensor 1 (hermitianPart X) *
        (ReplicaTensorEquations.pairTensor U U).conjTranspose := by
    rw [hermitianPart_conjugation, pairTensor_adjoint_general,
      ← ReplicaTensorEquations.pairTensor_mul, ← ReplicaTensorEquations.pairTensor_mul]
    simp only [mul_one, hU.2]
  change partialTrace (K * _) = _
  rw [he]
  have halg : K * (ReplicaTensorEquations.pairTensor U U *
      ReplicaTensorEquations.pairTensor 1 (hermitianPart X) *
      (ReplicaTensorEquations.pairTensor U U).conjTranspose) =
    ReplicaTensorEquations.pairTensor U U *
      (K * ReplicaTensorEquations.pairTensor 1 (hermitianPart X)) *
      (ReplicaTensorEquations.pairTensor U U).conjTranspose := by
    calc
      _ = (K * ReplicaTensorEquations.pairTensor U U) *
          ReplicaTensorEquations.pairTensor 1 (hermitianPart X) *
          (ReplicaTensorEquations.pairTensor U U).conjTranspose := by noncomm_ring
      _ = _ := by rw [← hK]; simp only [mul_assoc]
  rw [halg, partialTrace_conjugation U hU]
  rfl

theorem trace_hermitian_product_real {α : Type*} [Fintype α]
    {A B : Matrix α α ℂ} (hA : A.conjTranspose = A) (hB : B.conjTranspose = B) :
    ((Matrix.trace (A * B)).re : ℂ) = Matrix.trace (A * B) := by
  have h := trace_mul_star_of_hermitian A B hA hB
  have hi := congrArg Complex.im h
  apply Complex.ext
  · rfl
  · simp only [Complex.star_def, Complex.conj_im] at hi
    change 0 = (Matrix.trace (A * B)).im
    linarith

/-! ## Literal single-site Pauli tensors and their orthogonal coordinates -/

def siteSigma {n : ℕ} (i : Fin n) (a : Fin 3) : QubitMatrix n := siteOperator i (sigma a)

def siteLabel {n : ℕ} (i : Fin n) (a : Fin 3) : Label n :=
  fun j => if j = i then a.succ else 0

theorem siteSigma_eq_pauli {n : ℕ} (i : Fin n) (a : Fin 3) :
    siteSigma i a = pauli (siteLabel i a) := by
  change tensor (fun j => if j = i then sigma a else 1) =
    tensor (fun j => unaryPauli (siteLabel i a j))
  congr 1
  funext j
  by_cases hj : j = i <;> simp [siteLabel, hj, sigma, unaryPauli]

theorem siteLabel_eq_iff {n : ℕ} (i j : Fin n) (a b : Fin 3) :
    siteLabel i a = siteLabel j b ↔ i = j ∧ a = b := by
  constructor
  · intro h
    have hij : i = j := by
      by_contra hn
      have hi := congrFun h i
      simp [siteLabel, hn] at hi
    subst j
    have ha := congrFun h i
    exact ⟨rfl, Fin.succ_injective 3 (by simpa [siteLabel] using ha)⟩
  · rintro ⟨rfl, rfl⟩
    rfl

theorem siteSigma_hermitian {n : ℕ} (i : Fin n) (a : Fin 3) :
    (siteSigma i a).conjTranspose = siteSigma i a := by
  rw [siteSigma_eq_pauli]
  exact pauli_hermitian _

theorem siteSigma_trace_orthogonal {n : ℕ} (i j : Fin n) (a b : Fin 3) :
    Matrix.trace (siteSigma i a * siteSigma j b) =
      if i = j ∧ a = b then (2 : ℂ) ^ n else 0 := by
  simp only [siteSigma_eq_pauli, pauli_trace_orthogonal, siteLabel_eq_iff]

/-! ## The actual correlation column space and global correlation tensor -/

def correlationColumn (C : CorrelationMatrix) (b : Fin 3) : UnaryMatrix :=
  ∑ a, (C a b : ℂ) • sigma a

def correlationRange (C : CorrelationMatrix) : Submodule ℝ UnaryMatrix :=
  Submodule.span ℝ (Set.range (correlationColumn C))

/-- Literal multiplication by the real correlation matrix, followed by
reconstruction in the unnormalized traceless Pauli basis. -/
def correlationMap (C : CorrelationMatrix) : (Fin 3 → ℝ) →ₗ[ℝ] UnaryMatrix where
  toFun v := ∑ b, v b • correlationColumn C b
  map_add' v w := by simp [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c v := by simp [Finset.smul_sum, smul_smul]

theorem correlationMap_coordinates (C : CorrelationMatrix) (v : Fin 3 → ℝ) :
    correlationMap C v = coordinatesAxis (C.mulVec v) := by
  ext y x
  fin_cases y <;> fin_cases x <;> apply Complex.ext <;>
    simp [correlationMap, correlationColumn, coordinatesAxis,
      Matrix.mulVec, dotProduct, sigma, unaryPauli, axis, matrix,
      pauliX, pauliY, pauliZ, Fin.sum_univ_succ, Complex.mul_re, Complex.mul_im]
    <;> ring

/-- Thus column span is the image of the actual real matrix C, in actual
Hermitian Pauli coordinates, not an abstract nonzero subspace witness. -/
theorem correlationRange_eq_range_map (C : CorrelationMatrix) :
    correlationRange C = LinearMap.range (correlationMap C) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨b, rfl⟩
    refine ⟨Pi.single b 1, ?_⟩
    simp [correlationMap]
  · rintro _ ⟨v, rfl⟩
    change (∑ b, v b • correlationColumn C b) ∈ correlationRange C
    apply Submodule.sum_mem
    intro b hb
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, rfl⟩)

theorem correlationColumn_tracelessHermitian (C : CorrelationMatrix) (b : Fin 3) :
    correlationColumn C b ∈ tracelessHermitian := by
  unfold correlationColumn
  apply Submodule.sum_mem
  intro a ha
  rw [← real_smul_matrix]
  apply Submodule.smul_mem
  constructor
  · exact unaryPauli_hermitian _
  · fin_cases a <;> simp [sigma, unaryPauli, pauliX, pauliY, pauliZ,
      Matrix.trace, Fin.sum_univ_succ]

theorem correlationRange_tracelessHermitian (C : CorrelationMatrix) :
    correlationRange C ≤ tracelessHermitian := by
  apply Submodule.span_le.mpr
  rintro _ ⟨b, rfl⟩
  exact correlationColumn_tracelessHermitian C b

/-- This is the unnormalized local tensor sum c_ab sigma_a tensor sigma_b. -/
def correlationTensor (C : CorrelationMatrix) : PairMatrix :=
  ∑ b, TwoReplicaUnitaryRigidity.pairTensor (correlationColumn C b) (sigma b)

/-- Literal full-replica coordinates of the collective correlation tensor. -/
def collectiveCorrelation (C : CorrelationMatrix) (n : ℕ) :
    Matrix (Bits n × Bits n) (Bits n × Bits n) ℂ :=
  ∑ i : Fin n, ∑ b : Fin 3,
    ReplicaTensorEquations.pairTensor (siteOperator i (correlationColumn C b)) (siteSigma i b)

/-- The scale exactly cancels the norm squared 2^n of each placed Pauli. -/
def normalizedFlatten (C : CorrelationMatrix) (n : ℕ) :
    QubitMatrix n →ₗ[ℝ] QubitMatrix n :=
  (1 / (2 : ℝ) ^ n) • flattenRight (collectiveCorrelation C n)

theorem normalizedFlatten_formula (C : CorrelationMatrix) (n : ℕ) (X : QubitMatrix n) :
    normalizedFlatten C n X =
      ∑ i : Fin n, ∑ b : Fin 3,
        ((Matrix.trace (siteSigma i b * hermitianPart X)).re / (2 : ℝ) ^ n) •
          siteOperator i (correlationColumn C b) := by
  unfold normalizedFlatten flattenRight collectiveCorrelation
  simp only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk,
    Finset.sum_mul, partialTrace_sum,
    ← ReplicaTensorEquations.pairTensor_mul, mul_one, partialTrace_pairTensor,
    Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro b hb
  rw [← trace_hermitian_product_real (siteSigma_hermitian i b)
    (hermitianPart_hermitian X)]
  rw [← real_smul_matrix, smul_smul]
  simp only [Complex.ofReal_re]
  congr 1
  ring

theorem normalizedFlatten_siteSigma (C : CorrelationMatrix) {n : ℕ}
    (j : Fin n) (a : Fin 3) :
    normalizedFlatten C n (siteSigma j a) = siteOperator j (correlationColumn C a) := by
  rw [normalizedFlatten_formula, hermitianPart_of_hermitian (siteSigma_hermitian j a)]
  have hd : ((2 : ℂ) ^ n).re = (2 : ℝ) ^ n := by norm_cast
  simp only [siteSigma_trace_orthogonal]
  simp [ite_div, ite_smul, apply_ite, ite_and, hd,
    div_self (pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0))]

theorem normalizedFlatten_mem_siteSpace (C : CorrelationMatrix) (n : ℕ)
    (X : QubitMatrix n) : normalizedFlatten C n X ∈ siteSpace (correlationRange C) n := by
  rw [normalizedFlatten_formula]
  apply Submodule.sum_mem
  intro i hi
  apply Submodule.sum_mem
  intro b hb
  apply Submodule.smul_mem
  exact Submodule.subset_span ⟨i, correlationColumn C b,
    Submodule.subset_span ⟨b, rfl⟩, rfl⟩

/-- The literal flattening range is exactly the direct sum of placed
copies of the actual real column space. Width zero is included. -/
theorem range_normalizedFlatten (C : CorrelationMatrix) (n : ℕ) :
    LinearMap.range (normalizedFlatten C n) = siteSpace (correlationRange C) n := by
  apply le_antisymm
  · rintro _ ⟨X, rfl⟩
    exact normalizedFlatten_mem_siteSpace C n X
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, P, hP, rfl⟩
    change siteLinear i P ∈ LinearMap.range (normalizedFlatten C n)
    refine Submodule.span_induction (p := fun P _ =>
      siteLinear i P ∈ LinearMap.range (normalizedFlatten C n)) ?_ ?_ ?_ ?_ hP
    · rintro _ ⟨b, rfl⟩
      exact ⟨siteSigma i b, normalizedFlatten_siteSigma C i b⟩
    · simpa using (LinearMap.range (normalizedFlatten C n)).zero_mem
    · intro X Y hX hY hx hy
      simpa only [map_add] using (LinearMap.range (normalizedFlatten C n)).add_mem hx hy
    · intro c X hX hx
      simpa only [map_smul] using (LinearMap.range (normalizedFlatten C n)).smul_mem c hx

theorem collectiveCorrelation_range_normalizes {C : CorrelationMatrix} {n : ℕ}
    {U : QubitMatrix n} (hU : IsUnitary U)
    (hC : ReplicaTensorEquations.pairTensor U U * collectiveCorrelation C n =
      collectiveCorrelation C n * ReplicaTensorEquations.pairTensor U U) :
    (siteSpace (correlationRange C) n).map (conjugationLinear U) =
      siteSpace (correlationRange C) n := by
  rw [← range_normalizedFlatten]
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro _ ⟨Y, ⟨X, rfl⟩, rfl⟩
    refine ⟨U * X * U.conjTranspose, ?_⟩
    change (1 / (2 : ℝ) ^ n) • flattenRight (collectiveCorrelation C n)
      (U * X * U.conjTranspose) = U *
        ((1 / (2 : ℝ) ^ n) • flattenRight (collectiveCorrelation C n) X) * U.conjTranspose
    rw [flattenRight_covariance hU hC, real_smul_matrix, real_smul_matrix]
    simp only [smul_mul_assoc, mul_smul_comm]
  · let conjugationEquiv : QubitMatrix n ≃ₗ[ℝ] QubitMatrix n :=
      { toLinearMap := conjugationLinear U
        invFun := conjugationLinear U.conjTranspose
        left_inv := conjugation_inverse_left hU
        right_inv := conjugation_inverse_right hU }
    exact conjugationEquiv.finrank_map_eq _

theorem correlationRange_eq_bot_iff (C : CorrelationMatrix) :
    correlationRange C = ⊥ ↔ C = 0 := by
  constructor
  · intro h
    have hc (b : Fin 3) : correlationColumn C b = 0 := by
      have hm : correlationColumn C b ∈ correlationRange C := Submodule.subset_span ⟨b, rfl⟩
      simpa only [h, Submodule.mem_bot] using hm
    ext a b
    have he := congrArg (fun X => Matrix.trace (sigma a * X)) (hc b)
    simp only [correlationColumn, Finset.mul_sum, Matrix.trace_sum, mul_smul_comm,
      Matrix.trace_smul, sigma, unaryPauli_trace_orthogonal, Fin.succ_inj, smul_eq_mul] at he
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      mul_zero, Matrix.trace_zero] at he
    change C a b = 0
    exact_mod_cast (mul_eq_zero.mp he).resolve_right (by norm_num : (2 : ℂ) ≠ 0)
  · rintro rfl
    simp [correlationRange, correlationColumn]

/-- A nonzero genuinely two-replica correlation conservation law forces
one of the original library alternatives. No projective finiteness is used. -/
theorem nonzero_correlation_forces_monomial_or_product {G : GateLibrary}
    {C : CorrelationMatrix} (hC : C ≠ 0)
    (hc : ∀ g, ReplicaTensorEquations.pairTensor (G.matrix g) (G.matrix g) *
      collectiveCorrelation C (G.arity g) = collectiveCorrelation C (G.arity g) *
        ReplicaTensorEquations.pairTensor (G.matrix g) (G.matrix g)) :
    SatisfiesMonomialCondition G ∨ SatisfiesProductCondition G := by
  apply LocalAdjointRigidity.library_one_site_adjoint_rigidity G (correlationRange C)
  · exact mt (correlationRange_eq_bot_iff C).mp hC
  · intro P hP
    exact (correlationRange_tracelessHermitian C hP).1
  · intro P hP
    exact (correlationRange_tracelessHermitian C hP).2
  · intro g
    exact collectiveCorrelation_range_normalizes (G.unitary g) (hc g)

end
end AdditiveDichotomyRebuild.TwoReplicaCorrelationRange
