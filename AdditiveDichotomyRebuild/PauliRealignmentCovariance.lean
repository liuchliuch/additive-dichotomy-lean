import AdditiveDichotomyRebuild.TwoReplicaChannelCovariance
import AdditiveDichotomyRebuild.PauliSamplingCoordinates

/-!
# Linear Pauli realignment from the native equations

The matrix of the linear contraction X ↦ Tr₂(P (I ⊗ X)) in the
orthonormal Hermitian Pauli basis is the manuscript's realignment M.
The conjugation channel, a different map, depends quadratically on P.
The result includes width zero.
-/

namespace AdditiveDichotomyRebuild.PauliRealignmentCovariance

open GateSemantics TensorFrameReflection ReplicaTensorEquations
open SingularTensorProjectors TwoReplicaUnitaryRigidity TwoReplicaChannelCovariance
open PauliSamplingCoordinates
open scoped BigOperators Matrix

noncomputable section

/-! ## Literal trace contraction and its transpose -/

def contraction {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (P : Matrix (α × β) (α × β) ℂ) :
    Matrix β β ℂ →ₗ[ℂ] Matrix α α ℂ where
  toFun X := partialTrace (P * ReplicaTensorEquations.pairTensor 1 X)
  map_add' X Y := by
    have he : ReplicaTensorEquations.pairTensor (1 : Matrix α α ℂ) (X + Y) =
        ReplicaTensorEquations.pairTensor 1 X + ReplicaTensorEquations.pairTensor 1 Y := by
      ext i j; exact mul_add _ _ _
    simp only [he, mul_add, partialTrace_add]
  map_smul' c X := by
    have he : ReplicaTensorEquations.pairTensor (1 : Matrix α α ℂ) (c • X) =
        c • ReplicaTensorEquations.pairTensor 1 X := by
      ext i j; simp [ReplicaTensorEquations.pairTensor]; ring
    simp only [he, mul_smul_comm, partialTrace_smul, RingHom.id_apply]

theorem contraction_apply {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (P : Matrix (α × β) (α × β) ℂ) (X : Matrix β β ℂ) (i j : α) :
    contraction P X i j = ∑ b, ∑ c, P (i,b) (j,c) * X c b := by
  classical
  change partialTrace (P * ReplicaTensorEquations.pairTensor 1 X) i j = _
  simp only [partialTrace, Matrix.mul_apply,
    ReplicaTensorEquations.pairTensor, Fintype.sum_prod_type, Matrix.one_apply,
    ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Fintype.sum_ite_eq', Fintype.sum_ite_eq]

@[simp] theorem contraction_sub {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] (P Q : Matrix (α × β) (α × β) ℂ) :
    contraction (P - Q) = contraction P - contraction Q := by
  ext X i j
  simp [contraction, sub_mul]

@[simp] theorem contraction_add {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] (P Q : Matrix (α × β) (α × β) ℂ) :
    contraction (P + Q) = contraction P + contraction Q := by
  ext X i j
  simp [contraction, add_mul]

@[simp] theorem contraction_smul {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] (c : ℂ) (P : Matrix (α × β) (α × β) ℂ) :
    contraction (c • P) = c • contraction P := by
  ext X i j
  simp [contraction, smul_mul_assoc]

theorem contraction_pairTensor {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] (A : Matrix α α ℂ) (B X : Matrix β β ℂ) :
    contraction (ReplicaTensorEquations.pairTensor A B) X = Matrix.trace (B * X) • A := by
  change partialTrace (ReplicaTensorEquations.pairTensor A B *
    ReplicaTensorEquations.pairTensor 1 X) = _
  rw [← ReplicaTensorEquations.pairTensor_mul, mul_one, partialTrace_pairTensor]

@[simp] theorem contraction_one {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (X : Matrix β β ℂ) :
    contraction (1 : Matrix (α × β) (α × β) ℂ) X = Matrix.trace X • 1 := by
  rw [← pairTensor_one_general, contraction_pairTensor, one_mul]

theorem contraction_trace_pair {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (P : Matrix (α × β) (α × β) ℂ)
    (A : Matrix α α ℂ) (B : Matrix β β ℂ) :
    Matrix.trace (A * contraction P B) =
      Matrix.trace (ReplicaTensorEquations.pairTensor A B * P) := by
  change Matrix.trace (A * partialTrace (P * ReplicaTensorEquations.pairTensor 1 B)) = _
  rw [← partialTrace_first_left, trace_partialTrace]
  calc
    Matrix.trace (ReplicaTensorEquations.pairTensor A 1 *
        (P * ReplicaTensorEquations.pairTensor 1 B)) =
        Matrix.trace (ReplicaTensorEquations.pairTensor 1 B *
          (ReplicaTensorEquations.pairTensor A 1 * P)) := by
      rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
    _ = Matrix.trace (ReplicaTensorEquations.pairTensor A B * P) := by
      rw [← Matrix.mul_assoc, ← ReplicaTensorEquations.pairTensor_mul, one_mul, mul_one]

theorem trace_swapMatrix {α β : Type*} [Fintype α] [Fintype β]
    (P : Matrix (α × β) (α × β) ℂ) : Matrix.trace (swapMatrix P) = Matrix.trace P := by
  simp only [Matrix.trace, Matrix.diag, Fintype.sum_prod_type, swapMatrix_apply]
  exact Finset.sum_comm

theorem contraction_swap_pairing {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (P : Matrix (α × β) (α × β) ℂ)
    (A : Matrix α α ℂ) (B : Matrix β β ℂ) :
    Matrix.trace (A * contraction P B) = Matrix.trace (B * contraction (swapMatrix P) A) := by
  rw [contraction_trace_pair, contraction_trace_pair,
    ← swapMatrix_pairTensor A B, ← swapMatrix_mul, trace_swapMatrix]

theorem contraction_hermitian {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {P : Matrix (α × β) (α × β) ℂ}
    (hP : P.conjTranspose = P) {X : Matrix β β ℂ} (hX : X.conjTranspose = X) :
    (contraction P X).conjTranspose = contraction P X := by
  change (partialTrace (P * ReplicaTensorEquations.pairTensor 1 X)).conjTranspose = _
  rw [← partialTrace_adjoint, Matrix.conjTranspose_mul,
    pairTensor_adjoint_general, Matrix.conjTranspose_one, hP, hX,
    partialTrace_second_cyclic]
  rfl

/-! ## Tensorization and the native linear covariance -/

def realignment (P : PairMatrix) : UnaryMatrix →ₗ[ℂ] UnaryMatrix := contraction P

def wideRealignment (P : PairMatrix) (n : ℕ) : QubitMatrix n →ₗ[ℂ] QubitMatrix n :=
  contraction (replicaHomogeneous P n)

theorem replicaTensor_secondLift {n : ℕ} (A : Fin n → UnaryMatrix) :
    replicaTensor (fun i => secondLift (A i)) =
      ReplicaTensorEquations.pairTensor (1 : QubitMatrix n) (tensor A) := by
  simpa only [secondLift, tensor_one] using replicaTensor_pairTensor
    (fun _ => (1 : UnaryMatrix)) A

theorem wideRealignment_tensor (P : PairMatrix) {n : ℕ} (A : Fin n → UnaryMatrix) :
    wideRealignment P n (tensor A) = tensor (fun i => realignment P (A i)) := by
  change partialTrace (replicaHomogeneous P n *
    ReplicaTensorEquations.pairTensor 1 (tensor A)) = _
  rw [← replicaTensor_secondLift, ← replicaTensor_constant P n,
    ← replicaTensor_mul, partialTrace_replicaTensor]
  rfl

theorem wideRealignment_eq_tensorPowerLinear (P : PairMatrix) (n : ℕ) :
    wideRealignment P n = tensorPowerLinear (realignment P) n := by
  apply linearMap_eq_of_tensor
  intro A
  rw [wideRealignment_tensor, tensorPowerLinear_tensor]

theorem secondEmbedding_conjugation {n : ℕ} {U : QubitMatrix n}
    (hU : IsUnitary U) (X : QubitMatrix n) :
    ReplicaTensorEquations.pairTensor 1 (U * X * U.conjTranspose) =
      ReplicaTensorEquations.pairTensor U U * ReplicaTensorEquations.pairTensor 1 X *
        (ReplicaTensorEquations.pairTensor U U).conjTranspose := by
  simp only [pairTensor_adjoint_general, ← ReplicaTensorEquations.pairTensor_mul,
    mul_one, hU.2]

theorem wideRealignment_covariant {n : ℕ} {P : PairMatrix} {U : QubitMatrix n}
    (hU : IsUnitary U)
    (hP : ReplicaTensorEquations.pairTensor U U * replicaHomogeneous P n =
      replicaHomogeneous P n * ReplicaTensorEquations.pairTensor U U)
    (X : QubitMatrix n) :
    wideRealignment P n (U * X * U.conjTranspose) =
      U * wideRealignment P n X * U.conjTranspose := by
  change partialTrace (replicaHomogeneous P n *
    ReplicaTensorEquations.pairTensor 1 (U * X * U.conjTranspose)) = _
  rw [secondEmbedding_conjugation hU]
  have he : replicaHomogeneous P n * (ReplicaTensorEquations.pairTensor U U *
      ReplicaTensorEquations.pairTensor 1 X *
      (ReplicaTensorEquations.pairTensor U U).conjTranspose) =
      ReplicaTensorEquations.pairTensor U U *
        (replicaHomogeneous P n * ReplicaTensorEquations.pairTensor 1 X) *
        (ReplicaTensorEquations.pairTensor U U).conjTranspose := by
    calc
      _ = (replicaHomogeneous P n * ReplicaTensorEquations.pairTensor U U) *
          ReplicaTensorEquations.pairTensor 1 X *
          (ReplicaTensorEquations.pairTensor U U).conjTranspose := by noncomm_ring
      _ = _ := by rw [← hP]; noncomm_ring
  rw [he, partialTrace_conjugation U hU]
  rfl

/-- Linear realignment covariance follows from the existing native equations. -/
theorem native_realignment_covariance {G : GateLibrary} {P : PairMatrix}
    (hP : NativeTensorEquations G 2 (encodePairMatrix P))
    (g : Fin G.size) (X : QubitMatrix (G.arity g)) :
    tensorPowerLinear (realignment P) (G.arity g)
      (G.matrix g * X * (G.matrix g).conjTranspose) =
      G.matrix g * tensorPowerLinear (realignment P) (G.arity g) X *
        (G.matrix g).conjTranspose := by
  rw [← wideRealignment_eq_tensorPowerLinear]
  exact wideRealignment_covariant (G.unitary g)
    ((nativeTensorEquations_pair_iff G P).mp hP g) X

/-- For Hermitian P, this is M(P)ᵀ M(P) in the real Pauli coordinates. -/
def realignmentGram (P : PairMatrix) : UnaryMatrix →ₗ[ℂ] UnaryMatrix :=
  (realignment (swapMatrix P)).comp (realignment P)

theorem native_realignmentGram_covariance {G : GateLibrary} {P : PairMatrix}
    (hP : NativeTensorEquations G 2 (encodePairMatrix P))
    (g : Fin G.size) (X : QubitMatrix (G.arity g)) :
    tensorPowerLinear (realignmentGram P) (G.arity g)
      (G.matrix g * X * (G.matrix g).conjTranspose) =
      G.matrix g * tensorPowerLinear (realignmentGram P) (G.arity g) X *
        (G.matrix g).conjTranspose := by
  simp only [realignmentGram, tensorPowerLinear_comp, LinearMap.comp_apply]
  rw [native_realignment_covariance hP,
    native_realignment_covariance (nativeTensorEquations_swap hP)]

theorem tensorPowerLinear_smul (c : ℂ) (f : UnaryMatrix →ₗ[ℂ] UnaryMatrix) (n : ℕ) :
    tensorPowerLinear (c • f) n = c ^ n • tensorPowerLinear f n := by
  apply linearMap_eq_of_tensor
  intro A
  simp only [tensorPowerLinear_tensor, LinearMap.smul_apply, tensor_constant_smul]

theorem native_scaled_realignmentGram_covariance {G : GateLibrary} {P : PairMatrix}
    (hP : NativeTensorEquations G 2 (encodePairMatrix P)) (c : ℂ)
    (g : Fin G.size) (X : QubitMatrix (G.arity g)) :
    tensorPowerLinear (c • realignmentGram P) (G.arity g)
      (G.matrix g * X * (G.matrix g).conjTranspose) =
      G.matrix g * tensorPowerLinear (c • realignmentGram P) (G.arity g) X *
        (G.matrix g).conjTranspose := by
  simp only [tensorPowerLinear_smul, LinearMap.smul_apply,
    native_realignmentGram_covariance hP, mul_smul_comm, smul_mul_assoc]

/-! ## Its actual Pauli matrix and actual orthogonal native adjoint matrix -/

def pauliLinearMatrix {n : ℕ} (f : QubitMatrix n →ₗ[ℂ] QubitMatrix n) :
    Matrix (Label n) (Label n) ℂ := fun p q => coefficient (f (basisMatrix q)) p

theorem pauliLinearMatrix_comp {n : ℕ}
    (f g : QubitMatrix n →ₗ[ℂ] QubitMatrix n) :
    pauliLinearMatrix (f.comp g) = pauliLinearMatrix f * pauliLinearMatrix g := by
  ext p q
  change coefficient (f (g (basisMatrix q))) p = _
  conv_lhs => rw [pauli_complete (g (basisMatrix q))]
  simp only [map_sum, map_smul, coefficient, Finset.mul_sum, mul_smul_comm,
    Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, Matrix.mul_apply,
    pauliLinearMatrix]
  apply Finset.sum_congr rfl
  intro r hr
  ring

@[simp] theorem pauliLinearMatrix_id (n : ℕ) :
    pauliLinearMatrix (LinearMap.id : QubitMatrix n →ₗ[ℂ] QubitMatrix n) = 1 := by
  ext p q
  simp [pauliLinearMatrix, coefficient, basisMatrix_trace_orthogonal, Matrix.one_apply]

def complexConjugation {n : ℕ} (U : QubitMatrix n) : QubitMatrix n →ₗ[ℂ] QubitMatrix n where
  toFun X := U * X * U.conjTranspose
  map_add' X Y := by simp [mul_add, add_mul]
  map_smul' c X := by simp [mul_smul_comm, smul_mul_assoc]

def adjointPauliMatrix {n : ℕ} (U : QubitMatrix n) : Matrix (Label n) (Label n) ℂ :=
  pauliLinearMatrix (complexConjugation U)

theorem adjointPauliMatrix_real {n : ℕ} (U : QubitMatrix n) (p q : Label n) :
    star (adjointPauliMatrix U p q) = adjointPauliMatrix U p q := by
  apply coefficient_star
  change (U * basisMatrix q * U.conjTranspose).conjTranspose = U * basisMatrix q * U.conjTranspose
  simp only [Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, basisMatrix_hermitian, Matrix.mul_assoc]

theorem adjointPauliMatrix_transpose {n : ℕ} (U : QubitMatrix n) :
    (adjointPauliMatrix U).transpose = adjointPauliMatrix U.conjTranspose := by
  ext p q
  change Matrix.trace (basisMatrix q * (U * basisMatrix p * U.conjTranspose)) =
    Matrix.trace (basisMatrix p * (U.conjTranspose * basisMatrix q * U.conjTranspose.conjTranspose))
  rw [Matrix.conjTranspose_conjTranspose]
  calc
    _ = Matrix.trace ((basisMatrix q * U) * (basisMatrix p * U.conjTranspose)) := by
      congr 1; noncomm_ring
    _ = Matrix.trace ((basisMatrix p * U.conjTranspose) * (basisMatrix q * U)) :=
      Matrix.trace_mul_comm _ _
    _ = _ := by congr 1; noncomm_ring

theorem adjointPauliMatrix_orthogonal {n : ℕ} {U : QubitMatrix n} (hU : IsUnitary U) :
    (adjointPauliMatrix U).transpose * adjointPauliMatrix U = 1 ∧
      adjointPauliMatrix U * (adjointPauliMatrix U).transpose = 1 := by
  rw [adjointPauliMatrix_transpose]
  have hleft : (complexConjugation U.conjTranspose).comp (complexConjugation U) =
      LinearMap.id := by
    apply LinearMap.ext
    intro X
    change U.conjTranspose * (U * X * U.conjTranspose) * U.conjTranspose.conjTranspose = X
    rw [Matrix.conjTranspose_conjTranspose]
    calc
      _ = (U.conjTranspose * U) * X * (U.conjTranspose * U) := by noncomm_ring
      _ = X := by rw [hU.1]; simp
  have hright : (complexConjugation U).comp (complexConjugation U.conjTranspose) =
      LinearMap.id := by
    apply LinearMap.ext
    intro X
    change U * (U.conjTranspose * X * U.conjTranspose.conjTranspose) * U.conjTranspose = X
    rw [Matrix.conjTranspose_conjTranspose]
    calc
      _ = (U * U.conjTranspose) * X * (U * U.conjTranspose) := by noncomm_ring
      _ = X := by rw [hU.2]; simp
  constructor
  · rw [adjointPauliMatrix, adjointPauliMatrix, ← pauliLinearMatrix_comp,
      hleft, pauliLinearMatrix_id]
  · rw [adjointPauliMatrix, adjointPauliMatrix, ← pauliLinearMatrix_comp,
      hright, pauliLinearMatrix_id]

def pauliRealignment (P : PairMatrix) : Matrix (Fin 4) (Fin 4) ℂ :=
  fun a b => Matrix.trace (unaryBasis a * realignment P (unaryBasis b))

theorem pauliRealignment_formula (P : PairMatrix) (a b : Fin 4) :
    pauliRealignment P a b = 2 * pairCoefficient P a b := by
  rw [pauliRealignment, realignment, contraction_trace_pair]
  have hs : ReplicaTensorEquations.pairTensor (unaryBasis a) (unaryBasis b) =
      (1 / 2 : ℂ) • pairPauli a b := by
    ext i j
    simp only [unaryBasis, ReplicaTensorEquations.pairTensor, pairPauli,
      TwoReplicaUnitaryRigidity.pairTensor, Matrix.smul_apply, smul_eq_mul]
    have hroot : rootTwo⁻¹ * rootTwo⁻¹ = (1 / 2 : ℂ) := by
      calc
        rootTwo⁻¹ * rootTwo⁻¹ = (rootTwo ^ 2)⁻¹ := by rw [pow_two, mul_inv_rev]
        _ = (1 / 2 : ℂ) := by rw [rootTwo_sq]; norm_num
    calc
      _ = (rootTwo⁻¹ * rootTwo⁻¹) * (unaryPauli a i.1 j.1 * unaryPauli b i.2 j.2) := by ring
      _ = _ := by rw [hroot]
  rw [hs, smul_mul_assoc, Matrix.trace_smul]
  simp only [pairCoefficient, smul_eq_mul]
  ring

theorem pauliRealignment_real {P : PairMatrix} (hP : P.conjTranspose = P)
    (a b : Fin 4) : star (pauliRealignment P a b) = pauliRealignment P a b := by
  rw [pauliRealignment_formula, ← pairCoefficient_real hP]
  simp

theorem pauliRealignment_swap (P : PairMatrix) :
    pauliRealignment (swapMatrix P) = (pauliRealignment P).transpose := by
  ext a b
  exact (contraction_swap_pairing P (unaryBasis b) (unaryBasis a)).symm

theorem pauliLinearMatrix_wideRealignment (P : PairMatrix) (n : ℕ) (p q : Label n) :
    pauliLinearMatrix (wideRealignment P n) p q =
      ∏ i, pauliRealignment P (p i) (q i) := by
  change Matrix.trace (tensor (fun i => unaryBasis (p i)) *
    wideRealignment P n (tensor (fun i => unaryBasis (q i)))) = _
  rw [wideRealignment_tensor, tensor_trace_mul]
  rfl

theorem pauliLinearMatrix_wide_swap (P : PairMatrix) (n : ℕ) :
    pauliLinearMatrix (wideRealignment (swapMatrix P) n) =
      (pauliLinearMatrix (wideRealignment P n)).transpose := by
  ext p q
  simp only [Matrix.transpose_apply, pauliLinearMatrix_wideRealignment]
  apply Finset.prod_congr rfl
  intro i hi
  exact congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => M (p i) (q i))
    (pauliRealignment_swap P)

theorem pauliLinearMatrix_wide_real {P : PairMatrix} (hP : P.conjTranspose = P)
    (n : ℕ) (p q : Label n) :
    star (pauliLinearMatrix (wideRealignment P n) p q) =
      pauliLinearMatrix (wideRealignment P n) p q := by
  simp only [pauliLinearMatrix_wideRealignment, star_prod, pauliRealignment_real hP]

/-- The map used in both exclusions really has the source Gram matrix.
For Hermitian P the preceding reality theorem identifies transpose with
conjugate transpose; it is not the Gram of the conjugation channel. -/
theorem pauliLinearMatrix_realignmentGram (P : PairMatrix) (n : ℕ) :
    pauliLinearMatrix (tensorPowerLinear (realignmentGram P) n) =
      (pauliLinearMatrix (wideRealignment P n)).transpose *
        pauliLinearMatrix (wideRealignment P n) := by
  rw [realignmentGram, tensorPowerLinear_comp, pauliLinearMatrix_comp,
    ← wideRealignment_eq_tensorPowerLinear, ← wideRealignment_eq_tensorPowerLinear,
    pauliLinearMatrix_wide_swap]

/-- The source R M^⊗r Rᵀ = M^⊗r, with all three matrices constructed.
Reality and orthogonality of R were proved above, rather than assumed. -/
theorem native_pauli_realignment_equation {G : GateLibrary} {P : PairMatrix}
    (hP : NativeTensorEquations G 2 (encodePairMatrix P)) (g : Fin G.size) :
    adjointPauliMatrix (G.matrix g) * pauliLinearMatrix (wideRealignment P (G.arity g)) *
      (adjointPauliMatrix (G.matrix g)).transpose =
        pauliLinearMatrix (wideRealignment P (G.arity g)) := by
  have hc : (wideRealignment P (G.arity g)).comp (complexConjugation (G.matrix g)) =
      (complexConjugation (G.matrix g)).comp (wideRealignment P (G.arity g)) := by
    apply LinearMap.ext
    intro X
    exact wideRealignment_covariant (G.unitary g)
      ((nativeTensorEquations_pair_iff G P).mp hP g) X
  have hm := congrArg pauliLinearMatrix hc
  simp only [pauliLinearMatrix_comp] at hm
  change pauliLinearMatrix (wideRealignment P (G.arity g)) * adjointPauliMatrix (G.matrix g) =
    adjointPauliMatrix (G.matrix g) * pauliLinearMatrix (wideRealignment P (G.arity g)) at hm
  rw [← hm, Matrix.mul_assoc, (adjointPauliMatrix_orthogonal (G.unitary g)).2, mul_one]

/-- The first consequence of `tensor:realignment`: the actual native
adjoint matrix commutes with the tensor power of the realignment matrix. -/
theorem native_pauli_realignment_commutes {G : GateLibrary} {P : PairMatrix}
    (hP : NativeTensorEquations G 2 (encodePairMatrix P)) (g : Fin G.size) :
    adjointPauliMatrix (G.matrix g) *
        pauliLinearMatrix (wideRealignment P (G.arity g)) =
      pauliLinearMatrix (wideRealignment P (G.arity g)) *
        adjointPauliMatrix (G.matrix g) := by
  have h := congrArg (fun M => M * adjointPauliMatrix (G.matrix g))
    (native_pauli_realignment_equation hP g)
  simpa only [Matrix.mul_assoc,
    (adjointPauliMatrix_orthogonal (G.unitary g)).1, mul_one] using h

/-- Swapping the two replicas gives commutation with the actual transpose;
this does not require a separately assumed transpose-invariance premise. -/
theorem native_pauli_realignment_transpose_commutes {G : GateLibrary} {P : PairMatrix}
    (hP : NativeTensorEquations G 2 (encodePairMatrix P)) (g : Fin G.size) :
    adjointPauliMatrix (G.matrix g) *
        (pauliLinearMatrix (wideRealignment P (G.arity g))).transpose =
      (pauliLinearMatrix (wideRealignment P (G.arity g))).transpose *
        adjointPauliMatrix (G.matrix g) := by
  simpa only [pauliLinearMatrix_wide_swap] using
    native_pauli_realignment_commutes (nativeTensorEquations_swap hP) g

/-- The two commutation relations give commutation with the actual Gram
matrix used in both residual projector exclusions. -/
theorem native_pauli_realignmentGram_commutes {G : GateLibrary} {P : PairMatrix}
    (hP : NativeTensorEquations G 2 (encodePairMatrix P)) (g : Fin G.size) :
    adjointPauliMatrix (G.matrix g) *
        pauliLinearMatrix (tensorPowerLinear (realignmentGram P) (G.arity g)) =
      pauliLinearMatrix (tensorPowerLinear (realignmentGram P) (G.arity g)) *
        adjointPauliMatrix (G.matrix g) := by
  rw [pauliLinearMatrix_realignmentGram, ← Matrix.mul_assoc,
    native_pauli_realignment_transpose_commutes hP g, Matrix.mul_assoc,
    native_pauli_realignment_commutes hP g, ← Matrix.mul_assoc]

/-- For Hermitian projectors the real coordinate matrix makes transpose
and conjugate transpose identical, as used in the manuscript. -/
theorem pauliLinearMatrix_wide_conjTranspose {P : PairMatrix}
    (hP : P.conjTranspose = P) (n : ℕ) :
    (pauliLinearMatrix (wideRealignment P n)).conjTranspose =
      (pauliLinearMatrix (wideRealignment P n)).transpose := by
  ext p q
  exact pauliLinearMatrix_wide_real hP n q p

theorem native_pauli_realignment_adjoint_commutes {G : GateLibrary} {P : PairMatrix}
    (hH : P.conjTranspose = P)
    (hP : NativeTensorEquations G 2 (encodePairMatrix P)) (g : Fin G.size) :
    adjointPauliMatrix (G.matrix g) *
        (pauliLinearMatrix (wideRealignment P (G.arity g))).conjTranspose =
      (pauliLinearMatrix (wideRealignment P (G.arity g))).conjTranspose *
        adjointPauliMatrix (G.matrix g) := by
  rw [pauliLinearMatrix_wide_conjTranspose hH]
  exact native_pauli_realignment_transpose_commutes hP g

end
end AdditiveDichotomyRebuild.PauliRealignmentCovariance
