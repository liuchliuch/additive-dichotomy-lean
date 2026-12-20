import AdditiveDichotomyRebuild.SingularTensorProjectors

/-!
# Covariance of tensor powers of the two-replica channel

The normalized Pauli expansion defines tensor powers of unary linear
maps. Their action on pure tensors determines them uniquely and gives
the identity and composition laws. The channel obtained by tracing out
the second replica coincides with the tensor power of the unary channel.
The equations `NativeTensorEquations` then imply that conjugation by
each native gate commutes with the corresponding tensor powers of
the channel and its Gram operator.
-/

namespace AdditiveDichotomyRebuild.TwoReplicaChannelCovariance

open GateSemantics TensorMonomialReflection TensorFrameReflection
open ReplicaTensorEquations SingularTensorProjectors TwoReplicaUnitaryRigidity
open PauliSamplingCoordinates
open scoped BigOperators Matrix

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ## A genuine tensor-power construction for unary linear maps -/

theorem unaryBasis_complete (X : UnaryMatrix) :
    X = ∑ j : Fin 4, Matrix.trace (unaryBasis j * X) • unaryBasis j := by
  ext y x
  simp only [trace_mul_entries, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, Finset.sum_mul]
  symm
  calc
    (∑ p : Fin 4, ∑ u : Bit, ∑ v : Bit,
        unaryBasis p u v * X v u * unaryBasis p y x) =
      ∑ u : Bit, ∑ v : Bit,
        (∑ p : Fin 4, unaryBasis p y x * unaryBasis p u v) * X v u := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro u hu
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro v hv
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro p hp
      ring
    _ = X y x := by simp [unaryBasis_kernel, ite_and, ite_mul]

/-- All inputs are expanded in the already proved literal Pauli basis.
This construction does not accept a tensor-action law as an input. -/
def tensorPowerLinear (f : UnaryMatrix →ₗ[ℂ] UnaryMatrix) (n : ℕ) :
    QubitMatrix n →ₗ[ℂ] QubitMatrix n where
  toFun X := ∑ p : Label n, coefficient X p •
    tensor (fun i => f (unaryBasis (p i)))
  map_add' X Y := by
    simp only [coefficient, mul_add, Matrix.trace_add, add_smul,
      Finset.sum_add_distrib]
  map_smul' c X := by
    simp only [coefficient, mul_smul_comm, Matrix.trace_smul, smul_eq_mul,
      mul_smul, Finset.smul_sum, RingHom.id_apply]

@[simp] theorem tensorPowerLinear_apply (f : UnaryMatrix →ₗ[ℂ] UnaryMatrix)
    (n : ℕ) (X : QubitMatrix n) :
    tensorPowerLinear f n X = ∑ p : Label n, coefficient X p •
      tensor (fun i => f (unaryBasis (p i))) := rfl

theorem coefficient_tensor {n : ℕ} (A : Fin n → UnaryMatrix) (p : Label n) :
    coefficient (tensor A) p = ∏ i : Fin n, Matrix.trace (unaryBasis (p i) * A i) := by
  exact tensor_trace_mul _ _

/-- The construction has the actual heterogeneous tensor action, including
width zero, proved from finite sum/product interchange. -/
theorem tensorPowerLinear_tensor (f : UnaryMatrix →ₗ[ℂ] UnaryMatrix)
    {n : ℕ} (A : Fin n → UnaryMatrix) :
    tensorPowerLinear f n (tensor A) = tensor (fun i => f (A i)) := by
  have hA (i : Fin n) : f (A i) =
      ∑ j : Fin 4, Matrix.trace (unaryBasis j * A i) • f (unaryBasis j) := by
    conv_lhs => rw [unaryBasis_complete (A i)]
    rw [map_sum]
    simp only [map_smul]
  ext y x
  simp only [tensorPowerLinear_apply, coefficient_tensor, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, tensor, hA, Matrix.sum_apply]
  simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun (i : Fin n) (j : Fin 4) =>
    Matrix.trace (unaryBasis j * A i) * f (unaryBasis j) (y i) (x i))).symm

/-- Agreement on actual pure tensors implies equality on every matrix.
Completeness is proved elsewhere, not supplied as an interface premise. -/
theorem linearMap_eq_of_tensor {n : ℕ}
    (f g : QubitMatrix n →ₗ[ℂ] QubitMatrix n)
    (h : ∀ A : Fin n → UnaryMatrix, f (tensor A) = g (tensor A)) : f = g := by
  ext X : 1
  conv_lhs => rw [pauli_complete X]
  conv_rhs => rw [pauli_complete X]
  simp only [map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro p hp
  rw [show basisMatrix p = tensor (fun i => unaryBasis (p i)) from rfl, h]

theorem tensorPowerLinear_comp (f g : UnaryMatrix →ₗ[ℂ] UnaryMatrix) (n : ℕ) :
    tensorPowerLinear (f.comp g) n =
      (tensorPowerLinear f n).comp (tensorPowerLinear g n) := by
  apply linearMap_eq_of_tensor
  intro A
  simp only [LinearMap.comp_apply, tensorPowerLinear_tensor]

theorem tensorPowerLinear_id (n : ℕ) :
    tensorPowerLinear (LinearMap.id : UnaryMatrix →ₗ[ℂ] UnaryMatrix) n = LinearMap.id := by
  apply linearMap_eq_of_tensor
  intro A
  simp only [tensorPowerLinear_tensor, LinearMap.id_apply]

/-! ## Heterogeneous two-replica tensors in full-replica coordinates -/

def pairFunctionEquiv (n : ℕ) : (Fin n → Bit × Bit) ≃ Bits n × Bits n where
  toFun x := (fun i => (x i).1, fun i => (x i).2)
  invFun x := fun i => (x.1 i, x.2 i)
  left_inv x := by funext i; exact Prod.eta (x i)
  right_inv x := by cases x; rfl

def replicaTensor {n : ℕ} (A : Fin n → PairMatrix) :
    Matrix (Bits n × Bits n) (Bits n × Bits n) ℂ :=
  fun y x => ∏ i, A i (y.1 i, y.2 i) (x.1 i, x.2 i)

@[simp] theorem replicaTensor_constant (T : PairMatrix) (n : ℕ) :
    replicaTensor (fun _ : Fin n => T) = replicaHomogeneous T n := rfl

theorem replicaTensor_mul {n : ℕ} (A B : Fin n → PairMatrix) :
    replicaTensor (fun i => A i * B i) = replicaTensor A * replicaTensor B := by
  ext y x
  simp only [replicaTensor, Matrix.mul_apply, ← Finset.prod_mul_distrib]
  rw [Fintype.prod_sum]
  exact sum_equiv (pairFunctionEquiv n)
    (fun z => ∏ i, A i (y.1 i, y.2 i) (z.1 i, z.2 i) *
      B i (z.1 i, z.2 i) (x.1 i, x.2 i))

@[simp] theorem replicaTensor_adjoint {n : ℕ} (A : Fin n → PairMatrix) :
    (replicaTensor A).conjTranspose = replicaTensor (fun i => (A i).conjTranspose) := by
  ext y x
  simp [replicaTensor, Matrix.conjTranspose_apply]

@[simp] theorem replicaTensor_one (n : ℕ) :
    replicaTensor (fun _ : Fin n => (1 : PairMatrix)) = 1 := by
  change reindex (pairFunctionEquiv n).symm (pairFunctionEquiv n).symm
    (HomogeneousRayReflection.matrixTensorPower (1 : PairMatrix) n) = 1
  rw [matrixTensorPower_one, reindex_one]

theorem replicaTensor_pairTensor {n : ℕ} (A B : Fin n → UnaryMatrix) :
    replicaTensor (fun i => TwoReplicaUnitaryRigidity.pairTensor (A i) (B i)) =
      ReplicaTensorEquations.pairTensor (tensor A) (tensor B) := by
  ext y x
  simp only [replicaTensor, TwoReplicaUnitaryRigidity.pairTensor,
    ReplicaTensorEquations.pairTensor, tensor, Finset.prod_mul_distrib]

theorem replicaTensor_firstLift {n : ℕ} (A : Fin n → UnaryMatrix) :
    replicaTensor (fun i => firstLift (A i)) =
      ReplicaTensorEquations.pairTensor (tensor A) (1 : QubitMatrix n) := by
  simpa only [firstLift, tensor_one] using replicaTensor_pairTensor A
    (fun _ => (1 : UnaryMatrix))

theorem partialTrace_replicaTensor {n : ℕ} (A : Fin n → PairMatrix) :
    partialTrace (replicaTensor A) = tensor (fun i => partialTrace (A i)) := by
  ext y x
  change (∑ b : Fin n → Bit, ∏ i, A i (y i, b i) (x i, b i)) =
    ∏ i, ∑ b : Bit, A i (y i, b) (x i, b)
  exact (Fintype.prod_sum (fun (i : Fin n) (b : Bit) =>
    A i (y i, b) (x i, b))).symm

theorem marginal_eq_normalized_partialTrace (Y : PairMatrix) :
    marginal Y = (1 / 2 : ℂ) • partialTrace Y := by
  ext i j
  simp only [marginal, partialTrace, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul]
  ring

theorem tensor_constant_smul {n : ℕ} (c : ℂ) (A : Fin n → UnaryMatrix) :
    tensor (fun i => c • A i) = c ^ n • tensor A := by
  ext y x
  simp [tensor, Finset.prod_mul_distrib]

theorem normalized_partialTrace_replicaTensor {n : ℕ} (A : Fin n → PairMatrix) :
    (1 / 2 : ℂ) ^ n • partialTrace (replicaTensor A) =
      tensor (fun i => marginal (A i)) := by
  rw [partialTrace_replicaTensor]
  simp only [marginal_eq_normalized_partialTrace, tensor_constant_smul]

/-! ## The actual traced channel equals the actual channel tensor power -/

def firstEmbedding (n : ℕ) (X : QubitMatrix n) :
    Matrix (Bits n × Bits n) (Bits n × Bits n) ℂ :=
  ReplicaTensorEquations.pairTensor X 1

@[simp] theorem firstEmbedding_add (n : ℕ) (X Y : QubitMatrix n) :
    firstEmbedding n (X + Y) = firstEmbedding n X + firstEmbedding n Y := by
  ext i j
  simp [firstEmbedding, ReplicaTensorEquations.pairTensor, add_mul]

@[simp] theorem firstEmbedding_smul (n : ℕ) (c : ℂ) (X : QubitMatrix n) :
    firstEmbedding n (c • X) = c • firstEmbedding n X := by
  ext i j
  simp [firstEmbedding, ReplicaTensorEquations.pairTensor, mul_assoc]

def wideChannel (T : PairMatrix) (n : ℕ) : QubitMatrix n →ₗ[ℂ] QubitMatrix n where
  toFun X := (1 / 2 : ℂ) ^ n • partialTrace
    (replicaHomogeneous T n * firstEmbedding n X * (replicaHomogeneous T n).conjTranspose)
  map_add' X Y := by simp only [firstEmbedding_add, mul_add, add_mul,
    partialTrace_add, smul_add]
  map_smul' c X := by simp only [firstEmbedding_smul, mul_smul_comm,
    smul_mul_assoc, partialTrace_smul]; exact smul_comm _ _ _

theorem wideChannel_tensor (T : PairMatrix) {n : ℕ} (A : Fin n → UnaryMatrix) :
    wideChannel T n (tensor A) = tensor (fun i => channel T (A i)) := by
  change (1 / 2 : ℂ) ^ n • partialTrace
    (replicaHomogeneous T n * firstEmbedding n (tensor A) *
      (replicaHomogeneous T n).conjTranspose) = _
  rw [show firstEmbedding n (tensor A) = replicaTensor (fun i => firstLift (A i))
    from (replicaTensor_firstLift A).symm]
  simp only [← replicaTensor_constant T n, replicaTensor_adjoint]
  rw [← replicaTensor_mul, ← replicaTensor_mul, normalized_partialTrace_replicaTensor]
  rfl

/-- The global map is identified on every matrix, not only simple tensors. -/
theorem wideChannel_eq_tensorPowerLinear (T : PairMatrix) (n : ℕ) :
    wideChannel T n = tensorPowerLinear (channelLinear T) n := by
  apply linearMap_eq_of_tensor
  intro A
  rw [wideChannel_tensor, tensorPowerLinear_tensor]
  rfl

/-! ## Covariance derived from actual native tensor equations -/

theorem firstEmbedding_conjugation {n : ℕ} {U : QubitMatrix n}
    (hU : IsUnitary U) (X : QubitMatrix n) :
    firstEmbedding n (U * X * U.conjTranspose) =
      ReplicaTensorEquations.pairTensor U U * firstEmbedding n X *
        (ReplicaTensorEquations.pairTensor U U).conjTranspose := by
  simp only [firstEmbedding, pairTensor_adjoint_general,
    ← ReplicaTensorEquations.pairTensor_mul, mul_one, hU.2]

theorem conjugation_commutes_of_commutes {ι : Type*} [Fintype ι]
    (H R X : Matrix ι ι ℂ) (h : R * H = H * R) :
    H * (R * X * R.conjTranspose) * H.conjTranspose =
      R * (H * X * H.conjTranspose) * R.conjTranspose := by
  calc
    H * (R * X * R.conjTranspose) * H.conjTranspose =
        (H * R) * X * (H * R).conjTranspose := by
      simp only [Matrix.conjTranspose_mul]
      noncomm_ring
    _ = (R * H) * X * (R * H).conjTranspose := by rw [← h]
    _ = R * (H * X * H.conjTranspose) * R.conjTranspose := by
      simp only [Matrix.conjTranspose_mul]
      noncomm_ring

/-- This is the source covariance identity before tensor-power identification.
T need not be unitary here; the native gate U is genuinely unitary. -/
theorem wideChannel_covariant {n : ℕ} {T : PairMatrix} {U : QubitMatrix n}
    (hU : IsUnitary U)
    (hT : ReplicaTensorEquations.pairTensor U U * replicaHomogeneous T n =
      replicaHomogeneous T n * ReplicaTensorEquations.pairTensor U U)
    (X : QubitMatrix n) :
    wideChannel T n (U * X * U.conjTranspose) =
      U * wideChannel T n X * U.conjTranspose := by
  change (1 / 2 : ℂ) ^ n • partialTrace
    (replicaHomogeneous T n * firstEmbedding n (U * X * U.conjTranspose) *
      (replicaHomogeneous T n).conjTranspose) = _
  rw [firstEmbedding_conjugation hU, conjugation_commutes_of_commutes _ _ _ hT,
    partialTrace_conjugation U hU]
  simp only [wideChannel, LinearMap.coe_mk, AddHom.coe_mk, mul_smul_comm, smul_mul_assoc]

/-- Native covariance of the literal tensor power of the literal channel.
No covariance field or abstract representation is accepted as a premise. -/
theorem native_channel_covariance {G : GateLibrary} {T : PairMatrix}
    (hT : NativeTensorEquations G 2 (encodePairMatrix T))
    (g : Fin G.size) (X : QubitMatrix (G.arity g)) :
    tensorPowerLinear (channelLinear T) (G.arity g)
        (G.matrix g * X * (G.matrix g).conjTranspose) =
      G.matrix g * tensorPowerLinear (channelLinear T) (G.arity g) X *
        (G.matrix g).conjTranspose := by
  rw [← wideChannel_eq_tensorPowerLinear]
  exact wideChannel_covariant (G.unitary g)
    ((nativeTensorEquations_pair_iff G T).mp hT g) X

theorem commutes_adjoint_of_unitary_left {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R H : Matrix ι ι ℂ} (hR : IsUnitary R) (h : R * H = H * R) :
    R * H.conjTranspose = H.conjTranspose * R := by
  have hs := congrArg Matrix.conjTranspose h
  simp only [Matrix.conjTranspose_mul] at hs
  have hh := congrArg (fun X : Matrix ι ι ℂ => R * X * R) hs
  calc
    R * H.conjTranspose = R * (H.conjTranspose * R.conjTranspose) * R := by
      simp only [Matrix.mul_assoc, hR.1, mul_one]
    _ = R * (R.conjTranspose * H.conjTranspose) * R := hh
    _ = H.conjTranspose * R := by
      rw [← Matrix.mul_assoc, hR.2, one_mul]

theorem replicaHomogeneous_adjoint (T : PairMatrix) (n : ℕ) :
    replicaHomogeneous T.conjTranspose n = (replicaHomogeneous T n).conjTranspose := by
  simpa only [replicaTensor_constant] using
    (replicaTensor_adjoint (fun _ : Fin n => T)).symm

theorem nativeTensorEquations_adjoint {G : GateLibrary} {T : PairMatrix}
    (hT : NativeTensorEquations G 2 (encodePairMatrix T)) :
    NativeTensorEquations G 2 (encodePairMatrix T.conjTranspose) := by
  rw [nativeTensorEquations_pair_iff]
  intro g
  rw [replicaHomogeneous_adjoint]
  apply commutes_adjoint_of_unitary_left
  · constructor <;>
      simp only [pairTensor_adjoint_general, ← ReplicaTensorEquations.pairTensor_mul,
        (G.unitary g).1, (G.unitary g).2, pairTensor_one_general]
  · exact (nativeTensorEquations_pair_iff G T).mp hT g

/-- The native adjoint also commutes with F tensor ... tensor F for the
actual F = Phi* Phi constructed in TwoReplicaUnitaryRigidity. -/
theorem native_channelGram_covariance {G : GateLibrary} {T : PairMatrix}
    (hT : NativeTensorEquations G 2 (encodePairMatrix T))
    (g : Fin G.size) (X : QubitMatrix (G.arity g)) :
    tensorPowerLinear (channelGram T) (G.arity g)
        (G.matrix g * X * (G.matrix g).conjTranspose) =
      G.matrix g * tensorPowerLinear (channelGram T) (G.arity g) X *
        (G.matrix g).conjTranspose := by
  simp only [channelGram, adjointChannel, tensorPowerLinear_comp,
    LinearMap.comp_apply]
  rw [native_channel_covariance hT,
    native_channel_covariance (nativeTensorEquations_adjoint hT)]

/-- A literal eigenvector equation is transported by each native adjoint.
Identifying this eigenspace with one-site matrices is a separate spectral
step; it is not an assumption of this theorem. -/
theorem native_channelGram_eigenvector {G : GateLibrary} {T : PairMatrix}
    (hT : NativeTensorEquations G 2 (encodePairMatrix T))
    (g : Fin G.size) {X : QubitMatrix (G.arity g)} {μ : ℂ}
    (hX : tensorPowerLinear (channelGram T) (G.arity g) X = μ • X) :
    tensorPowerLinear (channelGram T) (G.arity g)
      (G.matrix g * X * (G.matrix g).conjTranspose) =
        μ • (G.matrix g * X * (G.matrix g).conjTranspose) := by
  rw [native_channelGram_covariance hT, hX, mul_smul_comm, smul_mul_assoc]

end
end AdditiveDichotomyRebuild.TwoReplicaChannelCovariance
