import AdditiveDichotomyRebuild.TwoReplicaCorrelationRange
import AdditiveDichotomyRebuild.TwoReplicaChannelCovariance

/-!
# Scalarity of Hermitian two-replica conservation laws

Assume `NoUnaryConservation` and suppose the library lies outside the
product-preserving and common-frame monomial classes. Partial traces
over the two replicas show that both marginals of a conserved Hermitian
matrix are scalar. After subtracting its scalar part, the remaining
correlation tensor must vanish by the range formula and one-site
rigidity. The argument requires no projective finiteness assumption.
-/

namespace AdditiveDichotomyRebuild.TwoReplicaCollectiveScalar

open GateSemantics TensorMonomialReflection TensorFrameReflection
open ReplicaTensorEquations SingularTensorProjectors SingularUnarySolutions
open InvertibleTensorLinearization InvertibleUnarySolutions TensorSolutionFlows
open TwoReplicaUnitaryRigidity TwoReplicaChannelCovariance TwoReplicaCorrelationRange
open OneSitePauliAlgebra hiding UnaryMatrix
open PauliSamplingCoordinates GlobalCommonDiagonal
open scoped BigOperators Matrix

noncomputable section
set_option backward.isDefEq.respectTransparency false

/-! ## Actual collective sums in full-replica coordinates -/

theorem reindex_complex_smul {α β ι κ : Type*} (e : α ≃ ι) (f : β ≃ κ)
    (c : ℂ) (X : Matrix ι κ ℂ) : reindex e f (c • X) = c • reindex e f X := rfl

def pairPlacement (P : PairMatrix) {n : ℕ} (i : Fin n) :
    Matrix (Bits n × Bits n) (Bits n × Bits n) ℂ :=
  replicaTensor (fun j => if j = i then P else 1)

def pairCollective (P : PairMatrix) (n : ℕ) :
    Matrix (Bits n × Bits n) (Bits n × Bits n) ℂ := ∑ i, pairPlacement P i

theorem tensorFamily_encode_pair_bridge {n : ℕ} (A : Fin n → PairMatrix) :
    tensorFamily (fun i => encodePairMatrix (A i)) =
      reindex (pairSitesEquiv n) (pairSitesEquiv n) (replicaTensor A) := by
  ext y x
  rfl

theorem pairPlacement_bridge (P : PairMatrix) {n : ℕ} (i : Fin n) :
    singleSite (encodePairMatrix P) n i =
      reindex (pairSitesEquiv n) (pairSitesEquiv n) (pairPlacement P i) := by
  classical
  rw [← tensorFamily_singleSite]
  have he : (fun j : Fin n => if j = i then encodePairMatrix P else 1) =
      (fun j => encodePairMatrix (if j = i then P else 1)) := by
    funext j
    by_cases hj : j = i <;> simp [hj]
  rw [he]
  exact tensorFamily_encode_pair_bridge _

theorem collective_pair_bridge (P : PairMatrix) (n : ℕ) :
    collective (encodePairMatrix P) n =
      reindex (pairSitesEquiv n) (pairSitesEquiv n) (pairCollective P n) := by
  ext y x
  simp only [collective, pairCollective, pairPlacement_bridge, reindex, Matrix.sum_apply]

theorem collectiveCommutes_pair_iff (G : GateLibrary) (P : PairMatrix) :
    CollectiveCommutes G 2 (encodePairMatrix P) ↔
      ∀ g, ReplicaTensorEquations.pairTensor (G.matrix g) (G.matrix g) *
        pairCollective P (G.arity g) = pairCollective P (G.arity g) *
          ReplicaTensorEquations.pairTensor (G.matrix g) (G.matrix g) := by
  constructor
  · intro h g
    have he := h g
    rw [replicated_pair_bridge, collective_pair_bridge, ← reindex_mul, ← reindex_mul] at he
    exact reindex_injective (pairSitesEquiv _) (pairSitesEquiv _) he
  · intro h g
    rw [replicated_pair_bridge, collective_pair_bridge, ← reindex_mul, ← reindex_mul, h g]

def pairPlacementLinear {n : ℕ} (i : Fin n) : PairMatrix →ₗ[ℂ]
    Matrix (Bits n × Bits n) (Bits n × Bits n) ℂ where
  toFun P := pairPlacement P i
  map_add' P Q := by
    apply reindex_injective (pairSitesEquiv n) (pairSitesEquiv n)
    have he : encodePairMatrix (P + Q) = encodePairMatrix P + encodePairMatrix Q := rfl
    rw [← pairPlacement_bridge, he, singleSite_add, pairPlacement_bridge, pairPlacement_bridge]
    rfl
  map_smul' c P := by
    apply reindex_injective (pairSitesEquiv n) (pairSitesEquiv n)
    have he : encodePairMatrix (c • P) = c • encodePairMatrix P := rfl
    rw [← pairPlacement_bridge, he, singleSite_smul, pairPlacement_bridge]
    rfl

theorem pairPlacement_pairTensor (A B : UnaryMatrix) {n : ℕ} (i : Fin n) :
    pairPlacement (TwoReplicaUnitaryRigidity.pairTensor A B) i =
      ReplicaTensorEquations.pairTensor (siteOperator i A) (siteOperator i B) := by
  unfold pairPlacement
  have hf : (fun j : Fin n => if j = i then
      TwoReplicaUnitaryRigidity.pairTensor A B else 1) =
      (fun j => TwoReplicaUnitaryRigidity.pairTensor
        (if j = i then A else 1) (if j = i then B else 1)) := by
    funext j
    by_cases hj : j = i <;> simp [hj]
  rw [hf, replicaTensor_pairTensor]
  rfl

theorem pairCollective_correlationTensor (C : CorrelationMatrix) (n : ℕ) :
    pairCollective (correlationTensor C) n = collectiveCorrelation C n := by
  unfold pairCollective collectiveCorrelation correlationTensor
  apply Finset.sum_congr rfl
  intro i hi
  change pairPlacementLinear i (∑ b, _) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro b hb
  exact pairPlacement_pairTensor _ _ i

theorem normalized_partialTrace_pairPlacement (P : PairMatrix) {n : ℕ} (i : Fin n) :
    (1 / 2 : ℂ) ^ n • partialTrace (pairPlacement P i) = siteOperator i (marginal P) := by
  rw [pairPlacement, normalized_partialTrace_replicaTensor]
  change tensor (fun j => marginal (if j = i then P else 1)) =
    tensor (fun j => if j = i then marginal P else 1)
  congr 1
  funext j
  by_cases hj : j = i <;> simp [hj]

theorem normalized_partialTrace_pairCollective (P : PairMatrix) (n : ℕ) :
    (1 / 2 : ℂ) ^ n • partialTrace (pairCollective P n) =
      CollectiveConservation.collectiveOperator (marginal P) n := by
  simp only [pairCollective, partialTrace_sum, Finset.smul_sum,
    normalized_partialTrace_pairPlacement, CollectiveConservation.collectiveOperator]

theorem collective_marginal {G : GateLibrary} {P : PairMatrix}
    (hP : CollectiveCommutes G 2 (encodePairMatrix P)) :
    CollectiveConservation.LibraryCollectivelyConserves G (marginal P) := by
  intro g
  have he := partialTrace_commutes (G.unitary g) (G.unitary g)
    ((collectiveCommutes_pair_iff G P).mp hP g)
  have hs := congrArg (fun X => (1 / 2 : ℂ) ^ G.arity g • X) he
  rw [← normalized_partialTrace_pairCollective P (G.arity g)]
  simpa only [mul_smul_comm, smul_mul_assoc] using hs

@[simp] theorem pairCollective_swap (P : PairMatrix) (n : ℕ) :
    pairCollective (swapMatrix P) n = swapMatrix (pairCollective P n) := by
  ext y x
  simp only [pairCollective, pairPlacement, replicaTensor, swapMatrix_apply, Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.prod_congr rfl
  intro j hj
  by_cases hji : j = i <;>
    simp [hji, swapMatrix_apply, Matrix.one_apply, Prod.mk.injEq, and_comm]

theorem collective_swap {G : GateLibrary} {P : PairMatrix}
    (hP : CollectiveCommutes G 2 (encodePairMatrix P)) :
    CollectiveCommutes G 2 (encodePairMatrix (swapMatrix P)) := by
  rw [collectiveCommutes_pair_iff] at hP ⊢
  intro g
  have he := congrArg swapMatrix (hP g)
  simpa only [swapMatrix_mul, swapMatrix_pairTensor, ← pairCollective_swap] using he

/-! ## Both unary parts vanish after subtracting the actual scalar trace -/

theorem trace_swapMatrix {α β : Type*} [Fintype α] [Fintype β]
    (P : Matrix (α × β) (α × β) ℂ) : Matrix.trace (swapMatrix P) = Matrix.trace P := by
  simp only [Matrix.trace, Matrix.diag, Fintype.sum_prod_type, swapMatrix_apply]
  exact Finset.sum_comm

theorem conserved_marginal_scalar {G : GateLibrary} (hG : NoUnaryConservation G)
    {P : PairMatrix} (hH : P.conjTranspose = P)
    (hP : CollectiveCommutes G 2 (encodePairMatrix P)) :
    marginal P = (Matrix.trace P / 4) • (1 : UnaryMatrix) := by
  have hH' : (encodeUnaryMatrix (marginal P)).conjTranspose = encodeUnaryMatrix (marginal P) := by
    unfold encodeUnaryMatrix
    rw [← reindex_conjTranspose, ← marginal_adjoint, hH]
  have hC' := (collectiveCommutes_encode_iff G (marginal P)).mpr (collective_marginal hP)
  obtain ⟨c, hc⟩ := hermitian_collective_scalar hG hH' hC'
  have hmc : marginal P = c • (1 : UnaryMatrix) := by
    have he := congrArg decodeUnaryMatrix hc
    rw [decode_encodeUnaryMatrix] at he
    simpa only [decodeUnaryMatrix, reindex_complex_smul, reindex_one] using he
  have ht := congrArg Matrix.trace hmc
  rw [trace_marginal, Matrix.trace_smul, Matrix.trace_one] at ht
  have he : Matrix.trace P / 4 = c := by
    norm_num [Bit] at ht
    linear_combination ht / 2
  rw [hmc, he]

theorem pairCoefficient_swap (P : PairMatrix) (a b : Fin 4) :
    pairCoefficient (swapMatrix P) a b = pairCoefficient P b a := by
  have he : pairPauli a b = swapMatrix (pairPauli b a) := by
    exact (swapMatrix_pairTensor _ _).symm
  rw [pairCoefficient, he, ← swapMatrix_mul, trace_swapMatrix]
  rfl

theorem zero_bimarginal_eq_correlationTensor {P : PairMatrix}
    (hH : P.conjTranspose = P) (hfirst : marginal P = 0)
    (hsecond : marginal (swapMatrix P) = 0) : P = correlationTensor (correlation P) := by
  have hcol (a : Fin 4) : realPairCoefficient P a 0 = 0 := by
    simp only [realPairCoefficient, pairCoefficient_first_zero hfirst, Complex.zero_re]
  have hrow (b : Fin 4) : realPairCoefficient P 0 b = 0 := by
    have he := pairCoefficient_first_zero hsecond b
    rw [pairCoefficient_swap] at he
    simp only [realPairCoefficient, he, Complex.zero_re]
  calc
    P = ∑ a : Fin 4, ∑ b : Fin 4,
        (realPairCoefficient P a b : ℂ) • pairPauli a b := pairPauli_complete_real hH
    _ = correlationTensor (correlation P) := by
      ext y x
      simp [correlationTensor, correlationColumn, correlation, Fin.sum_univ_succ,
        hcol, hrow, pairPauli, sigma, TwoReplicaUnitaryRigidity.pairTensor,
        Matrix.sum_apply, Matrix.smul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      <;> ring

/-- The actual Hermitian two-replica collective commutant is scalar under
exactly the source's residual hypotheses. This is not the unary theorem. -/
theorem hermitian_pair_collective_scalar {G : GateLibrary}
    (hG : NoUnaryConservation G) (hP : ¬ SatisfiesProductCondition G)
    (hM : ¬ SatisfiesMonomialCondition G)
    {P : PairMatrix} (hH : P.conjTranspose = P)
    (hc : CollectiveCommutes G 2 (encodePairMatrix P)) :
    P = (Matrix.trace P / 4) • (1 : PairMatrix) := by
  let c : ℂ := Matrix.trace P / 4
  let Q : PairMatrix := P - c • 1
  have hcs : star c = c := by
    have ht : star (Matrix.trace P) = Matrix.trace P := by
      rw [← Matrix.trace_conjTranspose, hH]
    simp [c, ht]
  have hQH : Q.conjTranspose = Q := by
    simp only [Q, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, hH, hcs]
  have hQc : CollectiveCommutes G 2 (encodePairMatrix Q) := by
    have he : encodePairMatrix Q = encodePairMatrix P - c • (1 : LocalMatrix 2) := by
      change encodePairMatrix P - c • encodePairMatrix 1 = _
      rw [encodePairMatrix_one]
    rw [he]
    exact collectiveCommutes_sub hc (scalar_collective_commutes G 2 c)
  have hfirst : marginal Q = 0 := by
    dsimp only [Q]
    rw [marginal_sub, marginal_smul, marginal_one,
      conserved_marginal_scalar hG hH hc]
    exact sub_self _
  have hsecond : marginal (swapMatrix Q) = 0 := by
    have hsH : (swapMatrix P).conjTranspose = swapMatrix P := by
      rw [← swapMatrix_adjoint, hH]
    have hs := conserved_marginal_scalar hG hsH (collective_swap hc)
    rw [trace_swapMatrix] at hs
    have he : swapMatrix Q = swapMatrix P - c • 1 := by
      ext y x
      simp [Q, swapMatrix_apply, Matrix.one_apply, Prod.mk.injEq, Prod.ext_iff, and_comm]
    rw [he, marginal_sub, marginal_smul, marginal_one, hs]
    exact sub_self _
  have hQC := zero_bimarginal_eq_correlationTensor hQH hfirst hsecond
  have hcorr : correlation Q = 0 := by
    by_contra hn
    have hinv : ∀ g, ReplicaTensorEquations.pairTensor (G.matrix g) (G.matrix g) *
        collectiveCorrelation (correlation Q) (G.arity g) =
      collectiveCorrelation (correlation Q) (G.arity g) *
        ReplicaTensorEquations.pairTensor (G.matrix g) (G.matrix g) := by
      intro g
      have he := (collectiveCommutes_pair_iff G Q).mp hQc g
      rw [hQC, pairCollective_correlationTensor] at he
      exact he
    exact (nonzero_correlation_forces_monomial_or_product hn hinv).elim hM hP
  have hQ0 : Q = 0 := by
    rw [hQC, hcorr]
    ext y x
    simp [correlationTensor, correlationColumn, TwoReplicaUnitaryRigidity.pairTensor,
      Matrix.sum_apply]
  exact sub_eq_zero.mp hQ0

/-- Transport to the pre-existing literal SiteBits/LocalMatrix predicate. -/
theorem hermitian_two_replica_collective_scalar {G : GateLibrary}
    (hG : NoUnaryConservation G) (hP : ¬ SatisfiesProductCondition G)
    (hM : ¬ SatisfiesMonomialCondition G)
    {Z : LocalMatrix 2} (hH : Z.conjTranspose = Z)
    (hc : CollectiveCommutes G 2 Z) : ∃ c : ℂ, Z = c • (1 : LocalMatrix 2) := by
  have hdH : (decodePairMatrix Z).conjTranspose = decodePairMatrix Z := by
    unfold decodePairMatrix
    rw [← reindex_conjTranspose, hH]
  have hdc : CollectiveCommutes G 2 (encodePairMatrix (decodePairMatrix Z)) := by
    simpa only [encode_decodePairMatrix] using hc
  have he := hermitian_pair_collective_scalar hG hP hM hdH hdc
  refine ⟨Matrix.trace (decodePairMatrix Z) / 4, ?_⟩
  have he' := congrArg encodePairMatrix he
  rw [encode_decodePairMatrix] at he'
  simpa only [encodePairMatrix, reindex_complex_smul, reindex_one] using he'

end
end AdditiveDichotomyRebuild.TwoReplicaCollectiveScalar
