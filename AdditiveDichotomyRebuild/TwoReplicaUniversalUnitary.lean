import AdditiveDichotomyRebuild.TwoReplicaZeroMarginalAxis
import AdditiveDichotomyRebuild.TwoReplicaUnitEigenvalueBranch

/-!
# Unitary solutions of the two-replica equations

Outside the product-preserving and common-frame monomial classes,
every unitary solution is a tensor product of unary unitaries,
possibly multiplied on the right by the replica swap. The proof
splits according to the largest eigenvalue of the Gram operator
on traceless Hermitian matrices. The values zero and one yield the
two normal forms, and one-site rigidity excludes intermediate values.
The argument applies without a projective finiteness assumption.
-/

namespace AdditiveDichotomyRebuild.TwoReplicaUniversalUnitary

open GateSemantics TensorMonomialReflection TensorFrameReflection
open ReplicaTensorEquations SingularTensorProjectors InvertibleUnarySolutions
open OneSitePauliAlgebra hiding UnaryMatrix
open TwoReplicaUnitaryRigidity TwoReplicaChannelCovariance
open TwoReplicaGramSpectrum TwoReplicaStrictBranch TwoReplicaUnitEigenvalueBranch
open TwoReplicaZeroMarginalAxis
open scoped BigOperators Matrix

noncomputable section
set_option backward.isDefEq.respectTransparency false

/-! ## The literal replica-SWAP operator, at local and full-replica width -/

def swapOperator (α : Type*) [DecidableEq α] : Matrix (α × α) (α × α) ℂ :=
  fun y x => if y = Prod.swap x then 1 else 0

theorem swapOperator_left_apply {α : Type*} [Fintype α] [DecidableEq α]
    (X : Matrix (α × α) (α × α) ℂ) (y x : α × α) :
    (swapOperator α * X) y x = X (Prod.swap y) x := by
  classical
  rw [Matrix.mul_apply, Finset.sum_eq_single (Prod.swap y)]
  · simp [swapOperator]
  · intro z hz hzy
    have hneq : y ≠ Prod.swap z := by
      intro h
      apply hzy
      have hh := congrArg Prod.swap h
      simpa only [Prod.swap_swap] using hh.symm
    simp [swapOperator, hneq]
  · simp

theorem swapOperator_right_apply {α : Type*} [Fintype α] [DecidableEq α]
    (X : Matrix (α × α) (α × α) ℂ) (y x : α × α) :
    (X * swapOperator α) y x = X y (Prod.swap x) := by
  classical
  simp [Matrix.mul_apply, swapOperator, mul_ite]

@[simp] theorem swapOperator_adjoint {α : Type*} [DecidableEq α] :
    (swapOperator α).conjTranspose = swapOperator α := by
  ext y x
  have he : x = Prod.swap y ↔ y = Prod.swap x := by
    constructor <;> intro h
    · rw [h]
      simp
    · rw [h]
      simp
  simp [Matrix.conjTranspose_apply, swapOperator, he]

@[simp] theorem swapOperator_square {α : Type*} [Fintype α] [DecidableEq α] :
    swapOperator α * swapOperator α = 1 := by
  ext y x
  rw [swapOperator_left_apply]
  have he : Prod.swap y = Prod.swap x ↔ y = x :=
    (Equiv.prodComm α α).injective.eq_iff
  simp [swapOperator, Matrix.one_apply, he]

theorem swapOperator_unitary {α : Type*} [Fintype α] [DecidableEq α] :
    IsUnitary (swapOperator α) := by
  constructor <;> rw [swapOperator_adjoint, swapOperator_square]

theorem swapOperator_pairTensor {α : Type*} [Fintype α] [DecidableEq α]
    (A B : Matrix α α ℂ) :
    swapOperator α * ReplicaTensorEquations.pairTensor A B * swapOperator α =
      ReplicaTensorEquations.pairTensor B A := by
  ext y x
  rw [swapOperator_right_apply, swapOperator_left_apply]
  exact mul_comm _ _

theorem swapOperator_commutes_pair {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℂ) :
    swapOperator α * ReplicaTensorEquations.pairTensor A A =
      ReplicaTensorEquations.pairTensor A A * swapOperator α := by
  ext y x
  rw [swapOperator_left_apply, swapOperator_right_apply]
  exact mul_comm _ _

def localSwap : PairMatrix := swapOperator Bit

@[simp] theorem localSwap_adjoint : localSwap.conjTranspose = localSwap := swapOperator_adjoint
@[simp] theorem localSwap_square : localSwap * localSwap = 1 := swapOperator_square

theorem localSwap_unitary : IsUnitary localSwap := swapOperator_unitary

theorem replicaHomogeneous_localSwap (n : ℕ) :
    replicaHomogeneous localSwap n = swapOperator (Bits n) := by
  classical
  ext y x
  by_cases h : y = Prod.swap x
  · subst y
    simp [replicaHomogeneous, localSwap, swapOperator]
  · obtain ⟨i, hi⟩ : ∃ i : Fin n, (y.1 i, y.2 i) ≠ (x.2 i, x.1 i) := by
      by_contra hn
      push Not at hn
      apply h
      apply Prod.ext
      · funext i
        exact congrArg Prod.fst (hn i)
      · funext i
        exact congrArg Prod.snd (hn i)
    rw [show swapOperator (Bits n) y x = 0 by simp [swapOperator, h]]
    exact Finset.prod_eq_zero (Finset.mem_univ i)
      (by simp [localSwap, swapOperator, hi])

theorem nativeTensorEquations_localSwap (G : GateLibrary) :
    NativeTensorEquations G 2 (encodePairMatrix localSwap) := by
  rw [nativeTensorEquations_pair_iff]
  intro g
  rw [replicaHomogeneous_localSwap]
  exact (swapOperator_commutes_pair (G.matrix g)).symm

theorem nativeTensorEquations_mul_localSwap {G : GateLibrary} {T : PairMatrix}
    (hN : NativeTensorEquations G 2 (encodePairMatrix T)) :
    NativeTensorEquations G 2 (encodePairMatrix (T * localSwap)) := by
  simpa only [encodePairMatrix_mul] using
    native_mul hN (nativeTensorEquations_localSwap G)

theorem localSwap_firstLift (Q : UnaryMatrix) :
    localSwap * firstLift Q * localSwap.conjTranspose = secondLift Q := by
  rw [localSwap_adjoint]
  exact swapOperator_pairTensor Q 1

/-! ## The zero case reduces to an actual fixed axis of the swapped channel -/

theorem swapped_conjugation_axis {T : PairMatrix} {P Q : UnaryMatrix}
    (h : T * secondLift Q * T.conjTranspose = firstLift P) :
    (T * localSwap) * firstLift Q * (T * localSwap).conjTranspose = firstLift P := by
  calc
    (T * localSwap) * firstLift Q * (T * localSwap).conjTranspose =
        T * (localSwap * firstLift Q * localSwap.conjTranspose) * T.conjTranspose := by
      simp only [Matrix.conjTranspose_mul]
      noncomm_ring
    _ = firstLift P := by rw [localSwap_firstLift, h]

theorem gram_fixed_of_local_axis_transfer {T : PairMatrix} (hT : IsUnitary T)
    {P Q : UnaryMatrix}
    (h : T * firstLift Q * T.conjTranspose = firstLift P) :
    channelGram T Q = Q := by
  have hforward : channel T Q = P := by rw [channel, h, marginal_firstLift]
  have hinverse : T.conjTranspose * firstLift P * T = firstLift Q := by
    rw [← h]
    exact pair_conjugation_inverse hT (firstLift Q)
  have hbackward : channel T.conjTranspose P = Q := by
    simp only [channel, Matrix.conjTranspose_conjTranspose, hinverse, marginal_firstLift]
  rw [channelGram_apply, hforward, hbackward]

/-- Every zero Gram channel satisfying the actual native equations is a
literal swapped product unless the original library is common-frame
monomial. The normalized axes, SWAP equations, and unit case are all proved. -/
theorem zero_gram_swapped_product {G : GateLibrary} {T : PairMatrix}
    (hT : IsUnitary T) (hN : NativeTensorEquations G 2 (encodePairMatrix T))
    (hM : ¬ SatisfiesMonomialCondition G)
    (hzero : ∀ v : Fin 3 → ℝ, channelGram T (coordinatesAxis v) = 0) :
    ∃ A B : UnaryMatrix, IsUnitary A ∧ IsUnitary B ∧
      T = TwoReplicaUnitaryRigidity.pairTensor A B * localSwap := by
  obtain ⟨P, Q, hP, hQ, htransfer⟩ := zero_gram_transfers_second_axis hT hzero
  have hTS : IsUnitary (T * localSwap) := hT.mul localSwap_unitary
  have hfixed : channelGram (T * localSwap) Q = Q :=
    gram_fixed_of_local_axis_transfer hTS (swapped_conjugation_axis htransfer)
  obtain ⟨A, B, hA, hB, hprod⟩ := product_of_fixed_axis_not_monomial hTS
    (nativeTensorEquations_mul_localSwap hN) hM hQ hfixed
  refine ⟨A, B, hA, hB, ?_⟩
  calc
    T = (T * localSwap) * localSwap := by rw [Matrix.mul_assoc, localSwap_square, mul_one]
    _ = TwoReplicaUnitaryRigidity.pairTensor A B * localSwap := by rw [hprod]

/-! ## Classification of unitary solutions -/

/-- Outside the product and common monomial classes, every unitary
solution of the two-replica equations is a tensor product up to swap.
The argument does not require projective finiteness. -/
theorem unitary_native_solution_product_or_swap {G : GateLibrary} {T : PairMatrix}
    (hT : IsUnitary T) (hN : NativeTensorEquations G 2 (encodePairMatrix T))
    (hP : ¬ SatisfiesProductCondition G) (hM : ¬ SatisfiesMonomialCondition G) :
    (∃ A B : UnaryMatrix, IsUnitary A ∧ IsUnitary B ∧
      T = TwoReplicaUnitaryRigidity.pairTensor A B) ∨
    (∃ A B : UnaryMatrix, IsUnitary A ∧ IsUnitary B ∧
      T = TwoReplicaUnitaryRigidity.pairTensor A B * localSwap) := by
  obtain ⟨j, ⟨hlo, hhi⟩, hmax⟩ := exists_largest_gramEigenvalue T hT
  by_cases hz : gramEigenvalues T hT j = 0
  · right
    apply zero_gram_swapped_product hT hN hM
    intro v
    exact actual_gram_zero_of_maximum_zero T hT j hmax hz v
  · by_cases ho : gramEigenvalues T hT j = 1
    · exact Or.inl (product_of_unit_eigenvalue_not_monomial hT hN hM j ho)
    · have hr0 : 0 < gramEigenvalues T hT j := lt_of_le_of_ne hlo (Ne.symm hz)
      have hr1 : gramEigenvalues T hT j < 1 := lt_of_le_of_ne hhi ho
      exact False.elim ((strict_top_eigenvalue_forces_product_or_monomial
        hT hN j hmax hr0 hr1).elim hP hM)

/-- The product and swap classification in the `LocalMatrix 2`
coordinates used by `NativeTensorEquations`. -/
theorem unitary_native_two_replica_classification {G : GateLibrary} {T : LocalMatrix 2}
    (hT : IsUnitary T) (hN : NativeTensorEquations G 2 T)
    (hP : ¬ SatisfiesProductCondition G) (hM : ¬ SatisfiesMonomialCondition G) :
    (∃ A B : UnaryMatrix, IsUnitary A ∧ IsUnitary B ∧
      T = encodePairMatrix (TwoReplicaUnitaryRigidity.pairTensor A B)) ∨
    (∃ A B : UnaryMatrix, IsUnitary A ∧ IsUnitary B ∧
      T = encodePairMatrix (TwoReplicaUnitaryRigidity.pairTensor A B * localSwap)) := by
  have hpair : IsUnitary (decodePairMatrix T) :=
    (encodePairMatrix_unitary (decodePairMatrix T)).mp
      (by simpa only [encode_decodePairMatrix] using hT)
  have hnative : NativeTensorEquations G 2 (encodePairMatrix (decodePairMatrix T)) :=
    by simpa only [encode_decodePairMatrix] using hN
  rcases unitary_native_solution_product_or_swap hpair hnative hP hM with
    ⟨A, B, hA, hB, he⟩ | ⟨A, B, hA, hB, he⟩
  · left
    exact ⟨A, B, hA, hB, by rw [← he, encode_decodePairMatrix]⟩
  · right
    exact ⟨A, B, hA, hB, by rw [← he, encode_decodePairMatrix]⟩

end
end AdditiveDichotomyRebuild.TwoReplicaUniversalUnitary
