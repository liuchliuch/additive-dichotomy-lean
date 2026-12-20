import AdditiveDichotomyRebuild.QubitLegFlattenings
import AdditiveDichotomyRebuild.ProjectorRealignmentExclusions
import AdditiveDichotomyRebuild.TensorSolutionSupportProjections
import AdditiveDichotomyRebuild.TwoReplicaUniversalInvertible
import AdditiveDichotomyRebuild.TwoReplicaProjectiveJacobian
import AdditiveDichotomyRebuild.FiniteUnarySymmetry

/-!
# A rank-stratified cover of the two-replica solutions

Assume the projective tower is finite and the library satisfies neither the
product condition nor the monomial condition. Up to scale, every nonzero
solution is a tensor product of unary unitaries (possibly composed with
the swap), a Bell-to-Bell outer product, or a tensor with a rank-one
flattening across one of its four qubit legs.

The singular cases use the source and range projections. Sandwiching a
rank-one matrix between Bell supports gives the outer product explicitly.
The four leg flattenings are `2 × 8` matrices. Compactness and the
Jacobian criterion give finiteness and regularity of the invertible
solution rays.
-/

namespace AdditiveDichotomyRebuild.SingularTensorCover

open GateSemantics TensorMonomialReflection TensorFrameReflection
open ReplicaTensorEquations SingularUnarySolutions InvertibleUnarySolutions
open TwoReplicaUnitaryRigidity SingularTensorProjectors SingularProjectorClassification
open TensorSolutionSupportProjections ProjectorRealignmentExclusions
open TwoReplicaUniversalUnitary TwoReplicaUniversalInvertible TwoReplicaProjectiveJacobian
open ProjectiveIsolationFromJacobian FiniteUnarySymmetry TensorSolutionFlows
open QubitLegFlattenings (Leg flatten RankOneLegLocus bellCross)
open scoped BigOperators Matrix Topology Matrix.Norms.Elementwise
set_option backward.isDefEq.respectTransparency false

noncomputable section

/-! ## Coordinates of the actual supports -/

theorem encodePairMatrix_injective : Function.Injective encodePairMatrix := by
  intro A B h
  simpa only [decode_encodePairMatrix] using congrArg decodePairMatrix h

@[simp] theorem encodePairMatrix_zero : encodePairMatrix 0 = 0 := rfl
@[simp] theorem encodePairMatrix_smul (c : ℂ) (A : PairMatrix) :
    encodePairMatrix (c • A) = c • encodePairMatrix A := rfl

theorem rank_encodePairMatrix (A : PairMatrix) : Matrix.rank (encodePairMatrix A) = Matrix.rank A :=
  Matrix.rank_submatrix A bitsTwoEquiv bitsTwoEquiv

theorem rank_decodePairMatrix (A : LocalMatrix 2) : Matrix.rank (decodePairMatrix A) = Matrix.rank A :=
  Matrix.rank_submatrix A bitsTwoEquiv.symm bitsTwoEquiv.symm

/-- The actual orthogonal output support, in pair coordinates. -/
def outputSupport (A : PairMatrix) : PairMatrix :=
  decodePairMatrix (rangeProjection (encodePairMatrix A))

/-- The actual orthogonal input support, in pair coordinates. -/
def inputSupport (A : PairMatrix) : PairMatrix :=
  decodePairMatrix (sourceProjection (encodePairMatrix A))

@[simp] theorem encode_outputSupport (A : PairMatrix) :
    encodePairMatrix (outputSupport A) = rangeProjection (encodePairMatrix A) :=
  encode_decodePairMatrix _

@[simp] theorem encode_inputSupport (A : PairMatrix) :
    encodePairMatrix (inputSupport A) = sourceProjection (encodePairMatrix A) :=
  encode_decodePairMatrix _

theorem outputSupport_orthogonal (A : PairMatrix) : OrthogonalProjector (outputSupport A) := by
  constructor
  · apply encodePairMatrix_injective
    rw [encodePairMatrix_adjoint, encode_outputSupport, rangeProjection_conjTranspose]
  · apply encodePairMatrix_injective
    rw [encodePairMatrix_mul, encode_outputSupport, rangeProjection_idempotent]

theorem inputSupport_orthogonal (A : PairMatrix) : OrthogonalProjector (inputSupport A) := by
  constructor
  · apply encodePairMatrix_injective
    rw [encodePairMatrix_adjoint, encode_inputSupport, sourceProjection_conjTranspose]
  · apply encodePairMatrix_injective
    rw [encodePairMatrix_mul, encode_inputSupport, sourceProjection_idempotent]

theorem outputSupport_mul (A : PairMatrix) : outputSupport A * A = A := by
  apply encodePairMatrix_injective
  rw [encodePairMatrix_mul, encode_outputSupport, rangeProjection_mul]

theorem mul_inputSupport (A : PairMatrix) : A * inputSupport A = A := by
  apply encodePairMatrix_injective
  rw [encodePairMatrix_mul, encode_inputSupport, mul_sourceProjection]

@[simp] theorem outputSupport_rank (A : PairMatrix) :
    Matrix.rank (outputSupport A) = Matrix.rank A := by
  rw [outputSupport, rank_decodePairMatrix, rangeProjection_rank, rank_encodePairMatrix]

@[simp] theorem inputSupport_rank (A : PairMatrix) :
    Matrix.rank (inputSupport A) = Matrix.rank A := by
  rw [inputSupport, rank_decodePairMatrix, sourceProjection_rank, rank_encodePairMatrix]

theorem native_outputSupport {G : GateLibrary} {A : PairMatrix}
    (hN : NativeTensorEquations G 2 (encodePairMatrix A)) :
    NativeTensorEquations G 2 (encodePairMatrix (outputSupport A)) := by
  rw [encode_outputSupport]
  exact native_rangeProjection hN

theorem native_inputSupport {G : GateLibrary} {A : PairMatrix}
    (hN : NativeTensorEquations G 2 (encodePairMatrix A)) :
    NativeTensorEquations G 2 (encodePairMatrix (inputSupport A)) := by
  rw [encode_inputSupport]
  exact native_sourceProjection hN

/-! ## Literal support identities give one-qubit flattening rank one -/

theorem firstLift_support_flatten_rank {A : PairMatrix} {v : UnaryState}
    (h : firstLift (rayProjector v) * A = A) :
    Matrix.rank (flatten A .outputFirst) ≤ 1 := by
  apply QubitLegFlattenings.first_output_support_rank (v := v)
  intro a j b
  obtain ⟨c, hc⟩ := firstLift_rayProjector_range v (fun z => A z (j,b))
  refine ⟨c a, ?_⟩
  intro i
  have he := congrArg (fun M : PairMatrix => M (i,a) (j,b)) h
  exact he.symm.trans (hc i a)

theorem secondLift_mulVec_slice (V : UnaryMatrix) (y : Bit × Bit → ℂ) (a i : Bit) :
    (secondLift V).mulVec y (a,i) = V.mulVec (fun j => y (a,j)) i := by
  simp [secondLift, TwoReplicaUnitaryRigidity.pairTensor, Matrix.mulVec,
    dotProduct, Fintype.sum_prod_type, Matrix.one_apply]

theorem secondLift_support_flatten_rank {A : PairMatrix} {v : UnaryState}
    (h : secondLift (rayProjector v) * A = A) :
    Matrix.rank (flatten A .outputSecond) ≤ 1 := by
  apply QubitLegFlattenings.second_output_support_rank (v := v)
  intro a j b
  refine ⟨(hermitianPair v v)⁻¹ * hermitianPair v (fun i => A (a,i) (j,b)), ?_⟩
  intro i
  have he := congrArg (fun M : PairMatrix => M (a,i) (j,b)) h
  change (secondLift (rayProjector v)).mulVec (fun z => A z (j,b)) (a,i) = _ at he
  rw [secondLift_mulVec_slice, rayProjector_mulVec] at he
  exact he.symm

theorem product_support_firstLift {v w : UnaryState} (hv : v ≠ 0) :
    firstLift (rayProjector v) *
      TwoReplicaUnitaryRigidity.pairTensor (rayProjector v) (rayProjector w) =
      TwoReplicaUnitaryRigidity.pairTensor (rayProjector v) (rayProjector w) := by
  rw [firstLift, TwoReplicaUnitaryRigidity.pairTensor_mul, rayProjector_idempotent hv, one_mul]

theorem product_outputSupport_flatten {A : PairMatrix} {v w : UnaryState}
    (hv : v ≠ 0) (h : outputSupport A =
      TwoReplicaUnitaryRigidity.pairTensor (rayProjector v) (rayProjector w)) :
    RankOneLegLocus A := by
  refine ⟨.outputFirst, firstLift_support_flatten_rank (v := v) ?_⟩
  calc
    firstLift (rayProjector v) * A =
        firstLift (rayProjector v) * (outputSupport A * A) := by rw [outputSupport_mul]
    _ = A := by rw [← mul_assoc, h, product_support_firstLift hv, ← h, outputSupport_mul]

theorem product_inputSupport_flatten {A : PairMatrix} {v w : UnaryState}
    (hv : v ≠ 0) (h : inputSupport A =
      TwoReplicaUnitaryRigidity.pairTensor (rayProjector v) (rayProjector w)) :
    RankOneLegLocus A := by
  refine ⟨.inputFirst, ?_⟩
  rw [QubitLegFlattenings.input_first_rank_adjoint]
  apply firstLift_support_flatten_rank (v := v)
  have he := congrArg Matrix.conjTranspose (mul_inputSupport A)
  have hs : inputSupport A * A.conjTranspose = A.conjTranspose := by
    simpa only [Matrix.conjTranspose_mul, (inputSupport_orthogonal A).1] using he
  calc
    firstLift (rayProjector v) * A.conjTranspose =
        firstLift (rayProjector v) * (inputSupport A * A.conjTranspose) := by rw [hs]
    _ = A.conjTranspose := by rw [← mul_assoc, h, product_support_firstLift hv, ← h, hs]

/-! ## The actual rank-two and rank-three solution branches -/

theorem rank_two_native_flatten {G : GateLibrary}
    (hf : ProjectiveTower.AllWidthsProjectivelyFinite G)
    (hm : ¬ SatisfiesMonomialCondition G) {A : PairMatrix}
    (hr : Matrix.rank A = 2) (hN : NativeTensorEquations G 2 (encodePairMatrix A)) :
    RankOneLegLocus A := by
  rcases residual_rank_two_classification hf hm (outputSupport_orthogonal A)
    (by rw [outputSupport_rank, hr]) (native_outputSupport hN) with
    ⟨v, hv, he⟩ | ⟨v, hv, he⟩
  · exact ⟨.outputFirst, firstLift_support_flatten_rank (by rw [← he]; exact outputSupport_mul A)⟩
  · exact ⟨.outputSecond, secondLift_support_flatten_rank (by rw [← he]; exact outputSupport_mul A)⟩

theorem rank_three_native_impossible {G : GateLibrary}
    (hf : ProjectiveTower.AllWidthsProjectivelyFinite G)
    (hm : ¬ SatisfiesMonomialCondition G) (hp : ¬ SatisfiesProductCondition G)
    {A : PairMatrix} (hr : Matrix.rank A = 3)
    (hN : NativeTensorEquations G 2 (encodePairMatrix A)) : False :=
  residual_rank_three_impossible hf hm hp (outputSupport_orthogonal A)
    (by rw [outputSupport_rank, hr]) (native_outputSupport hN)

/-! ## Rank one: actual Bell input and output supports give an outer product -/

/-- An actual scalar multiple of |vec(B)><vec(C)| with unitary form matrices. -/
def BellToBell (A : PairMatrix) : Prop :=
  ∃ c : ℂ, c ≠ 0 ∧ ∃ B C : UnaryMatrix,
    IsUnitary B ∧ IsUnitary C ∧ A = c • bellCross B C

/-- The coefficient is the actual contraction <vec(B)|A|vec(C)>/4. -/
def bellSandwichCoefficient (A : PairMatrix) (B C : UnaryMatrix) : ℂ :=
  (1 / 4 : ℂ) * ∑ i : Bit × Bit, ∑ j : Bit × Bit,
    star (B i.1 i.2) * A i j * C j.1 j.2

theorem bell_projector_sandwich (A : PairMatrix) (B C : UnaryMatrix) :
    bellProjector B * A * bellProjector C = bellSandwichCoefficient A B C • bellCross B C := by
  exact QubitLegFlattenings.normalizedBellProjector_sandwich A B C

theorem bell_supports_are_bellToBell {A : PairMatrix} (hA : A ≠ 0)
    {B C : UnaryMatrix} (hB : IsUnitary B) (hC : IsUnitary C)
    (hout : outputSupport A = bellProjector B) (hin : inputSupport A = bellProjector C) :
    BellToBell A := by
  have he : A = bellSandwichCoefficient A B C • bellCross B C := by
    rw [← bell_projector_sandwich, ← hout, ← hin, outputSupport_mul, mul_inputSupport]
  refine ⟨bellSandwichCoefficient A B C, ?_, B, C, hB, hC, he⟩
  intro hz
  exact hA (by simpa only [hz, zero_smul] using he)

theorem rank_one_native_cover {G : GateLibrary}
    (hf : ProjectiveTower.AllWidthsProjectivelyFinite G)
    (hm : ¬ SatisfiesMonomialCondition G) {A : PairMatrix}
    (hA : A ≠ 0) (hr : Matrix.rank A = 1)
    (hN : NativeTensorEquations G 2 (encodePairMatrix A)) :
    BellToBell A ∨ RankOneLegLocus A := by
  rcases residual_rank_one_projector_alternatives hf hm (outputSupport_orthogonal A)
    (by rw [outputSupport_rank, hr]) (native_outputSupport hN) with
    ⟨v, w, hv, hw, he⟩ | ⟨B, hB, hout⟩
  · exact Or.inr (product_outputSupport_flatten hv.1 he)
  · rcases residual_rank_one_projector_alternatives hf hm (inputSupport_orthogonal A)
      (by rw [inputSupport_rank, hr]) (native_inputSupport hN) with
      ⟨v, w, hv, hw, he⟩ | ⟨C, hC, hin⟩
    · exact Or.inr (product_inputSupport_flatten hv.1 he)
    · exact Or.inl (bell_supports_are_bellToBell hA hB hC hout hin)

/-! ## Cover of every nonzero native matrix, without a classification oracle -/

/-- Literal product-unitary or product-unitary followed by the actual SWAP. -/
def ScalarProductSwap (A : PairMatrix) : Prop :=
  ∃ c : ℂ, c ≠ 0 ∧ ∃ U V : UnaryMatrix, IsUnitary U ∧ IsUnitary V ∧
    (A = c • TwoReplicaUnitaryRigidity.pairTensor U V ∨
     A = c • (TwoReplicaUnitaryRigidity.pairTensor U V * localSwap))

theorem invertible_native_scalarProductSwap {G : GateLibrary}
    (hf : ProjectiveTower.AllWidthsProjectivelyFinite G)
    (hp : ¬ SatisfiesProductCondition G) (hm : ¬ SatisfiesMonomialCondition G)
    {A : PairMatrix} (hA : IsUnit A)
    (hN : NativeTensorEquations G 2 (encodePairMatrix A)) : ScalarProductSwap A := by
  have hu : IsUnit (encodePairMatrix A) := (reindex_isUnit_iff bitsTwoEquiv A).mpr hA
  obtain ⟨c, hc, U, V, hU, hV, he⟩ := invertible_native_two_replica_classification
    (noUnaryConservation_of_not_monomial hf hm) hp hm hu hN
  refine ⟨c, hc, U, V, hU, hV, ?_⟩
  rcases he with he | he
  · exact Or.inl (encodePairMatrix_injective he)
  · exact Or.inr (encodePairMatrix_injective he)

theorem isUnit_of_pair_rank_four {A : PairMatrix} (hr : Matrix.rank A = 4) : IsUnit A := by
  apply Matrix.mulVec_surjective_iff_isUnit.mp
  apply Matrix.mulVec_surjective_iff_rank_eq_card.mpr
  simpa [Bit] using hr

/-- Source rank-stratified coverage, for the actual native equations and
all nonzero 4 by 4 matrices. No finite-zero-set, Jacobian, or classification
hypothesis appears. The three alternatives are concretely defined above. -/
theorem residual_native_rank_stratified_cover {G : GateLibrary}
    (hf : ProjectiveTower.AllWidthsProjectivelyFinite G)
    (hp : ¬ SatisfiesProductCondition G) (hm : ¬ SatisfiesMonomialCondition G)
    {A : PairMatrix} (hA : A ≠ 0)
    (hN : NativeTensorEquations G 2 (encodePairMatrix A)) :
    ScalarProductSwap A ∨ BellToBell A ∨ RankOneLegLocus A := by
  by_cases hu : IsUnit A
  · exact Or.inl (invertible_native_scalarProductSwap hf hp hm hu hN)
  · have hrpos := QubitLegFlattenings.rank_pos_of_ne_zero hA
    have hrle : Matrix.rank A ≤ 4 := Matrix.rank_le_card_height A
    have hrne : Matrix.rank A ≠ 4 := fun h => hu (isUnit_of_pair_rank_four h)
    have hr : Matrix.rank A = 1 ∨ Matrix.rank A = 2 ∨ Matrix.rank A = 3 := by omega
    rcases hr with hr | hr | hr
    · exact Or.inr (rank_one_native_cover hf hm hA hr hN)
    · exact Or.inr (Or.inr (rank_two_native_flatten hf hm hr hN))
    · exact (rank_three_native_impossible hf hm hp hr hN).elim

/-- The same cover directly on the existing Bits 2 native-matrix domain. -/
theorem residual_native_cover {G : GateLibrary}
    (hf : ProjectiveTower.AllWidthsProjectivelyFinite G)
    (hp : ¬ SatisfiesProductCondition G) (hm : ¬ SatisfiesMonomialCondition G)
    {A : LocalMatrix 2} (hA : A ≠ 0) (hN : NativeTensorEquations G 2 A) :
    ScalarProductSwap (decodePairMatrix A) ∨ BellToBell (decodePairMatrix A) ∨
      RankOneLegLocus (decodePairMatrix A) := by
  apply residual_native_rank_stratified_cover hf hp hm
  · intro hz
    apply hA
    have he := congrArg encodePairMatrix hz
    simpa using he
  · simpa only [encode_decodePairMatrix] using hN

/-! ## Actual disjointness from all four closed determinantal varieties -/

theorem pairTensor_unitary {U V : UnaryMatrix} (hU : IsUnitary U) (hV : IsUnitary V) :
    IsUnitary (TwoReplicaUnitaryRigidity.pairTensor U V) := by
  constructor <;> rw [TwoReplicaUnitaryRigidity.pairTensor_adjoint,
    TwoReplicaUnitaryRigidity.pairTensor_mul]
  · rw [hU.1, hV.1, TwoReplicaUnitaryRigidity.pairTensor_one]
  · rw [hU.2, hV.2, TwoReplicaUnitaryRigidity.pairTensor_one]


theorem scalarProductSwap_rank_four {A : PairMatrix} (hA : ScalarProductSwap A) :
    Matrix.rank A = 4 := by
  obtain ⟨c, hc, U, V, hU, hV, he⟩ := hA
  have ht := pairTensor_unitary hU hV
  have rank_of_unitary (W : PairMatrix) (hW : IsUnitary W) : Matrix.rank W = 4 := by
    have hu : IsUnit W := ⟨⟨W, W.conjTranspose, hW.2, hW.1⟩, rfl⟩
    exact Matrix.rank_of_isUnit W hu
  rcases he with rfl | rfl
  · rw [Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hc)]
    exact rank_of_unitary _ ht
  · rw [Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hc)]
    exact rank_of_unitary _ (ht.mul localSwap_unitary)

theorem bellToBell_rank_one {A : PairMatrix} (hA : BellToBell A) : Matrix.rank A = 1 := by
  obtain ⟨c, hc, B, C, hB, hC, rfl⟩ := hA
  rw [Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hc)]
  exact QubitLegFlattenings.bellCross_rank_one hB.2 hC.2

theorem scalarProductSwap_not_bellToBell {A : PairMatrix} (hA : ScalarProductSwap A) :
    ¬ BellToBell A := by
  intro hB
  have h4 := scalarProductSwap_rank_four hA
  have h1 := bellToBell_rank_one hB
  omega

theorem scalarProductSwap_disjoint {A : PairMatrix} (hA : ScalarProductSwap A) :
    ¬ RankOneLegLocus A := by
  obtain ⟨c, hc, U, V, hU, hV, he⟩ := hA
  have ht := pairTensor_unitary hU hV
  rcases he with rfl | rfl
  · exact QubitLegFlattenings.scalar_unitary_disjoint hc ht.1 ht.2
  · have hs := ht.mul localSwap_unitary
    exact QubitLegFlattenings.scalar_unitary_disjoint hc hs.1 hs.2

theorem bellToBell_disjoint {A : PairMatrix} (hA : BellToBell A) : ¬ RankOneLegLocus A := by
  obtain ⟨c, hc, B, C, hB, hC, rfl⟩ := hA
  exact QubitLegFlattenings.scalar_bellCross_disjoint hc hB.1 hB.2 hC.1 hC.2

/-- At a nonzero native matrix outside the two listed strata, at least one
of the four actual flattening ranks is exactly one, not merely at most one. -/
theorem residual_other_native_has_rank_one_leg {G : GateLibrary}
    (hf : ProjectiveTower.AllWidthsProjectivelyFinite G)
    (hp : ¬ SatisfiesProductCondition G) (hm : ¬ SatisfiesMonomialCondition G)
    {A : PairMatrix} (hA : A ≠ 0) (hN : NativeTensorEquations G 2 (encodePairMatrix A))
    (hprod : ¬ ScalarProductSwap A) (hbell : ¬ BellToBell A) :
    ∃ leg : Leg, Matrix.rank (flatten A leg) = 1 := by
  apply (QubitLegFlattenings.rankOneLegLocus_iff hA).mp
  exact ((residual_native_rank_stratified_cover hf hp hm hA hN).resolve_left hprod).resolve_left hbell

/-! ## Finite actual projective rays in the invertible stratum -/

/-- The projective point is the actual one-dimensional complex matrix span.
This needs no substitute quotient and no topology on the set of spans. -/
def matrixRay {t : ℕ} (A : LocalMatrix t) : Submodule ℂ (LocalMatrix t) :=
  Submodule.span ℂ {A}

theorem matrixRay_smul {t : ℕ} {c : ℂ} (hc : c ≠ 0) (A : LocalMatrix t) :
    matrixRay (c • A) = matrixRay A :=
  Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hc) A

def unitaryNativeRay (G : GateLibrary) (A : UnitaryNativeSolution G 2) :
    Submodule ℂ (LocalMatrix 2) := matrixRay A.val

theorem unitaryNativeRay_locallyConstant {G : GateLibrary}
    (hf : ProjectiveTower.AllWidthsProjectivelyFinite G)
    (hp : ¬ SatisfiesProductCondition G) (hm : ¬ SatisfiesMonomialCondition G) :
    IsLocallyConstant (unitaryNativeRay G) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro A
  have he := residual_two_replica_invertible_eventually_scalar hf hp hm
    (toMatrixUnit A.val A.property.1).isUnit A.property.2
  have ht : Filter.Tendsto (Subtype.val : UnitaryNativeSolution G 2 → LocalMatrix 2)
      (𝓝 A) (𝓝 A.val) := continuous_subtype_val.continuousAt
  filter_upwards [ht.eventually he] with B hB
  obtain ⟨c, hc, hBA⟩ := hB B.property.2
  change matrixRay B.val = matrixRay A.val
  rw [hBA, matrixRay_smul hc, toMatrixUnit_val]

/-- Exactly the actual projective rays of invertible native solutions. -/
def invertibleNativeRays (G : GateLibrary) : Set (Submodule ℂ (LocalMatrix 2)) :=
  {L | ∃ A : LocalMatrix 2, IsUnit A ∧ NativeTensorEquations G 2 A ∧ L = matrixRay A}

theorem range_unitaryNativeRay {G : GateLibrary}
    (hf : ProjectiveTower.AllWidthsProjectivelyFinite G)
    (hp : ¬ SatisfiesProductCondition G) (hm : ¬ SatisfiesMonomialCondition G) :
    Set.range (unitaryNativeRay G) = invertibleNativeRays G := by
  ext L
  constructor
  · rintro ⟨A, rfl⟩
    exact ⟨A.val, (toMatrixUnit A.val A.property.1).isUnit, A.property.2, rfl⟩
  · rintro ⟨A, hA, hN, rfl⟩
    obtain ⟨c, hc, W, hW, hWN, he⟩ := invertible_native_two_replica_scalar_unitary
      (noUnaryConservation_of_not_monomial hf hm) hp hm hA hN
    refine ⟨⟨W, hW, hWN⟩, ?_⟩
    change matrixRay W = matrixRay A
    rw [he, matrixRay_smul hc]

/-- Genuine finiteness: compact unitary representatives and derived
projective Jacobian injectivity give a locally constant map with finite
range. No finiteness premise is imposed on this t=2 matrix solution set. -/
theorem residual_invertibleNativeRays_finite {G : GateLibrary}
    (hf : ProjectiveTower.AllWidthsProjectivelyFinite G)
    (hp : ¬ SatisfiesProductCondition G) (hm : ¬ SatisfiesMonomialCondition G) :
    (invertibleNativeRays G).Finite := by
  rw [← range_unitaryNativeRay hf hp hm]
  exact (unitaryNativeRay_locallyConstant hf hp hm).range_finite

/-- The finite invertible stratum also has the actual source Jacobian
property at every representative, including nonunitary scalar multiples. -/
theorem residual_invertible_regular_finite {G : GateLibrary}
    (hf : ProjectiveTower.AllWidthsProjectivelyFinite G)
    (hp : ¬ SatisfiesProductCondition G) (hm : ¬ SatisfiesMonomialCondition G) :
    (invertibleNativeRays G).Finite ∧
      ∀ A : LocalMatrix 2, IsUnit A → NativeTensorEquations G 2 A →
        ∀ y x, A y x ≠ 0 → Function.Injective (chartJacobian G 2 A y x) := by
  refine ⟨residual_invertibleNativeRays_finite hf hp hm, ?_⟩
  intro A hA hN y x ha
  exact residual_two_replica_chartJacobian_injective hf hp hm hA hN ha

end
end AdditiveDichotomyRebuild.SingularTensorCover
