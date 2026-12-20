import AdditiveDichotomyRebuild.SingularTensorProjectors

/-!
# Two-replica projectors classified by marginal support

Assume the projective tower is finite and there is no common monomial frame.
A rank-one projector solution is either a product of projectors onto common
homogeneous eigenrays or a Bell projector. A rank-three solution is the
complement of a Bell projector. In rank two, the marginal supports distinguish
one-factor lifts from the case in which both partial traces are the identity.
-/

namespace AdditiveDichotomyRebuild.SingularProjectorClassification

open GateSemantics TensorMonomialReflection TensorFrameReflection
open ReplicaTensorEquations SingularUnarySolutions HomogeneousRayReflection
open TwoReplicaUnitaryRigidity SingularTensorProjectors
open scoped BigOperators Matrix

noncomputable section

/-! ## The normalized orthogonal projector of an actual nonzero vector -/

def rayProjector {ι : Type*} [Fintype ι] (v : ι → ℂ) : Matrix ι ι ℂ :=
  (hermitianPair v v)⁻¹ • outer v v

theorem coordinatePair_self_ne_zero {ι : Type*} [Fintype ι]
    {v : ι → ℂ} (hv : v ≠ 0) : hermitianPair v v ≠ 0 := by
  intro hz
  have he := congrArg Complex.re hz
  rw [hermitianPair_self_re, Complex.zero_re] at he
  exact hv ((stateNormSq_eq_zero_iff v).mp he)

theorem star_hermitianPair_self {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    star (hermitianPair v v) = hermitianPair v v := by
  simp only [hermitianPair, star_sum, star_mul, star_star]

theorem outer_self_square {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    outer v v * outer v v = hermitianPair v v • outer v v := by
  ext i j
  simp only [Matrix.mul_apply, outer, hermitianPair, Matrix.smul_apply,
    smul_eq_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k hk
  ring

theorem rayProjector_hermitian {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    (rayProjector v).conjTranspose = rayProjector v := by
  rw [rayProjector, Matrix.conjTranspose_smul, outer_conjTranspose,
    star_inv₀, star_hermitianPair_self]

theorem rayProjector_idempotent {ι : Type*} [Fintype ι]
    {v : ι → ℂ} (hv : v ≠ 0) : rayProjector v * rayProjector v = rayProjector v := by
  have hn := coordinatePair_self_ne_zero hv
  simp only [rayProjector, smul_mul_assoc, mul_smul_comm, outer_self_square, smul_smul]
  congr 1
  field_simp [hn]

theorem rayProjector_orthogonal {ι : Type*} [Fintype ι]
    {v : ι → ℂ} (hv : v ≠ 0) : OrthogonalProjector (rayProjector v) :=
  ⟨rayProjector_hermitian v, rayProjector_idempotent hv⟩

theorem rayProjector_mulVec {ι : Type*} [Fintype ι] (v x : ι → ℂ) :
    (rayProjector v).mulVec x =
      ((hermitianPair v v)⁻¹ * hermitianPair v x) • v := by
  rw [rayProjector, Matrix.smul_mulVec, outer_mulVec, smul_smul]

theorem rayProjector_fixes {ι : Type*} [Fintype ι]
    {v : ι → ℂ} (hv : v ≠ 0) (c : ℂ) :
    (rayProjector v).mulVec (c • v) = c • v := by
  rw [Matrix.mulVec_smul, rayProjector_mulVec,
    inv_mul_cancel₀ (coordinatePair_self_ne_zero hv), one_smul]

theorem firstLift_mulVec_slice (A : UnaryMatrix) (y : Bit × Bit → ℂ) (i b : Bit) :
    (firstLift A).mulVec y (i, b) = A.mulVec (fun j => y (j, b)) i := by
  simp [firstLift, TwoReplicaUnitaryRigidity.pairTensor, Matrix.mulVec,
    dotProduct, Fintype.sum_prod_type, Matrix.one_apply]

theorem firstLift_rayProjector_range (v : UnaryState) (y : Bit × Bit → ℂ) :
    ∃ a : Bit → ℂ, ∀ i b,
      (firstLift (rayProjector v)).mulVec y (i, b) = a b * v i := by
  refine ⟨fun b => (hermitianPair v v)⁻¹ * hermitianPair v (fun j => y (j, b)), ?_⟩
  intro i b
  rw [firstLift_mulVec_slice, rayProjector_mulVec]
  rfl

theorem firstLift_rayProjector_fixes {v : UnaryState} (hv : v ≠ 0)
    (a : Bit → ℂ) :
    (firstLift (rayProjector v)).mulVec (fun z : Bit × Bit => a z.2 * v z.1) =
      (fun z : Bit × Bit => a z.2 * v z.1) := by
  funext z
  rcases z with ⟨i, b⟩
  rw [firstLift_mulVec_slice]
  change (rayProjector v).mulVec (a b • v) i = (a b • v) i
  rw [rayProjector_fixes hv]

theorem firstLift_rayProjector_orthogonal {v : UnaryState} (hv : v ≠ 0) :
    OrthogonalProjector (firstLift (rayProjector v)) := by
  constructor
  · rw [← firstLift_adjoint, rayProjector_hermitian]
  · rw [← firstLift_mul, rayProjector_idempotent hv]

theorem firstLift_rayProjector_rank_le (v : UnaryState) :
    Matrix.rank (firstLift (rayProjector v)) ≤ 2 :=
  rank_le_two_of_range_in_first_ray (firstLift_rayProjector_range v)

theorem swapMatrix_firstLift (A : UnaryMatrix) : swapMatrix (firstLift A) = secondLift A := by
  change swapMatrix (ReplicaTensorEquations.pairTensor A (1 : UnaryMatrix)) =
    ReplicaTensorEquations.pairTensor (1 : UnaryMatrix) A
  exact swapMatrix_pairTensor _ _

/-! ## Rank comparison turns actual range inclusion into equality -/

theorem projector_fixes_range {ι : Type*} [Fintype ι]
    {P : Matrix ι ι ℂ} (hP : P * P = P)
    {x : ι → ℂ} (hx : x ∈ Set.range P.mulVec) : P.mulVec x = x := by
  obtain ⟨y, rfl⟩ := hx
  rw [Matrix.mulVec_mulVec, hP]

/-- Orthogonal projectors with equal actual matrix-action ranges are equal. -/
theorem orthogonalProjectors_eq_of_range_eq {ι : Type*} [Fintype ι]
    {P Q : Matrix ι ι ℂ} (hP : OrthogonalProjector P) (hQ : OrthogonalProjector Q)
    (h : Set.range P.mulVec = Set.range Q.mulVec) : P = Q := by
  have hPQ : P * Q = Q := by
    apply Matrix.mulVec_injective
    funext x
    rw [← Matrix.mulVec_mulVec]
    apply projector_fixes_range hP.2
    rw [h]
    exact ⟨x, rfl⟩
  have hQP : Q * P = P := by
    apply Matrix.mulVec_injective
    funext x
    rw [← Matrix.mulVec_mulVec]
    apply projector_fixes_range hQ.2
    rw [← h]
    exact ⟨x, rfl⟩
  have he := congrArg Matrix.conjTranspose hPQ
  have he' : Q * P = Q := by
    simpa only [Matrix.conjTranspose_mul, hP.1, hQ.1] using he
  exact hQP.symm.trans he'

/-- The dimensions are the actual Matrix.rank values; no range-dimension
or classification certificate is supplied. -/
theorem orthogonalProjectors_eq_of_range_subset_of_rank_le
    {ι : Type*} [Fintype ι] {P Q : Matrix ι ι ℂ}
    (hP : OrthogonalProjector P) (hQ : OrthogonalProjector Q)
    (h : Set.range P.mulVec ⊆ Set.range Q.mulVec) (hr : Matrix.rank Q ≤ Matrix.rank P) :
    P = Q := by
  have he : LinearMap.range P.mulVecLin = LinearMap.range Q.mulVecLin :=
    Submodule.eq_of_le_of_finrank_le h hr
  apply orthogonalProjectors_eq_of_range_eq hP hQ
  exact congrArg (fun S : Submodule ℂ (ι → ℂ) => (S : Set (ι → ℂ))) he

/-- The exact rank-two conclusion from a ray-supported actual range. -/
theorem rank_two_projector_eq_firstLift {P : PairMatrix}
    (hP : OrthogonalProjector P) (hr : Matrix.rank P = 2)
    {v : UnaryState} (hv : v ≠ 0)
    (hrange : ∀ y : Bit × Bit → ℂ, ∃ a : Bit → ℂ,
      ∀ i b, P.mulVec y (i, b) = a b * v i) :
    P = firstLift (rayProjector v) := by
  apply orthogonalProjectors_eq_of_range_subset_of_rank_le hP
    (firstLift_rayProjector_orthogonal hv)
  · rintro x ⟨y, rfl⟩
    obtain ⟨a, ha⟩ := hrange y
    have he : P.mulVec y = fun z : Bit × Bit => a z.2 * v z.1 := by
      funext z
      exact ha z.1 z.2
    refine ⟨P.mulVec y, ?_⟩
    rw [he, firstLift_rayProjector_fixes hv]
  · rw [hr]
    exact firstLift_rayProjector_rank_le v

/-! ## Trace is derived from actual idempotence and actual matrix rank -/

theorem trace_eq_rank_of_projector {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℂ} (hP : OrthogonalProjector P) :
    Matrix.trace P = (Matrix.rank P : ℂ) := by
  have hi : IsIdempotentElem P.mulVecLin := by
    change P.mulVecLin.comp P.mulVecLin = P.mulVecLin
    rw [← Matrix.mulVecLin_mul, hP.2]
  have hp : LinearMap.IsProj (LinearMap.range P.mulVecLin) P.mulVecLin :=
    LinearMap.IsIdempotentElem.isProj_range _ hi
  have ht : LinearMap.trace ℂ (ι → ℂ) P.toLin' =
      (Module.finrank ℂ (LinearMap.range P.mulVecLin) : ℂ) := LinearMap.IsProj.trace hp
  rw [Matrix.trace_toLin'_eq] at ht
  exact ht

theorem scalar_partialTrace_value {P : PairMatrix} {c : ℂ}
    (hP : OrthogonalProjector P) (hc : partialTrace P = c • (1 : UnaryMatrix)) :
    c = (Matrix.rank P : ℂ) / 2 := by
  have ht := trace_partialTrace P
  rw [hc, trace_eq_rank_of_projector hP] at ht
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.smul_apply,
    smul_eq_mul, Matrix.one_apply, ite_true, mul_one] at ht
  linear_combination ht / 2

/-! ## Rank-one projectors yield actual vectors, not supplied Schmidt data -/

theorem rank_one_projector_is_ray {ι : Type*} [Fintype ι]
    {P : Matrix ι ι ℂ} (hP : OrthogonalProjector P) (hr : Matrix.rank P = 1) :
    ∃ v : ι → ℂ, v ≠ 0 ∧ P = rayProjector v := by
  let S := LinearMap.range P.mulVecLin
  have hdim : Module.finrank ℂ S = 1 := hr
  obtain ⟨v, hv, hspan⟩ := finrank_eq_one_iff'.mp hdim
  have hv0 : (v : ι → ℂ) ≠ 0 := by
    intro hz
    apply hv
    exact Subtype.ext hz
  refine ⟨v, hv0, ?_⟩
  apply orthogonalProjectors_eq_of_range_eq hP (rayProjector_orthogonal hv0)
  ext x
  constructor
  · intro hx
    have hxS : x ∈ S := hx
    obtain ⟨c, hc⟩ := hspan ⟨x, hxS⟩
    have he : c • (v : ι → ℂ) = x := congrArg Subtype.val hc
    refine ⟨x, ?_⟩
    rw [← he, rayProjector_fixes hv0]
  · rintro ⟨y, rfl⟩
    rw [rayProjector_mulVec]
    exact S.smul_mem _ v.property

theorem trace_rayProjector {ι : Type*} [Fintype ι]
    {v : ι → ℂ} (hv : v ≠ 0) : Matrix.trace (rayProjector v) = 1 := by
  have ho : Matrix.trace (outer v v) = hermitianPair v v := by
    simp only [Matrix.trace, Matrix.diag, outer, hermitianPair]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [rayProjector, Matrix.trace_smul, ho]
  exact inv_mul_cancel₀ (coordinatePair_self_ne_zero hv)

def pairVector (v w : UnaryState) : Bit × Bit → ℂ := fun z => v z.1 * w z.2

theorem pairVector_ne_zero {v w : UnaryState} (hv : v ≠ 0) (hw : w ≠ 0) :
    pairVector v w ≠ 0 := by
  obtain ⟨i, hi⟩ := exists_nonzero_coordinate hv
  obtain ⟨j, hj⟩ := exists_nonzero_coordinate hw
  intro hz
  exact mul_ne_zero hi hj (congrFun hz (i, j))

theorem hermitianPair_pairVector (v w : UnaryState) :
    hermitianPair (pairVector v w) (pairVector v w) =
      hermitianPair v v * hermitianPair w w := by
  simp [hermitianPair, pairVector, Fintype.sum_prod_type, Fin.sum_univ_two, star_mul]
  ring

theorem rayProjector_pairVector (v w : UnaryState) :
    rayProjector (pairVector v w) =
      TwoReplicaUnitaryRigidity.pairTensor (rayProjector v) (rayProjector w) := by
  ext i j
  simp only [rayProjector, hermitianPair_pairVector, mul_inv_rev,
    Matrix.smul_apply, smul_eq_mul, outer, pairVector,
    TwoReplicaUnitaryRigidity.pairTensor, star_mul]
  ring

theorem partialTrace_rayProduct {v w : UnaryState} (hw : w ≠ 0) :
    partialTrace (TwoReplicaUnitaryRigidity.pairTensor
      (rayProjector v) (rayProjector w)) = rayProjector v := by
  change partialTrace (ReplicaTensorEquations.pairTensor
    (rayProjector v) (rayProjector w)) = _
  rw [partialTrace_pairTensor, trace_rayProjector hw, one_smul]

theorem secondPartialTrace_rayProduct {v w : UnaryState} (hv : v ≠ 0) :
    secondPartialTrace (TwoReplicaUnitaryRigidity.pairTensor
      (rayProjector v) (rayProjector w)) = rayProjector w := by
  change partialTrace (swapMatrix (ReplicaTensorEquations.pairTensor
    (rayProjector v) (rayProjector w))) = _
  rw [swapMatrix_pairTensor]
  exact partialTrace_rayProduct hv

/-- A rank-one projector whose actual range lies in a first-factor ray
is an exact tensor product of two normalized unary orthogonal projectors. -/
theorem rank_one_supported_projector_is_product {P : PairMatrix}
    (hP : OrthogonalProjector P) (hr : Matrix.rank P = 1)
    {v : UnaryState} (hv : v ≠ 0)
    (hrange : ∀ y : Bit × Bit → ℂ, ∃ a : Bit → ℂ,
      ∀ i b, P.mulVec y (i, b) = a b * v i) :
    ∃ w : UnaryState, w ≠ 0 ∧ P =
      TwoReplicaUnitaryRigidity.pairTensor (rayProjector v) (rayProjector w) := by
  obtain ⟨ψ, hψ, hPψ⟩ := rank_one_projector_is_ray hP hr
  obtain ⟨w, hw⟩ := hrange ψ
  have hψw : ψ = pairVector v w := by
    funext z
    have he := hw z.1 z.2
    rw [hPψ] at he
    have hfix : (rayProjector ψ).mulVec ψ = ψ := by
      simpa only [one_smul] using rayProjector_fixes hψ (1 : ℂ)
    rw [hfix] at he
    exact he.trans (mul_comm _ _)
  have hw0 : w ≠ 0 := by
    intro hz
    apply hψ
    rw [hψw, hz]
    funext z
    simp [pairVector]
  exact ⟨w, hw0, by rw [hPψ, hψw, rayProjector_pairVector]⟩

/-! ## Scalar marginal gives an actual unitary Bell form -/

def vectorize (B : UnaryMatrix) : Bit × Bit → ℂ := fun z => B z.1 z.2

def coefficientMatrix (ψ : Bit × Bit → ℂ) : UnaryMatrix :=
  Matrix.of (fun i j => ψ (i, j))

def bellProjector (B : UnaryMatrix) : PairMatrix :=
  ((1 : ℂ) / 2) • outer (vectorize B) (vectorize B)

theorem hermitianPair_self_eq_real {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    hermitianPair v v = (stateNormSq v : ℂ) := by
  have hi := congrArg Complex.im (star_hermitianPair_self v)
  simp only [Complex.star_def, Complex.conj_im] at hi
  apply Complex.ext
  · exact hermitianPair_self_re v
  · simp only [Complex.ofReal_im]
    linarith

theorem partialTrace_rayProjector (ψ : Bit × Bit → ℂ) :
    partialTrace (rayProjector ψ) = (hermitianPair ψ ψ)⁻¹ •
      (coefficientMatrix ψ * (coefficientMatrix ψ).conjTranspose) := by
  ext i j
  simp only [partialTrace, rayProjector, outer, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_apply, coefficientMatrix, Matrix.of_apply, Matrix.conjTranspose_apply,
    Finset.mul_sum]

/-- This constructs the unary unitary B in |vec(B)><vec(B)|/2 directly
from the actual vector entries. No Schmidt decomposition is invoked. -/
theorem scalar_marginal_ray_is_bell {ψ : Bit × Bit → ℂ} (hψ : ψ ≠ 0)
    (hm : partialTrace (rayProjector ψ) = ((1 : ℂ) / 2) • (1 : UnaryMatrix)) :
    ∃ B : UnaryMatrix, IsUnitary B ∧ rayProjector ψ = bellProjector B := by
  let s : ℝ := stateNormSq ψ
  have hs : 0 < s := lt_of_le_of_ne (stateNormSq_nonneg ψ)
    (Ne.symm (fun h => hψ ((stateNormSq_eq_zero_iff ψ).mp h)))
  have hs0 : (s : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hs)
  have hnorm : hermitianPair ψ ψ = (s : ℂ) := hermitianPair_self_eq_real ψ
  let c : ℂ := Real.sqrt (2 / s)
  have hcs : star c = c := by simp [c]
  have hsq : c * c = (2 : ℂ) / (s : ℂ) := by
    dsimp [c]
    exact_mod_cast (Real.mul_self_sqrt (le_of_lt (div_pos (by norm_num) hs)))
  let M := coefficientMatrix ψ
  have hMM : M * M.conjTranspose = ((s : ℂ) * (1 / 2)) • (1 : UnaryMatrix) := by
    rw [partialTrace_rayProjector, hnorm] at hm
    have he := congrArg (fun A : UnaryMatrix => (s : ℂ) • A) hm
    simpa only [smul_smul, mul_inv_cancel₀ hs0, one_smul] using he
  let B : UnaryMatrix := c • M
  have hBB : B * B.conjTranspose = 1 := by
    dsimp [B]
    rw [Matrix.conjTranspose_smul, hcs, smul_mul_assoc, mul_smul_comm,
      smul_smul, hMM, smul_smul]
    have hc : c * c * ((s : ℂ) * (1 / 2)) = 1 := by
      rw [hsq]
      field_simp
    rw [hc, one_smul]
  have hB : IsUnitary B := ⟨mul_eq_one_comm.mp hBB, hBB⟩
  refine ⟨B, hB, ?_⟩
  have he : bellProjector B = ((1 / 2 : ℂ) * (c * c)) • outer ψ ψ := by
    ext i j
    simp only [bellProjector, vectorize, B, M, coefficientMatrix, Matrix.of_apply,
      outer, Matrix.smul_apply, smul_eq_mul, star_mul, hcs]
    ring
  rw [he, rayProjector, hnorm]
  have hc : (s : ℂ)⁻¹ = (1 / 2 : ℂ) * (c * c) := by
    rw [hsq]
    field_simp
  rw [hc]

theorem rank_one_scalar_marginal_is_bell {P : PairMatrix}
    (hP : OrthogonalProjector P) (hr : Matrix.rank P = 1)
    (hm : partialTrace P = ((1 : ℂ) / 2) • (1 : UnaryMatrix)) :
    ∃ B : UnaryMatrix, IsUnitary B ∧ P = bellProjector B := by
  obtain ⟨ψ, hψ, hPψ⟩ := rank_one_projector_is_ray hP hr
  rw [hPψ] at hm ⊢
  exact scalar_marginal_ray_is_bell hψ hm

/-! ## The actual rank-three complement, without a false closure claim -/

theorem complement_orthogonalProjector {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℂ} (hP : OrthogonalProjector P) : OrthogonalProjector (1 - P) := by
  constructor
  · rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hP.1]
  · calc
      (1 - P) * (1 - P) = 1 - P - P + P * P := by noncomm_ring
      _ = 1 - P := by rw [hP.2]; abel

theorem rank_complement_of_rank_three {P : PairMatrix}
    (hP : OrthogonalProjector P) (hr : Matrix.rank P = 3) :
    Matrix.rank (1 - P) = 1 := by
  have he := trace_eq_rank_of_projector (complement_orthogonalProjector hP)
  rw [Matrix.trace_sub, trace_eq_rank_of_projector hP, hr] at he
  have hc : Matrix.trace (1 : PairMatrix) = 4 := by
    simp [Matrix.trace_one, Bit]
  rw [hc] at he
  norm_num only at he
  exact_mod_cast he.symm

/-- The complement need not satisfy native tensor equations. Only its
derived orthogonal-projector, actual rank, and marginal identities are
used to identify its Bell form. -/
theorem rank_three_scalar_marginal_is_bell_complement {P : PairMatrix}
    (hP : OrthogonalProjector P) (hr : Matrix.rank P = 3)
    (hm : partialTrace P = ((3 : ℂ) / 2) • (1 : UnaryMatrix)) :
    ∃ B : UnaryMatrix, IsUnitary B ∧ P = 1 - bellProjector B := by
  have hq := complement_orthogonalProjector hP
  have hqr := rank_complement_of_rank_three hP hr
  have hqm : partialTrace (1 - P) = ((1 : ℂ) / 2) • (1 : UnaryMatrix) := by
    rw [partialTrace_sub, partialTrace_one_pair, hm]
    module
  obtain ⟨B, hB, he⟩ := rank_one_scalar_marginal_is_bell hq hqr hqm
  exact ⟨B, hB, by rw [← he]; abel⟩

/-! ## Exact native rank-two conclusions in the singular-marginal branches -/

theorem rank_two_singular_partialTrace {G : GateLibrary} {P : PairMatrix}
    (hP : OrthogonalProjector P) (hr : Matrix.rank P = 2)
    (hsol : NativeTensorEquations G 2 (encodePairMatrix P))
    (hmarg : ¬ IsUnit (partialTrace P)) :
    ∃ v : UnaryState, CommonHomogeneousEigenray G v ∧ P = firstLift (rayProjector v) := by
  have hP0 : P ≠ 0 := by
    intro hz
    rw [hz, Matrix.rank_zero] at hr
    omega
  obtain ⟨v, hv, hsupport⟩ := singular_partialTrace_range_in_common_ray hP hP0 hsol hmarg
  exact ⟨v, hv, rank_two_projector_eq_firstLift hP hr hv.1 hsupport⟩

theorem rank_two_singular_secondPartialTrace {G : GateLibrary} {P : PairMatrix}
    (hP : OrthogonalProjector P) (hr : Matrix.rank P = 2)
    (hsol : NativeTensorEquations G 2 (encodePairMatrix P))
    (hmarg : ¬ IsUnit (secondPartialTrace P)) :
    ∃ v : UnaryState, CommonHomogeneousEigenray G v ∧ P = secondLift (rayProjector v) := by
  obtain ⟨v, hv, he⟩ := rank_two_singular_partialTrace (projector_swap hP)
    (by simpa only [rank_swapMatrix] using hr) (nativeTensorEquations_swap hsol) hmarg
  refine ⟨v, hv, ?_⟩
  have hs := congrArg swapMatrix he
  simpa only [swapMatrix_swapMatrix, swapMatrix_firstLift] using hs

/-- For a finite projective tower without a common monomial frame, a rank-two
projector solution either lifts a common homogeneous eigenray projector on
one factor or has identity partial traces on both factors. -/
theorem residual_rank_two_projector_alternatives {G : GateLibrary}
    (hf : ProjectiveTower.AllWidthsProjectivelyFinite G)
    (hm : ¬ SatisfiesMonomialCondition G) {P : PairMatrix}
    (hP : OrthogonalProjector P) (hr : Matrix.rank P = 2)
    (hsol : NativeTensorEquations G 2 (encodePairMatrix P)) :
    (∃ v : UnaryState, CommonHomogeneousEigenray G v ∧ P = firstLift (rayProjector v)) ∨
    (∃ v : UnaryState, CommonHomogeneousEigenray G v ∧ P = secondLift (rayProjector v)) ∨
    (partialTrace P = 1 ∧ secondPartialTrace P = 1) := by
  by_cases ha : IsUnit (partialTrace P)
  · by_cases hb : IsUnit (secondPartialTrace P)
    · right
      right
      have hP0 : P ≠ 0 := by
        intro hz
        rw [hz, Matrix.rank_zero] at hr
        omega
      obtain ⟨c, hc, he⟩ := residual_invertible_partialTrace_scalar hf hm hP hP0 hsol ha
      have hs0 : swapMatrix P ≠ 0 := by
        intro hz
        apply hP0
        have hs := congrArg swapMatrix hz
        simpa only [swapMatrix_swapMatrix, show swapMatrix (0 : PairMatrix) = 0 from rfl] using hs
      obtain ⟨d, hd, he'⟩ := residual_invertible_partialTrace_scalar hf hm
        (projector_swap hP) hs0 (nativeTensorEquations_swap hsol) hb
      have hcv : (c : ℂ) = 1 := by
        have ht := scalar_partialTrace_value hP he
        norm_num only [hr] at ht
        exact ht
      have hdv : (d : ℂ) = 1 := by
        have ht := scalar_partialTrace_value (projector_swap hP) he'
        norm_num only [rank_swapMatrix, hr] at ht
        exact ht
      exact ⟨by simpa only [hcv, one_smul] using he,
        by
          change partialTrace (swapMatrix P) = 1
          simpa only [hdv, one_smul] using he'⟩
    · exact Or.inr (Or.inl (rank_two_singular_secondPartialTrace hP hr hsol hb))
  · exact Or.inl (rank_two_singular_partialTrace hP hr hsol ha)

/-! ## Complete rank-one alternative under the original residual geometry -/

theorem common_ray_of_native_rayProjector {G : GateLibrary} {v : UnaryState}
    (hv : v ≠ 0) (hsol : NativeTensorEquations G 1 (encodeUnaryMatrix (rayProjector v))) :
    CommonHomogeneousEigenray G v := by
  have hp := (nativeTensorEquations_scaled_outer_iff G
    (inv_ne_zero (coordinatePair_self_ne_zero hv)) hv hv).mp hsol
  exact (sameNativeEigenphases_common hp).1

theorem rank_one_singular_partialTrace_is_common_product
    {G : GateLibrary} {P : PairMatrix}
    (hP : OrthogonalProjector P) (hr : Matrix.rank P = 1)
    (hsol : NativeTensorEquations G 2 (encodePairMatrix P))
    (hmarg : ¬ IsUnit (partialTrace P)) :
    ∃ v w : UnaryState, CommonHomogeneousEigenray G v ∧ CommonHomogeneousEigenray G w ∧
      P = TwoReplicaUnitaryRigidity.pairTensor (rayProjector v) (rayProjector w) := by
  have hP0 : P ≠ 0 := by
    intro hz
    rw [hz, Matrix.rank_zero] at hr
    omega
  obtain ⟨v, hv, hsupport⟩ := singular_partialTrace_range_in_common_ray hP hP0 hsol hmarg
  obtain ⟨w, hw0, he⟩ := rank_one_supported_projector_is_product hP hr hv.1 hsupport
  have hwmarg : secondPartialTrace P = rayProjector w := by
    rw [he, secondPartialTrace_rayProduct hv.1]
  have hwsol := nativeTensorEquations_secondPartialTrace hsol
  rw [hwmarg] at hwsol
  exact ⟨v, w, hv, common_ray_of_native_rayProjector hw0 hwsol, he⟩

/-- Every actual rank-one orthogonal projector solution is a product of
common homogeneous eigenray projectors or an actual unitary Bell form.
The stronger residual exclusion of product-preserving libraries is not
needed for this assertion. -/
theorem residual_rank_one_projector_alternatives {G : GateLibrary}
    (hf : ProjectiveTower.AllWidthsProjectivelyFinite G)
    (hm : ¬ SatisfiesMonomialCondition G) {P : PairMatrix}
    (hP : OrthogonalProjector P) (hr : Matrix.rank P = 1)
    (hsol : NativeTensorEquations G 2 (encodePairMatrix P)) :
    (∃ v w : UnaryState, CommonHomogeneousEigenray G v ∧ CommonHomogeneousEigenray G w ∧
      P = TwoReplicaUnitaryRigidity.pairTensor (rayProjector v) (rayProjector w)) ∨
    (∃ B : UnaryMatrix, IsUnitary B ∧ P = bellProjector B) := by
  by_cases ha : IsUnit (partialTrace P)
  · right
    have hP0 : P ≠ 0 := by
      intro hz
      rw [hz, Matrix.rank_zero] at hr
      omega
    obtain ⟨c, hc, he⟩ := residual_invertible_partialTrace_scalar hf hm hP hP0 hsol ha
    have hcv : (c : ℂ) = (1 : ℂ) / 2 := by
      simpa only [hr, Nat.cast_one] using scalar_partialTrace_value hP he
    apply rank_one_scalar_marginal_is_bell hP hr
    simpa only [hcv] using he
  · exact Or.inl (rank_one_singular_partialTrace_is_common_product hP hr hsol ha)

/-- Reduction of the remaining rank-three obstruction to a concrete
unitary Bell complement. Its realignment exclusion remains separate. -/
theorem residual_rank_three_is_bell_complement {G : GateLibrary}
    (hf : ProjectiveTower.AllWidthsProjectivelyFinite G)
    (hm : ¬ SatisfiesMonomialCondition G) {P : PairMatrix}
    (hP : OrthogonalProjector P) (hr : Matrix.rank P = 3)
    (hsol : NativeTensorEquations G 2 (encodePairMatrix P)) :
    ∃ B : UnaryMatrix, IsUnitary B ∧ P = 1 - bellProjector B := by
  obtain ⟨⟨c, hc, he⟩, _⟩ := residual_rank_three_marginals_scalar hf hm hP hr hsol
  have hcv : (c : ℂ) = (3 : ℂ) / 2 := by
    simpa only [hr, Nat.cast_ofNat] using scalar_partialTrace_value hP he
  apply rank_three_scalar_marginal_is_bell_complement hP hr
  simpa only [hcv] using he

end

end AdditiveDichotomyRebuild.SingularProjectorClassification
