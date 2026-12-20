import AdditiveDichotomyRebuild.PauliRealignmentCovariance
import AdditiveDichotomyRebuild.SingularProjectorClassification
import AdditiveDichotomyRebuild.TwoReplicaUnitEigenvalueBranch
import AdditiveDichotomyRebuild.TwoReplicaZeroMarginalAxis

/-!
# Two projector exclusions by realignment

The proof uses linear trace contraction. Native covariance is applied
to the original projector, whose realignment Gram map is computed
directly. The argument does not require the Bell complement to be a
native solution.
-/

namespace AdditiveDichotomyRebuild.ProjectorRealignmentExclusions

open GateSemantics ReplicaTensorEquations
open OneSitePauliAlgebra hiding UnaryMatrix
open SingularTensorProjectors SingularProjectorClassification PauliRealignmentCovariance
open TwoReplicaUnitaryRigidity TwoReplicaChannelCovariance TwoReplicaTensorEigenbasis
open TwoReplicaStrictBranch TwoReplicaUnitEigenvalueBranch PauliSamplingCoordinates
open LocalAdjointProductRigidity AxisLineNormalization GlobalCommonDiagonal
open OneAxisNormalizerMonomial CommonUnaryFrame TensorFrameReflection
open scoped BigOperators Matrix

noncomputable section

/-! ## Actual Bell realignment and the exact 1/9 normalization -/

def bellTransform (B X : UnaryMatrix) : UnaryMatrix := B * X.transpose * B.conjTranspose

theorem realignment_bell (B X : UnaryMatrix) :
    realignment (bellProjector B) X = (1 / 2 : ℂ) • bellTransform B X := by
  ext i j
  rw [realignment, contraction_apply]
  simp only [bellProjector, SingularUnarySolutions.outer, vectorize,
    Matrix.smul_apply, smul_eq_mul, bellTransform, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.conjTranspose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b hb
  apply Finset.sum_congr rfl
  intro c hc
  ring

@[simp] theorem swap_bellProjector (B : UnaryMatrix) :
    swapMatrix (bellProjector B) = bellProjector B.transpose := by
  ext i j
  rfl

theorem bellTransform_trace {B : UnaryMatrix} (hB : IsUnitary B) (X : UnaryMatrix) :
    Matrix.trace (bellTransform B X) = Matrix.trace X := by
  rw [bellTransform, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hB.1, one_mul,
    Matrix.trace_transpose]

theorem transpose_isUnitary {B : UnaryMatrix} (hB : IsUnitary B) : IsUnitary B.transpose := by
  constructor
  · have h := congrArg Matrix.transpose hB.2
    simpa only [Matrix.transpose_mul, Matrix.transpose_one,
      Matrix.conjTranspose_transpose_eq_transpose_conjTranspose] using h
  · have h := congrArg Matrix.transpose hB.1
    simpa only [Matrix.transpose_mul, Matrix.transpose_one,
      Matrix.conjTranspose_transpose_eq_transpose_conjTranspose] using h

@[simp] theorem bellTransform_one {B : UnaryMatrix} (hB : IsUnitary B) :
    bellTransform B 1 = 1 := by
  simp only [bellTransform, Matrix.transpose_one, mul_one, hB.2]

theorem bellTransform_transpose_inverse {B : UnaryMatrix} (hB : IsUnitary B) (X : UnaryMatrix) :
    bellTransform B.transpose (bellTransform B X) = X := by
  have ht := transpose_isUnitary hB
  simp only [bellTransform, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hs : B.conjTranspose.transpose = B.transpose.conjTranspose := by
    ext i j; rfl
  rw [hs]
  calc
    _ = (B.transpose * B.transpose.conjTranspose) * X *
        (B.transpose * B.transpose.conjTranspose) := by noncomm_ring
    _ = X := by rw [ht.2]; simp

theorem realignment_complement_bell (B X : UnaryMatrix) :
    realignment (1 - bellProjector B) X =
      Matrix.trace X • 1 - (1 / 2 : ℂ) • bellTransform B X := by
  change contraction (1 - bellProjector B) X = _
  rw [contraction_sub, LinearMap.sub_apply, contraction_one]
  exact congrArg (fun Y : UnaryMatrix => Matrix.trace X • 1 - Y) (realignment_bell B X)

/-- This is exactly 9/4 on I and 1/4 on the three traceless directions. -/
theorem realignmentGram_complement_bell {B : UnaryMatrix} (hB : IsUnitary B) (X : UnaryMatrix) :
    realignmentGram (1 - bellProjector B) X = Matrix.trace X • 1 + (1 / 4 : ℂ) • X := by
  have hs : swapMatrix (1 - bellProjector B) = 1 - bellProjector B.transpose := by
    ext ⟨i,a⟩ ⟨j,b⟩
    simp [swapMatrix_apply, bellProjector, vectorize, SingularUnarySolutions.outer,
      Matrix.one_apply, Prod.mk.injEq, and_comm]
  change realignment (swapMatrix (1 - bellProjector B))
    (realignment (1 - bellProjector B) X) = _
  rw [hs, realignment_complement_bell, realignment_complement_bell]
  have ht : Matrix.trace (Matrix.trace X • (1 : UnaryMatrix) -
      (1 / 2 : ℂ) • bellTransform B X) = (3 / 2 : ℂ) * Matrix.trace X := by
    rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, bellTransform_trace hB]
    simp [Matrix.trace_one, Bit]
    ring
  have hb : bellTransform B.transpose (Matrix.trace X • 1 -
      (1 / 2 : ℂ) • bellTransform B X) = Matrix.trace X • 1 - (1 / 2 : ℂ) • X := by
    simp only [bellTransform, Matrix.transpose_sub, Matrix.transpose_smul,
      mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]
    change Matrix.trace X • bellTransform B.transpose 1 -
      (1 / 2 : ℂ) • bellTransform B.transpose (bellTransform B X) = _
    rw [bellTransform_one (transpose_isUnitary hB), bellTransform_transpose_inverse hB]
  rw [ht, hb]
  module

/-- The actual normalized Gram map has the exact local spectrum {1,1/9,1/9,1/9}. -/
def ninthMap : UnaryMatrix →ₗ[ℂ] UnaryMatrix where
  toFun X := (1 / 9 : ℂ) • X + (4 / 9 : ℂ) • (Matrix.trace X • 1)
  map_add' X Y := by simp [Matrix.trace_add, add_smul, smul_add]; module
  map_smul' c X := by simp [Matrix.trace_smul, smul_smul]; module

theorem normalized_bell_Gram {B : UnaryMatrix} (hB : IsUnitary B) :
    (4 / 9 : ℂ) • realignmentGram (1 - bellProjector B) = ninthMap := by
  apply LinearMap.ext
  intro X
  rw [LinearMap.smul_apply, realignmentGram_complement_bell hB]
  change _ = (1 / 9 : ℂ) • X + (4 / 9 : ℂ) • (Matrix.trace X • 1)
  module

@[simp] theorem ninthMap_one : ninthMap 1 = 1 := by
  change (1 / 9 : ℂ) • (1 : UnaryMatrix) +
    (4 / 9 : ℂ) • (Matrix.trace (1 : UnaryMatrix) • 1) = 1
  simp [Matrix.trace_one, Bit]
  module

theorem ninthMap_traceless {X : UnaryMatrix} (hX : Matrix.trace X = 0) :
    ninthMap X = (1 / 9 : ℂ) • X := by
  simp [ninthMap, hX]

def ninthEigenvalue (a : Fin 4) : ℝ := if a = 0 then 1 else 1 / 9

theorem ninthMap_basis (a : Fin 4) :
    ninthMap (unaryBasis a) = (ninthEigenvalue a : ℂ) • unaryBasis a := by
  by_cases ha : a = 0
  · subst a
    change ninthMap (rootTwo⁻¹ • (1 : UnaryMatrix)) = _
    rw [map_smul, ninthMap_one]
    simp [ninthEigenvalue, unaryBasis, unaryPauli]
  · have ht : Matrix.trace (unaryBasis a) = 0 := by
      fin_cases a <;> simp_all [unaryBasis, unaryPauli, Matrix.trace_smul,
        Matrix.trace, Matrix.diag, Fin.sum_univ_succ, pauliX, pauliY, pauliZ]
    rw [ninthMap_traceless ht]
    simp [ninthEigenvalue, ha]

theorem ninth_tensor_basis_eigen (n : ℕ) (p : Label n) :
    tensorPowerLinear ninthMap n (basisMatrix p) =
      (TensorSpectralSeparation.tensorEigenvalue ninthEigenvalue p : ℂ) • basisMatrix p := by
  change tensorPowerLinear ninthMap n (tensor (fun i => unaryBasis (p i))) = _
  rw [tensorPowerLinear_tensor]
  simp only [ninthMap_basis, tensor_family_smul]
  congr 1
  simp [TensorSpectralSeparation.tensorEigenvalue]

/-- A generic coordinate-support helper, applied below to a constructed
basis and proved eigenvector equations, not an assumed spectral oracle. -/
theorem complex_basis_eigenvector_support {ι V : Type*} [Fintype ι]
    [AddCommGroup V] [Module ℂ V] (B : Module.Basis ι ℂ V) (F : V →ₗ[ℂ] V)
    (μ : ι → ℂ) (hB : ∀ i, F (B i) = μ i • B i) {X : V} {r : ℂ}
    (hX : F X = r • X) (p : ι) (hp : μ p ≠ r) : B.repr X p = 0 := by
  classical
  have hx : F X = ∑ q, B.repr X q • (μ q • B q) := by
    conv_lhs => rw [← B.sum_repr X]
    simp only [map_sum, map_smul, hB]
  have hcoord := congrArg (B.coord p) hX
  rw [hx] at hcoord
  simp only [map_sum, map_smul, Module.Basis.coord_apply,
    Module.Basis.repr_self_apply, smul_eq_mul] at hcoord
  have he : μ p * B.repr X p = r * B.repr X p := by
    simpa [mul_ite, mul_comm] using hcoord
  exact (mul_eq_zero.mp (show (μ p - r) * B.repr X p = 0 by
    linear_combination he)).resolve_left (sub_ne_zero.mpr hp)

theorem ninth_tensor_support {n : ℕ} {X : QubitMatrix n}
    (hX : tensorPowerLinear ninthMap n X = (1 / 9 : ℂ) • X) (p : Label n)
    (hp : ¬ TensorSpectralSeparation.OneActiveAtTop ninthEigenvalue (1 / 9) p) :
    (pauliMatrixBasis n).repr X p = 0 := by
  apply complex_basis_eigenvector_support (pauliMatrixBasis n)
    (tensorPowerLinear ninthMap n)
    (fun q => (TensorSpectralSeparation.tensorEigenvalue ninthEigenvalue q : ℂ))
    (fun q => by rw [pauliMatrixBasis_apply]; exact ninth_tensor_basis_eigen n q) hX p
  have he : TensorSpectralSeparation.tensorEigenvalue ninthEigenvalue p ≠ (1 / 9 : ℝ) := by
    intro h
    apply hp
    exact (TensorSpectralSeparation.tensorEigenvalue_eq_top_iff (by norm_num) (by norm_num)
      (by simp [ninthEigenvalue]) (fun a ha => by simp [ninthEigenvalue, ha]) p).mp h
  intro hc
  apply he
  apply Complex.ofReal_injective
  simpa using hc

def ninthEigenspace (n : ℕ) : Submodule ℝ (QubitMatrix n) where
  carrier := {X | X.conjTranspose = X ∧ tensorPowerLinear ninthMap n X = (1 / 9 : ℂ) • X}
  zero_mem' := by
    constructor
    · exact Matrix.conjTranspose_zero
    · change tensorPowerLinear ninthMap n 0 = (1 / 9 : ℂ) • (0 : QubitMatrix n)
      rw [map_zero, smul_zero]
  add_mem' := by
    rintro X Y ⟨hX, heX⟩ ⟨hY, heY⟩
    exact ⟨by simp [Matrix.conjTranspose_add, hX, hY], by rw [map_add, heX, heY, smul_add]⟩
  smul_mem' := by
    rintro c X ⟨hX, heX⟩
    refine ⟨by simp [Matrix.conjTranspose_smul, hX], ?_⟩
    change ((tensorPowerLinear ninthMap n).restrictScalars ℝ) (c • X) = _
    rw [map_smul]
    change c • tensorPowerLinear ninthMap n X = _
    rw [heX]
    exact smul_comm _ _ _

theorem site_ninth_eigen {n : ℕ} (i : Fin n) {X : UnaryMatrix}
    (hX : X ∈ tracelessHermitian) :
    siteOperator i X ∈ ninthEigenspace n := by
  have hH : X.conjTranspose = X := hX.1
  constructor
  · rw [siteOperator_eq_tensor, tensor_conjTranspose]
    congr 1
    funext k
    by_cases h : k = i <;> simp [h, hH]
  · rw [siteOperator_eq_tensor, tensorPowerLinear_tensor]
    have he : (fun k : Fin n => ninthMap (if k = i then X else 1)) =
        fun k => if k = i then (1 / 9 : ℂ) • X else 1 := by
      funext k
      by_cases h : k = i <;> simp [h, ninthMap_traceless hX.2]
    rw [he, tensor_single_smul]
    rfl

theorem basisMatrix_one_active_mem_siteSpace {n : ℕ} {p : Label n}
    (hp : TensorSpectralSeparation.OneActiveAtTop ninthEigenvalue (1 / 9) p) :
    basisMatrix p ∈ siteSpace tracelessHermitian n := by
  obtain ⟨i, hi, he, hothers⟩ := hp
  have hpa : pauli p = siteOperator i (unaryPauli (p i)) := by
    change tensor (fun k => unaryPauli (p k)) = tensor (fun k => if k = i then unaryPauli (p i) else 1)
    congr 1
    funext k
    by_cases hk : k = i
    · subst k; simp
    · simp [hothers k hk, hk, unaryPauli]
  have hlocal : unaryPauli (p i) ∈ tracelessHermitian := by
    refine ⟨unaryPauli_hermitian _, ?_⟩
    generalize p i = a at hi ⊢
    fin_cases a <;> simp_all [unaryPauli, Matrix.trace, Matrix.diag,
      Fin.sum_univ_succ, pauliX, pauliY, pauliZ]
  rw [basisMatrix_eq_scale_pauli, hpa]
  have hc : (rootTwo⁻¹) ^ n = (((Real.sqrt 2)⁻¹ ^ n : ℝ) : ℂ) := by simp [rootTwo]
  rw [hc]
  change (((Real.sqrt 2)⁻¹ ^ n : ℝ) • siteOperator i (unaryPauli (p i))) ∈ _
  exact Submodule.smul_mem _ _ (site_mem_siteSpace _ i hlocal)

/-- The exact 1/9 eigenspace is the full physical weight-one space. -/
theorem ninthEigenspace_eq_siteSpace (n : ℕ) :
    ninthEigenspace n = siteSpace tracelessHermitian n := by
  apply le_antisymm
  · rintro X ⟨hH, hX⟩
    rw [← (pauliMatrixBasis n).sum_repr X]
    apply Submodule.sum_mem
    intro p hp
    by_cases ha : TensorSpectralSeparation.OneActiveAtTop ninthEigenvalue (1 / 9) p
    · have hc := hermitian_basis_coordinate_star (pauliMatrixBasis n)
        (fun q => by rw [pauliMatrixBasis_apply]; exact basisMatrix_hermitian q) hH p
      have hr : (((pauliMatrixBasis n).repr X p).re : ℂ) = (pauliMatrixBasis n).repr X p := by
        have hi := congrArg Complex.im hc
        apply Complex.ext
        · rfl
        · simp only [Complex.star_def, Complex.conj_im] at hi
          change 0 = ((pauliMatrixBasis n).repr X p).im
          linarith
      rw [← hr, pauliMatrixBasis_apply]
      change (((pauliMatrixBasis n).repr X p).re : ℝ) • basisMatrix p ∈ _
      exact Submodule.smul_mem _ _ (basisMatrix_one_active_mem_siteSpace ha)
    · rw [ninth_tensor_support hX p ha, zero_smul]
      exact Submodule.zero_mem _
  · apply Submodule.span_le.mpr
    rintro X ⟨i, Q, hQ, rfl⟩
    exact site_ninth_eigen i hQ

/-- A native Bell-complement projector forces the original product condition. -/
theorem native_bell_complement_product {G : GateLibrary} {B : UnaryMatrix}
    (hB : IsUnitary B)
    (hN : NativeTensorEquations G 2 (encodePairMatrix (1 - bellProjector B))) :
    SatisfiesProductCondition G := by
  have hn (g : Fin G.size) : (ninthEigenspace (G.arity g)).map
      (conjugationLinear (G.matrix g)) = ninthEigenspace (G.arity g) := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rintro _ ⟨X, ⟨hH, hX⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · change (G.matrix g * X * (G.matrix g).conjTranspose).conjTranspose =
          G.matrix g * X * (G.matrix g).conjTranspose
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          hH, Matrix.mul_assoc]
      · have hc := native_scaled_realignmentGram_covariance hN (4 / 9) g X
        rw [normalized_bell_Gram hB, hX, mul_smul_comm, smul_mul_assoc] at hc
        exact hc
    · exact (conjugationRealEquiv (G.matrix g) (G.unitary g)).finrank_map_eq _
  apply FullLocalNormalizerProduct.library_high_dimensional_adjoint_spaces_product G
    tracelessHermitian (by rw [finrank_tracelessHermitian]; norm_num)
    (fun _ hX => hX.1) (fun _ hX => hX.2)
  intro g
  simpa only [ninthEigenspace_eq_siteSpace] using hn g


/-! ## The scalar-marginal rank-two involution has actual Pauli axis factors -/

theorem pairCoefficient_swap (Y : PairMatrix) (a b : Fin 4) :
    pairCoefficient (swapMatrix Y) a b = pairCoefficient Y b a := by
  have h := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => M a b)
    (pauliRealignment_swap Y)
  simp only [Matrix.transpose_apply, pauliRealignment_formula] at h
  exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) h

theorem pure_correlation_expansion {Y : PairMatrix}
    (hY : Y.conjTranspose = Y) (ha : partialTrace Y = 0) (hb : secondPartialTrace Y = 0) :
    Y = zeroMarginalForm (fun _ => 0) (correlation Y) := by
  have ha' : marginal Y = 0 := by rw [marginal_eq_normalized_partialTrace, ha, smul_zero]
  have hb' : marginal (swapMatrix Y) = 0 := by
    rw [marginal_eq_normalized_partialTrace]
    change (1 / 2 : ℂ) • secondPartialTrace Y = 0
    rw [hb, smul_zero]
  have hzero (j : Fin 3) : realPairCoefficient Y 0 j.succ = 0 := by
    have hc := pairCoefficient_first_zero hb' j.succ
    rw [pairCoefficient_swap] at hc
    simp [realPairCoefficient, hc]
  simpa only [hzero] using zero_marginal_hermitian_expansion hY ha'

theorem involution_correlation_nonzero {Y : PairMatrix}
    (he : Y = zeroMarginalForm (fun _ => 0) (correlation Y)) (hs : Y * Y = 1) :
    correlation Y ≠ 0 := by
  intro hz
  have hY : Y = 0 := by
    rw [he, hz]
    simp [zeroMarginalForm]
  rw [hY, zero_mul] at hs
  exact zero_ne_one hs

/-- The cofactor identity and one nonzero pivot construct the factors.
They are subsequently normalized using the actual involution equation. -/
theorem pure_correlation_involution_axes {Y : PairMatrix}
    (hY : Y.conjTranspose = Y) (ha : partialTrace Y = 0) (hb : secondPartialTrace Y = 0)
    (hs : Y * Y = 1) :
    ∃ A Q : UnaryMatrix, IsUnaryAxis A ∧ IsUnaryAxis Q ∧
      Y = TwoReplicaUnitaryRigidity.pairTensor A Q := by
  classical
  have he := pure_correlation_expansion hY ha hb
  have hc := involution_correlation_nonzero he hs
  obtain ⟨r, c, hp⟩ : ∃ r c, correlation Y r c ≠ 0 := by
    by_contra h
    push_neg at h
    exact hc (by ext i j; exact h i j)
  have hm : marginal Y = 0 := by rw [marginal_eq_normalized_partialTrace, ha, smul_zero]
  have hmin := correlation_vanishingMinors hY hm (z := 1) (by simpa using hs)
  let u : Fin 3 → ℝ := fun i => correlation Y i c
  let v : Fin 3 → ℝ := fun j => correlation Y r j / correlation Y r c
  have hf : correlation Y = TwoReplicaZeroMarginalAxis.outerCoefficients u v := by
    ext i j
    exact TwoReplicaRankOneFactors.factor_of_pivot hmin hp i j
  let a := TwoReplicaZeroMarginalAxis.vector u
  let q := TwoReplicaZeroMarginalAxis.vector v
  have hfactor : Y = TwoReplicaUnitaryRigidity.pairTensor (axis a) (axis q) := by
    rw [hf, TwoReplicaZeroMarginalAxis.zeroMarginalForm_outer] at he
    change Y = secondLift (axis (TwoReplicaZeroMarginalAxis.vector (fun _ => 0))) +
      TwoReplicaUnitaryRigidity.pairTensor (axis a) (axis q) at he
    have hz : axis (TwoReplicaZeroMarginalAxis.vector (fun _ => 0)) = 0 := matrix_zero
    have hl : secondLift (0 : UnaryMatrix) = 0 := by
      ext i j
      simp [secondLift, TwoReplicaUnitaryRigidity.pairTensor]
    simpa only [hz, hl, zero_add] using he
  have hnorm : normSq a * normSq q = 1 := by
    rw [hfactor, TwoReplicaUnitaryRigidity.pairTensor_mul, axis_square, axis_square] at hs
    have h00 := congrArg (fun M : PairMatrix => (M (0,0) (0,0)).re) hs
    simpa [TwoReplicaUnitaryRigidity.pairTensor, Matrix.one_apply,
      Matrix.smul_apply, smul_eq_mul, Complex.mul_re] using h00
  have hq : q ≠ zeroCoordinates := by
    intro hz
    rw [hz, normSq_zero, mul_zero] at hnorm
    norm_num at hnorm
  let t := Real.sqrt (normSq q)
  have ht : t ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (normSq_pos_of_ne_zero hq))
  have ht2 : t ^ 2 = normSq q := Real.sq_sqrt (normSq_nonneg q)
  let A := axis (scale t a)
  let Q := axis (normalizedCoordinates q)
  have hA : IsUnaryAxis A := (isUnaryAxis_iff _).mpr ⟨scale t a, by
    rw [normSq_scale, ht2]; nlinarith [hnorm], rfl⟩
  have hQ : IsUnaryAxis Q := (isUnaryAxis_iff _).mpr
    ⟨normalizedCoordinates q, normSq_normalized hq, rfl⟩
  refine ⟨A, Q, hA, hQ, ?_⟩
  rw [hfactor]
  ext i j
  change axis a i.1 j.1 * axis q i.2 j.2 =
    axis (scale t a) i.1 j.1 * axis (normalizedCoordinates q) i.2 j.2
  rw [normalizedCoordinates, axis_scale, axis_scale]
  simp only [Matrix.smul_apply, smul_eq_mul, Complex.ofReal_inv]
  have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht
  change _ = ((t : ℂ) * _) * ((t : ℂ)⁻¹ * _)
  field_simp

def axisProjector (A Q : UnaryMatrix) : PairMatrix :=
  (1 / 2 : ℂ) • (1 + TwoReplicaUnitaryRigidity.pairTensor A Q)

theorem scalar_marginal_rank_two_axis_form {P : PairMatrix}
    (hP : OrthogonalProjector P) (ha : partialTrace P = 1) (hb : secondPartialTrace P = 1) :
    ∃ A Q : UnaryMatrix, IsUnaryAxis A ∧ IsUnaryAxis Q ∧ P = axisProjector A Q := by
  have hz := centeredProjector_zero_partialTrace ha
  have hz' : secondPartialTrace (centeredProjector P) = 0 := by
    have he : swapMatrix (centeredProjector P) = centeredProjector (swapMatrix P) := by
      ext ⟨i,a⟩ ⟨j,b⟩
      simp [centeredProjector, swapMatrix_apply, Matrix.one_apply, Prod.mk.injEq, and_comm]
    change partialTrace (swapMatrix (centeredProjector P)) = 0
    rw [he]
    exact centeredProjector_zero_partialTrace hb
  obtain ⟨A, Q, hA, hQ, he⟩ := pure_correlation_involution_axes
    (centeredProjector_hermitian hP) hz hz' (centeredProjector_square hP)
  refine ⟨A, Q, hA, hQ, ?_⟩
  rw [axisProjector, ← he, centeredProjector]
  module

def axisExpectation (Q : UnaryMatrix) : UnaryMatrix →ₗ[ℂ] UnaryMatrix where
  toFun X := (1 / 2 : ℂ) • (Matrix.trace X • 1 + Matrix.trace (Q * X) • Q)
  map_add' X Y := by simp [mul_add, Matrix.trace_add, add_smul]; module
  map_smul' c X := by simp [Matrix.trace_smul, mul_smul_comm, smul_smul]; module

theorem realignment_axisProjector (A Q X : UnaryMatrix) :
    realignment (axisProjector A Q) X =
      (1 / 2 : ℂ) • (Matrix.trace X • 1 + Matrix.trace (Q * X) • A) := by
  change contraction ((1 / 2 : ℂ) • (1 + TwoReplicaUnitaryRigidity.pairTensor A Q)) X = _
  rw [contraction_smul, LinearMap.smul_apply, contraction_add, LinearMap.add_apply,
    contraction_one]
  have he : TwoReplicaUnitaryRigidity.pairTensor A Q = ReplicaTensorEquations.pairTensor A Q := rfl
  rw [he, contraction_pairTensor]

theorem realignmentGram_axisProjector {A Q : UnaryMatrix}
    (hA : IsUnaryAxis A) (hQ : IsUnaryAxis Q) :
    realignmentGram (axisProjector A Q) = axisExpectation Q := by
  have hs : swapMatrix (axisProjector A Q) = axisProjector Q A := by
    ext ⟨i,a⟩ ⟨j,b⟩
    simp [axisProjector, swapMatrix_apply, TwoReplicaUnitaryRigidity.pairTensor,
      Matrix.one_apply, Prod.mk.injEq, and_comm, mul_comm, mul_add, mul_ite]
  apply LinearMap.ext
  intro X
  change realignment (swapMatrix (axisProjector A Q))
    (realignment (axisProjector A Q) X) = _
  rw [hs, realignment_axisProjector, realignment_axisProjector]
  have ht : Matrix.trace ((1 / 2 : ℂ) •
      (Matrix.trace X • (1 : UnaryMatrix) + Matrix.trace (Q * X) • A)) = Matrix.trace X := by
    simp [Matrix.trace_smul, Matrix.trace_add, hA.2.1, Matrix.trace_one, Bit]
    ring
  have ha : Matrix.trace (A * ((1 / 2 : ℂ) •
      (Matrix.trace X • (1 : UnaryMatrix) + Matrix.trace (Q * X) • A))) =
      Matrix.trace (Q * X) := by
    simp [mul_smul_comm, mul_add, mul_one, Matrix.trace_smul, Matrix.trace_add,
      hA.2.1, hA.2.2, Matrix.trace_one, Bit]
    ring
  rw [ht, ha]
  rfl

@[simp] theorem axisExpectation_one {Q : UnaryMatrix} (hQ : IsUnaryAxis Q) :
    axisExpectation Q 1 = 1 := by
  simp [axisExpectation, hQ.2.1, Matrix.trace_one, Bit]

@[simp] theorem axisExpectation_axis {Q : UnaryMatrix} (hQ : IsUnaryAxis Q) :
    axisExpectation Q Q = Q := by
  simp [axisExpectation, hQ.2.1, hQ.2.2, Matrix.trace_one, Bit]

theorem axisExpectation_inFrame_diagonal {Q : UnaryMatrix} (V : UnaryFrame)
    (hVQ : unaryConj V Q = pauliZ) (X : UnaryMatrix) :
    IsDiagonal (unaryConj V (axisExpectation Q X)) := by
  change IsDiagonal (unaryConj V ((1 / 2 : ℂ) •
    (Matrix.trace X • 1 + Matrix.trace (Q * X) • Q)))
  rw [unaryConj_smul, unaryConj_add, unaryConj_smul, unaryConj_smul, unaryConj_one, hVQ]
  have hd := scalar_plus_Z_diagonal (Matrix.trace X) (Matrix.trace (Q * X))
  intro i j hij
  simp only [Matrix.smul_apply, smul_eq_mul, hd i j hij, mul_zero]

/-- Every matrix in the actual tensor expectation's range is diagonal
in one common unary frame. No fixed-algebra classification is assumed. -/
theorem axisExpectation_tensor_range_diagonal {Q : UnaryMatrix} (V : UnaryFrame)
    (hVQ : unaryConj V Q = pauliZ) (n : ℕ) (X : QubitMatrix n) :
    IsDiagonal (inFrame V (tensorPowerLinear (axisExpectation Q) n X)) := by
  have he : inFrame V (tensorPowerLinear (axisExpectation Q) n X) =
      ∑ p : Label n, coefficient X p •
        inFrame V (tensor (fun i => axisExpectation Q (unaryBasis (p i)))) := by
    simp only [tensorPowerLinear_apply, inFrame, Finset.mul_sum, Finset.sum_mul,
      mul_smul_comm, smul_mul_assoc]
  intro y x hyx
  rw [he]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  apply Finset.sum_eq_zero
  intro p hp
  have hd : IsDiagonal (inFrame V
      (tensor (fun i => axisExpectation Q (unaryBasis (p i))))) := by
    rw [inFrame_tensor]
    exact tensor_diagonal _ (fun i => axisExpectation_inFrame_diagonal V hVQ _)
  rw [hd y x hyx, mul_zero]

theorem covariant_inverse {n : ℕ} {U : QubitMatrix n} (hU : IsUnitary U)
    (f : QubitMatrix n →ₗ[ℂ] QubitMatrix n)
    (hc : ∀ X, f (U * X * U.conjTranspose) = U * f X * U.conjTranspose)
    (X : QubitMatrix n) :
    f (U.conjTranspose * X * U) = U.conjTranspose * f X * U := by
  have he := hc (U.conjTranspose * X * U)
  have hx : U * (U.conjTranspose * X * U) * U.conjTranspose = X := by
    calc
      _ = (U * U.conjTranspose) * X * (U * U.conjTranspose) := by noncomm_ring
      _ = X := by rw [hU.2]; simp
  rw [hx] at he
  have he' := congrArg (fun Y : QubitMatrix n => U.conjTranspose * Y * U) he
  calc
    _ = (U.conjTranspose * U) * f (U.conjTranspose * X * U) *
        (U.conjTranspose * U) := by rw [hU.1]; simp
    _ = U.conjTranspose * (U * f (U.conjTranspose * X * U) * U.conjTranspose) * U := by noncomm_ring
    _ = U.conjTranspose * f X * U := he'.symm

theorem axisExpectation_site_fixed {Q : UnaryMatrix} (hQ : IsUnaryAxis Q)
    {n : ℕ} (i : Fin n) :
    tensorPowerLinear (axisExpectation Q) n (siteOperator i Q) = siteOperator i Q := by
  rw [siteOperator_eq_tensor, tensorPowerLinear_tensor]
  congr 1
  funext k
  by_cases h : k = i <;> simp [h, axisExpectation_axis hQ, axisExpectation_one hQ]

/-- The source scalar-marginal rank-two branch is the excluded common-frame
monomial condition, derived through the actual linear realignment Gram. -/
theorem native_axisProjector_monomial {G : GateLibrary} {A Q : UnaryMatrix}
    (hA : IsUnaryAxis A) (hQ : IsUnaryAxis Q)
    (hN : NativeTensorEquations G 2 (encodePairMatrix (axisProjector A Q))) :
    SatisfiesMonomialCondition G := by
  obtain ⟨V, hVQ⟩ := exists_axis_frame hQ
  refine ⟨V, fun g => monomial_of_conjugated_z_diagonal
    (inFrame_isUnitary V (G.unitary g)) ?_⟩
  intro i
  have hcov (X : QubitMatrix (G.arity g)) := native_realignmentGram_covariance hN g X
  simp only [realignmentGram_axisProjector hA hQ] at hcov
  have hf := covariant_inverse (G.unitary g)
    (tensorPowerLinear (axisExpectation Q) (G.arity g)) hcov (siteOperator i Q)
  rw [axisExpectation_site_fixed hQ] at hf
  have hd := axisExpectation_tensor_range_diagonal V hVQ (G.arity g)
    ((G.matrix g).conjTranspose * siteOperator i Q * G.matrix g)
  rw [hf, GlobalCommonDiagonal.inFrame_mul, GlobalCommonDiagonal.inFrame_mul,
    inFrame_conjTranspose, inFrame_siteOperator, hVQ, siteOperator_pauliZ] at hd
  exact hd

theorem scalar_marginal_rank_two_monomial {G : GateLibrary} {P : PairMatrix}
    (hP : OrthogonalProjector P) (ha : partialTrace P = 1) (hb : secondPartialTrace P = 1)
    (hN : NativeTensorEquations G 2 (encodePairMatrix P)) : SatisfiesMonomialCondition G := by
  obtain ⟨A, Q, hA, hQ, he⟩ := scalar_marginal_rank_two_axis_form hP ha hb
  rw [he] at hN
  exact native_axisProjector_monomial hA hQ hN

/-! ## The original rank-indexed conclusions, with the residual hypotheses -/

theorem residual_rank_two_classification {G : GateLibrary}
    (hf : ProjectiveTower.AllWidthsProjectivelyFinite G)
    (hm : ¬ SatisfiesMonomialCondition G) {P : PairMatrix}
    (hP : OrthogonalProjector P) (hr : Matrix.rank P = 2)
    (hN : NativeTensorEquations G 2 (encodePairMatrix P)) :
    (∃ v : UnaryState, HomogeneousRayReflection.CommonHomogeneousEigenray G v ∧
      P = firstLift (rayProjector v)) ∨
    (∃ v : UnaryState, HomogeneousRayReflection.CommonHomogeneousEigenray G v ∧
      P = secondLift (rayProjector v)) := by
  rcases residual_rank_two_projector_alternatives hf hm hP hr hN with h | h | ⟨ha, hb⟩
  · exact Or.inl h
  · exact Or.inr h
  · exact False.elim (hm (scalar_marginal_rank_two_monomial hP ha hb hN))

theorem residual_rank_three_impossible {G : GateLibrary}
    (hf : ProjectiveTower.AllWidthsProjectivelyFinite G)
    (hm : ¬ SatisfiesMonomialCondition G) (hp : ¬ SatisfiesProductCondition G)
    {P : PairMatrix} (hP : OrthogonalProjector P) (hr : Matrix.rank P = 3)
    (hN : NativeTensorEquations G 2 (encodePairMatrix P)) : False := by
  obtain ⟨B, hB, he⟩ := residual_rank_three_is_bell_complement hf hm hP hr hN
  rw [he] at hN
  exact hp (native_bell_complement_product hB hN)

end
end AdditiveDichotomyRebuild.ProjectorRealignmentExclusions
