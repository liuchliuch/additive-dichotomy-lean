import Mathlib

/-!
# Quantitative weak computational compression

Actual continuous linear maps with the Hilbert operator norm, Mathlib's
exponential, and an exponential-series proof of the quadratic error.
This is an analytic clean-block result, not a native compiler or runtime bound.
-/

namespace AdditiveDichotomyRebuild.WeakCompressionBounds

open scoped BigOperators

noncomputable section

section ExponentialRemainder

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

/-- Exact second-order tail of the actual Banach-algebra exponential. -/
theorem exp_sub_one_sub_eq_tsum (X : R) :
    NormedSpace.exp X - 1 - X =
      ∑' n : ℕ, ((n + 2).factorial : ℝ)⁻¹ • X ^ (n + 2) := by
  have h := (NormedSpace.expSeries_summable' (𝕂 := ℝ) X).sum_add_tsum_nat_add 2
  have hexp := congrFun (NormedSpace.exp_eq_tsum (𝔸 := R) ℝ) X
  rw [← hexp] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one,
    one_smul, pow_zero, pow_one] at h
  rw [← h]
  abel

/-- The remainder is bounded by the scalar exponential tail. No Taylor
remainder or exponential estimate is supplied as a hypothesis. -/
theorem norm_exp_sub_one_sub_le_scalar (X : R) :
    ‖NormedSpace.exp X - 1 - X‖ ≤ Real.exp ‖X‖ - 1 - ‖X‖ := by
  rw [exp_sub_one_sub_eq_tsum, Real.exp_eq_exp_ℝ,
    exp_sub_one_sub_eq_tsum]
  have hn := (summable_nat_add_iff 2).2
    (NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) X)
  have hr := (summable_nat_add_iff 2).2
    (NormedSpace.expSeries_summable' (𝕂 := ℝ) ‖X‖)
  refine (norm_tsum_le_tsum_norm hn).trans (Summable.tsum_le_tsum ?_ hn hr)
  intro n
  rw [norm_smul, Real.norm_of_nonneg (by positivity :
    0 ≤ (((n + 2).factorial : ℝ)⁻¹)), smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (norm_pow_le' X (by omega)) (by positivity)

/-- A unit-radius quadratic estimate valid even for a trivial algebra,
so zero-dimensional Hilbert spaces need no extra nonempty assumption. -/
theorem norm_exp_sub_one_sub_le_sq (X : R) (hX : ‖X‖ ≤ 1) :
    ‖NormedSpace.exp X - 1 - X‖ ≤ ‖X‖ ^ 2 := by
  calc
    ‖NormedSpace.exp X - 1 - X‖ ≤ Real.exp ‖X‖ - 1 - ‖X‖ :=
      norm_exp_sub_one_sub_le_scalar X
    _ ≤ ‖Real.exp ‖X‖ - 1 - ‖X‖‖ := le_abs_self _
    _ ≤ ‖X‖ ^ 2 := by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg X)] using
        Real.norm_exp_sub_one_sub_id_le (x := ‖X‖) (by simpa using hX)

end ExponentialRemainder

section Compression

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- The unnormalized block `J† X J` of an actual isometric embedding. -/
def compression (J : E →ₗᵢ[ℂ] F) : (F →L[ℂ] F) →ₗ[ℂ] (E →L[ℂ] E) where
  toFun X := J.toContinuousLinearMap.adjoint.comp (X.comp J.toContinuousLinearMap)
  map_add' X Y := by ext x; simp
  map_smul' c X := by ext x; simp

@[simp] theorem compression_one (J : E →ₗᵢ[ℂ] F) : compression J 1 = 1 := by
  change J.toContinuousLinearMap.adjoint.comp
    ((1 : F →L[ℂ] F).comp J.toContinuousLinearMap) = 1
  simpa only [ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp] using J.adjoint_comp_self

/-- Contractivity of compression follows from the isometry and the norm
preservation of the adjoint, with no amplification or postselection divisor. -/
theorem compression_norm_le (J : E →ₗᵢ[ℂ] F) (X : F →L[ℂ] F) :
    ‖compression J X‖ ≤ ‖X‖ := by
  have hJ := J.norm_toContinuousLinearMap_le
  have ha : ‖J.toContinuousLinearMap.adjoint‖ ≤ 1 := by
    simpa only [LinearIsometryEquiv.norm_map] using hJ
  calc
    ‖compression J X‖ ≤ ‖J.toContinuousLinearMap.adjoint‖ *
        ‖X.comp J.toContinuousLinearMap‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * (‖X‖ * 1) := mul_le_mul ha
      ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_left hJ (norm_nonneg X))) (norm_nonneg _) zero_le_one
    _ = ‖X‖ := by ring

@[simp] theorem compression_real_smul (J : E →ₗᵢ[ℂ] F) (t : ℝ)
    (X : F →L[ℂ] F) : compression J (t • X) = t • compression J X := by
  ext x
  simp [compression]

/-- Skew adjointness is inherited by the literal Hilbert compression. -/
theorem compression_skewAdjoint (J : E →ₗᵢ[ℂ] F) (X : F →L[ℂ] F)
    (hX : X ∈ skewAdjoint (F →L[ℂ] F)) :
    compression J X ∈ skewAdjoint (E →L[ℂ] E) := by
  rw [skewAdjoint.mem_iff, ContinuousLinearMap.star_eq_adjoint] at hX ⊢
  simp only [compression, LinearMap.coe_mk, AddHom.coe_mk,
    ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint, hX,
    ContinuousLinearMap.comp_neg, ContinuousLinearMap.neg_comp]
  rfl

/-- Unit-radius weak compression error in the genuine Hilbert operator norm. -/
theorem compression_exp_error (J : E →ₗᵢ[ℂ] F) (X : F →L[ℂ] F)
    (hX : ‖X‖ ≤ 1) :
    ‖compression J (NormedSpace.exp X) - NormedSpace.exp (compression J X)‖ ≤
      2 * ‖X‖ ^ 2 := by
  have hidentity : compression J (NormedSpace.exp X) - NormedSpace.exp (compression J X) =
      compression J (NormedSpace.exp X - 1 - X) -
        (NormedSpace.exp (compression J X) - 1 - compression J X) := by
    simp only [map_sub, compression_one]
    abel
  rw [hidentity]
  calc
    _ ≤ ‖compression J (NormedSpace.exp X - 1 - X)‖ +
        ‖NormedSpace.exp (compression J X) - 1 - compression J X‖ := norm_sub_le _ _
    _ ≤ ‖X‖ ^ 2 + ‖compression J X‖ ^ 2 := add_le_add
      ((compression_norm_le J _).trans (norm_exp_sub_one_sub_le_sq X hX))
      (norm_exp_sub_one_sub_le_sq _ ((compression_norm_le J X).trans hX))
    _ ≤ 2 * ‖X‖ ^ 2 := by
      nlinarith [compression_norm_le J X, norm_nonneg (compression J X), norm_nonneg X]

/-- This local bound uses an actual real time, not an oracle remainder. -/
theorem compression_flow_error (J : E →ₗᵢ[ℂ] F) (A : F →L[ℂ] F) (t : ℝ)
    (ht : |t| * ‖A‖ ≤ 1) :
    ‖compression J (NormedSpace.exp (t • A)) -
      NormedSpace.exp (t • compression J A)‖ ≤ 2 * t ^ 2 * ‖A‖ ^ 2 := by
  have h := compression_exp_error J (t • A) (by simpa [norm_smul] using ht)
  simpa only [compression_real_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    mul_assoc] using h

/-- The actual flow of a skew-adjoint operator is contractive, including
zero-dimensional Hilbert spaces. -/
theorem skew_exp_norm_le_one (A : E →L[ℂ] E)
    (hA : A ∈ skewAdjoint (E →L[ℂ] E)) : ‖NormedSpace.exp A‖ ≤ 1 := by
  letI : NormedAlgebra ℚ (E →L[ℂ] E) := .restrictScalars ℚ ℂ _
  have hu := NormedSpace.exp_mem_unitary_of_mem_skewAdjoint hA
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  simpa only [one_mul] using le_of_eq (Unitary.norm_map
    (⟨NormedSpace.exp A, hu⟩ : unitary (E →L[ℂ] E)) x)

theorem real_smul_skewAdjoint (A : E →L[ℂ] E)
    (hA : A ∈ skewAdjoint (E →L[ℂ] E)) (t : ℝ) :
    t • A ∈ skewAdjoint (E →L[ℂ] E) := by
  simpa only [skewAdjoint.mem_iff, star_smul, star_trivial, smul_neg] using
    congrArg (fun X => t • X) (skewAdjoint.mem_iff.mp hA)

/-- Both blocks needed in the weak-compression telescoping are actual
contractions; this is derived, not assumed in the compression theorem. -/
theorem compression_flow_norm_le_one (J : E →ₗᵢ[ℂ] F) (A : F →L[ℂ] F)
    (hA : A ∈ skewAdjoint (F →L[ℂ] F)) (t : ℝ) :
    ‖compression J (NormedSpace.exp (t • A))‖ ≤ 1 :=
  (compression_norm_le J _).trans (skew_exp_norm_le_one _ (real_smul_skewAdjoint A hA t))

end Compression

section Repetition

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- Operator powers remain contractions; the base case includes the
zero-dimensional Hilbert space. -/
theorem contraction_pow_norm (K : E →L[ℂ] E) (hK : ‖K‖ ≤ 1) (n : ℕ) :
    ‖K ^ n‖ ≤ 1 := by
  induction n with
  | zero => exact ContinuousLinearMap.norm_id_le
  | succ n ih =>
    rw [pow_succ']
    exact (norm_mul_le _ _).trans ((mul_le_mul hK ih (norm_nonneg _) zero_le_one).trans
      (by norm_num))

/-- Telescoping uses contractivity, never a false invariant-subspace claim. -/
theorem contraction_pow_error (K W : E →L[ℂ] E) (hK : ‖K‖ ≤ 1) (hW : ‖W‖ ≤ 1)
    (n : ℕ) : ‖K ^ n - W ^ n‖ ≤ (n : ℝ) * ‖K - W‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hid : K ^ (n + 1) - W ^ (n + 1) =
        K * (K ^ n - W ^ n) + (K - W) * W ^ n := by
      rw [pow_succ', pow_succ']
      noncomm_ring
    rw [hid]
    calc
      _ ≤ ‖K * (K ^ n - W ^ n)‖ + ‖(K - W) * W ^ n‖ := norm_add_le _ _
      _ ≤ ‖K‖ * ‖K ^ n - W ^ n‖ + ‖K - W‖ * ‖W ^ n‖ :=
        add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ ≤ 1 * ((n : ℝ) * ‖K - W‖) + ‖K - W‖ * 1 :=
        add_le_add (mul_le_mul hK ih (norm_nonneg _) zero_le_one)
          (mul_le_mul_of_nonneg_left (contraction_pow_norm W hW n) (norm_nonneg _))
      _ = ((n + 1 : ℕ) : ℝ) * ‖K - W‖ := by push_cast; ring

/-- Exact fixed-time identity for repetitions of the compressed ideal flow. -/
theorem flow_div_pow (B : E →L[ℂ] E) (t : ℝ) (M : ℕ) (hM : 0 < M) :
    NormedSpace.exp ((t / M) • B) ^ M = NormedSpace.exp (t • B) := by
  letI : NormedAlgebra ℚ (E →L[ℂ] E) := .restrictScalars ℚ ℂ _
  rw [← NormedSpace.exp_nsmul]
  congr 1
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  congr 1
  have hm : (M : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hM)
  field_simp

/-- Quantitative weak compression at a fixed real time. The number of
repetitions is chosen large enough to place each actual step in the proved
unit-radius remainder estimate. There are no supplied local-error oracles. -/
theorem repeated_compression_error (J : E →ₗᵢ[ℂ] F) (A : F →L[ℂ] F)
    (hA : A ∈ skewAdjoint (F →L[ℂ] F)) (t : ℝ) (M : ℕ)
    (hM : 0 < M) (hsmall : |t| * ‖A‖ ≤ (M : ℝ)) :
    ‖(compression J (NormedSpace.exp ((t / M) • A))) ^ M -
      NormedSpace.exp (t • compression J A)‖ ≤ 2 * t ^ 2 * ‖A‖ ^ 2 / M := by
  have hm : (0 : ℝ) < M := by exact_mod_cast hM
  have hstep : |t / (M : ℝ)| * ‖A‖ ≤ 1 := by
    rw [abs_div, abs_of_pos hm, div_mul_eq_mul_div]
    exact (div_le_one hm).2 hsmall
  have herror := compression_flow_error J A (t / M) hstep
  have hbound := contraction_pow_error
    (compression J (NormedSpace.exp ((t / M) • A)))
    (NormedSpace.exp ((t / M) • compression J A))
    (compression_flow_norm_le_one J A hA _)
    (skew_exp_norm_le_one _ (real_smul_skewAdjoint _ (compression_skewAdjoint J A hA) _)) M
  rw [flow_div_pow _ t M hM] at hbound
  refine hbound.trans ((mul_le_mul_of_nonneg_left herror hm.le).trans_eq ?_)
  field_simp

end Repetition

section ComputationalEndpoints

abbrev Hilbert (D : Type*) := EuclideanSpace ℂ D
abbrev Operator (D : Type*) [Fintype D] := Hilbert D →L[ℂ] Hilbert D

variable {D Q : Type*} [Fintype D] [Fintype Q] [DecidableEq D] [DecidableEq Q]

/-- Append one complete computational auxiliary label. `Q` may itself be
a full bitstring type. No auxiliary coordinate is left unspecified. -/
def computationalEmbeddingLinear (a : Q) : Hilbert D →ₗ[ℂ] Hilbert (D × Q) where
  toFun x := WithLp.toLp 2 (fun p => if p.2 = a then x.ofLp p.1 else 0)
  map_add' x y := by
    apply WithLp.ofLp_injective
    funext p
    by_cases hp : p.2 = a <;> simp [hp]
  map_smul' c x := by
    apply WithLp.ofLp_injective
    funext p
    by_cases hp : p.2 = a <;> simp [hp]

omit [DecidableEq D] in
theorem computationalEmbeddingLinear_norm (a : Q) (x : Hilbert D) :
    ‖computationalEmbeddingLinear a x‖ = ‖x‖ := by
  have hsq : ‖computationalEmbeddingLinear a x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp [Fintype.sum_prod_type, computationalEmbeddingLinear, apply_ite]
  nlinarith [norm_nonneg (computationalEmbeddingLinear a x), norm_nonneg x]

def computationalEmbedding (a : Q) : Hilbert D →ₗᵢ[ℂ] Hilbert (D × Q) where
  toLinearMap := computationalEmbeddingLinear a
  norm_map' := computationalEmbeddingLinear_norm a

@[simp] theorem computationalEmbedding_apply (a : Q) (x : Hilbert D) (d : D) (b : Q) :
    (computationalEmbedding a x).ofLp (d, b) = if b = a then x.ofLp d else 0 := rfl

/-- The explicit complete endpoint slice is proved to be the adjoint. -/
def computationalProjection (a : Q) : Hilbert (D × Q) →L[ℂ] Hilbert D :=
  (computationalEmbedding a).toContinuousLinearMap.adjoint

@[simp] theorem computationalProjection_apply (a : Q) (x : Hilbert (D × Q)) (d : D) :
    (computationalProjection a x).ofLp d = x.ofLp (d, a) := by
  have h := ContinuousLinearMap.adjoint_inner_left
    (computationalEmbedding (D := D) a).toContinuousLinearMap (EuclideanSpace.single d 1) x
  apply (star_injective : Function.Injective (star : ℂ → ℂ))
  simpa [computationalProjection, PiLp.inner_apply, Fintype.sum_prod_type,
    computationalEmbedding, computationalEmbeddingLinear, EuclideanSpace.single, apply_ite]
    using h

/-- Literal matrix endpoint, with neither normalization nor a sum over
unobserved ancillary outputs. -/
def computationalBlock (U : Matrix (D × Q) (D × Q) ℂ) (a : Q) : Matrix D D ℂ :=
  fun y x => U (y, a) (x, a)

/-- Coordinate identification ties the actual adjoint compression to the
literal full matrix entry at the complete computational endpoints. -/
theorem compression_eq_computationalBlock
    (U : Matrix (D × Q) (D × Q) ℂ) (a : Q) :
    compression (computationalEmbedding (D := D) a) (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := D × Q) U) =
      Matrix.toEuclideanCLM (𝕜 := ℂ) (n := D) (computationalBlock U a) := by
  ext x y
  change (computationalProjection a
    (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := D × Q) U (computationalEmbedding a x))).ofLp y = _
  rw [computationalProjection_apply, Matrix.ofLp_toEuclideanCLM,
    Matrix.ofLp_toEuclideanCLM]
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, computationalBlock, mul_ite]

/-- Explicit computational version of the fixed-time weak-compression
bound. Both signs of real time and arbitrary finite auxiliary labels are allowed. -/
theorem computational_repeated_compression_error (a : Q) (A : Operator (D × Q))
    (hA : A ∈ skewAdjoint (Operator (D × Q))) (t : ℝ) (M : ℕ)
    (hM : 0 < M) (hsmall : |t| * ‖A‖ ≤ (M : ℝ)) :
    ‖(compression (computationalEmbedding (D := D) a) (NormedSpace.exp ((t / M) • A))) ^ M -
      NormedSpace.exp (t • compression (computationalEmbedding (D := D) a) A)‖ ≤
      2 * t ^ 2 * ‖A‖ ^ 2 / M :=
  repeated_compression_error (computationalEmbedding (D := D) a) A hA t M hM hsmall

end ComputationalEndpoints

end

end AdditiveDichotomyRebuild.WeakCompressionBounds
