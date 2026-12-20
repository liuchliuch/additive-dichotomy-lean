import AdditiveDichotomyRebuild.ReplicaTensorEquations
import AdditiveDichotomyRebuild.SingularUnarySolutions
import AdditiveDichotomyRebuild.PauliSamplingCoordinates
import AdditiveDichotomyRebuild.HermitianSchmidtExpansion
import AdditiveDichotomyRebuild.TwoReplicaRankOneFactors
import AdditiveDichotomyRebuild.LocalAdjointProductRigidity

/-!
# The two-replica channel and equality in its contraction bound

For a two-replica unitary `T`, the channel sends `X` to the normalized
partial trace of `T (X ⊗ I) T†` over the second replica. We identify
the adjoint channel and prove Hilbert–Schmidt contractivity. Equality
holds precisely when the conjugated matrix has the form `Y ⊗ I`.

The module also relates pair coordinates to the native tensor equations
and derives common-factor and product decompositions from properties
of the Gram operator.
-/

namespace AdditiveDichotomyRebuild.TwoReplicaUnitaryRigidity

open GateSemantics TensorMonomialReflection TensorFrameReflection
open ReplicaTensorEquations
open OneSitePauliAlgebra hiding UnaryMatrix
open scoped BigOperators Matrix

noncomputable section
set_option backward.isDefEq.respectTransparency false

abbrev PairMatrix := Matrix (Bit × Bit) (Bit × Bit) ℂ

/-! ## Literal coordinates and normalized partial trace -/

def bitsTwoEquiv : Bits 2 ≃ Bit × Bit where
  toFun x := (x 0, x 1)
  invFun x := ![x.1, x.2]
  left_inv x := by funext i; fin_cases i <;> rfl
  right_inv x := by cases x; rfl

def encodePairMatrix (T : PairMatrix) : LocalMatrix 2 :=
  reindex bitsTwoEquiv bitsTwoEquiv T

def decodePairMatrix (T : LocalMatrix 2) : PairMatrix :=
  reindex bitsTwoEquiv.symm bitsTwoEquiv.symm T

@[simp] theorem decode_encodePairMatrix (T : PairMatrix) :
    decodePairMatrix (encodePairMatrix T) = T := by
  ext i j
  change T (bitsTwoEquiv (bitsTwoEquiv.symm i))
    (bitsTwoEquiv (bitsTwoEquiv.symm j)) = T i j
  simp only [Equiv.apply_symm_apply]

@[simp] theorem encode_decodePairMatrix (T : LocalMatrix 2) :
    encodePairMatrix (decodePairMatrix T) = T := by
  ext i j
  change T (bitsTwoEquiv.symm (bitsTwoEquiv i))
    (bitsTwoEquiv.symm (bitsTwoEquiv j)) = T i j
  simp only [Equiv.symm_apply_apply]

theorem encodePairMatrix_mul (S T : PairMatrix) :
    encodePairMatrix (S * T) = encodePairMatrix S * encodePairMatrix T :=
  reindex_mul _ _ _ _ _

@[simp] theorem encodePairMatrix_one : encodePairMatrix 1 = 1 := reindex_one _

@[simp] theorem encodePairMatrix_adjoint (T : PairMatrix) :
    encodePairMatrix T.conjTranspose = (encodePairMatrix T).conjTranspose := by
  ext i j
  rfl

theorem encodePairMatrix_unitary (T : PairMatrix) :
    IsUnitary (encodePairMatrix T) ↔ IsUnitary T := by
  constructor
  · rintro ⟨hl, hr⟩
    constructor
    · apply SingularUnarySolutions.reindex_injective bitsTwoEquiv bitsTwoEquiv
      have he : encodePairMatrix (T.conjTranspose * T) = encodePairMatrix 1 := by
        simpa only [← encodePairMatrix_mul, ← encodePairMatrix_adjoint,
          ← encodePairMatrix_one] using hl
      simpa only [encodePairMatrix] using he
    · apply SingularUnarySolutions.reindex_injective bitsTwoEquiv bitsTwoEquiv
      have he : encodePairMatrix (T * T.conjTranspose) = encodePairMatrix 1 := by
        simpa only [← encodePairMatrix_mul, ← encodePairMatrix_adjoint,
          ← encodePairMatrix_one] using hr
      simpa only [encodePairMatrix] using he
  · rintro ⟨hl, hr⟩
    constructor
    · rw [← encodePairMatrix_adjoint, ← encodePairMatrix_mul, hl,
        encodePairMatrix_one]
    · rw [← encodePairMatrix_adjoint, ← encodePairMatrix_mul, hr,
        encodePairMatrix_one]

/-- Ordered first/second replica tensor, with its literal entries. -/
def pairTensor (A B : UnaryMatrix) : PairMatrix :=
  fun i j => A i.1 j.1 * B i.2 j.2

def firstLift (A : UnaryMatrix) : PairMatrix := pairTensor A 1

def secondLift (B : UnaryMatrix) : PairMatrix := pairTensor 1 B

/-- One half of the second-factor partial trace, not the unnormalized trace. -/
def marginal (Y : PairMatrix) : UnaryMatrix :=
  fun i j => (Y (i, 0) (j, 0) + Y (i, 1) (j, 1)) / 2

@[simp] theorem pairTensor_one : pairTensor 1 1 = 1 := by
  ext i j
  rcases i with ⟨i, a⟩
  rcases j with ⟨j, b⟩
  by_cases hij : i = j <;> by_cases hab : a = b <;>
    simp [pairTensor, Matrix.one_apply, Prod.mk.injEq, hij, hab]

theorem pairTensor_mul (A B C D : UnaryMatrix) :
    pairTensor A B * pairTensor C D = pairTensor (A * C) (B * D) := by
  ext i j
  rcases i with ⟨i, a⟩
  rcases j with ⟨j, b⟩
  simp [pairTensor, Matrix.mul_apply, Fintype.sum_prod_type,
    Fin.sum_univ_two]
  ring

@[simp] theorem pairTensor_adjoint (A B : UnaryMatrix) :
    (pairTensor A B).conjTranspose = pairTensor A.conjTranspose B.conjTranspose := by
  ext i j
  simp [pairTensor, Matrix.conjTranspose_apply, star_mul, mul_comm]

@[simp] theorem firstLift_one : firstLift 1 = 1 := pairTensor_one

@[simp] theorem firstLift_mul (A B : UnaryMatrix) :
    firstLift (A * B) = firstLift A * firstLift B := by
  simp [firstLift, pairTensor_mul]

@[simp] theorem firstLift_adjoint (A : UnaryMatrix) :
    firstLift A.conjTranspose = (firstLift A).conjTranspose := by
  simp [firstLift]

@[simp] theorem marginal_firstLift (A : UnaryMatrix) : marginal (firstLift A) = A := by
  ext i j
  simp [marginal, firstLift, pairTensor]

@[simp] theorem marginal_one : marginal 1 = 1 := by
  simpa only [firstLift_one] using marginal_firstLift (1 : UnaryMatrix)

@[simp] theorem marginal_add (Y Z : PairMatrix) :
    marginal (Y + Z) = marginal Y + marginal Z := by
  ext i j
  simp only [marginal, Matrix.add_apply]
  ring

@[simp] theorem marginal_sub (Y Z : PairMatrix) :
    marginal (Y - Z) = marginal Y - marginal Z := by
  ext i j
  simp only [marginal, Matrix.sub_apply]
  ring

@[simp] theorem marginal_smul (c : ℂ) (Y : PairMatrix) :
    marginal (c • Y) = c • marginal Y := by
  ext i j
  simp only [marginal, Matrix.smul_apply, smul_eq_mul]
  ring

@[simp] theorem marginal_adjoint (Y : PairMatrix) :
    marginal Y.conjTranspose = (marginal Y).conjTranspose := by
  ext i j
  simp [marginal, Matrix.conjTranspose_apply]

def marginalLinear : PairMatrix →ₗ[ℂ] UnaryMatrix where
  toFun := marginal
  map_add' := marginal_add
  map_smul' := marginal_smul

/-- The source channel, with exactly its order of conjugation and factor 1/2. -/
def channel (T : PairMatrix) (X : UnaryMatrix) : UnaryMatrix :=
  marginal (T * firstLift X * T.conjTranspose)

def channelLinear (T : PairMatrix) : UnaryMatrix →ₗ[ℂ] UnaryMatrix where
  toFun := channel T
  map_add' X Y := by
    have h : firstLift (X + Y) = firstLift X + firstLift Y := by
      ext i j; simp [firstLift, pairTensor, add_mul]
    simp [channel, h, mul_add, add_mul]
  map_smul' c X := by
    have h : firstLift (c • X) = c • firstLift X := by
      ext i j; simp [firstLift, pairTensor, mul_assoc]
    simp [channel, h, smul_mul_assoc, mul_smul_comm]

@[simp] theorem channel_one {T : PairMatrix} (hT : IsUnitary T) : channel T 1 = 1 := by
  simp [channel, hT.2]

theorem channel_adjoint (T : PairMatrix) (X : UnaryMatrix) :
    channel T X.conjTranspose = (channel T X).conjTranspose := by
  simp only [channel, ← marginal_adjoint, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, ← firstLift_adjoint, Matrix.mul_assoc]

/-- Trace preservation is the usual complex matrix trace, not a formal axiom. -/
theorem trace_marginal (Y : PairMatrix) :
    Matrix.trace (marginal Y) = Matrix.trace Y / 2 := by
  simp [Matrix.trace, marginal, Fintype.sum_prod_type, Fin.sum_univ_two]
  ring

theorem trace_pairTensor (A B : UnaryMatrix) :
    Matrix.trace (pairTensor A B) = Matrix.trace A * Matrix.trace B := by
  simp [Matrix.trace, pairTensor, Fintype.sum_prod_type, Fin.sum_univ_two]
  ring

theorem trace_firstLift (A : UnaryMatrix) :
    Matrix.trace (firstLift A) = 2 * Matrix.trace A := by
  rw [firstLift, trace_pairTensor]
  simp [Matrix.trace, Fin.sum_univ_two]
  ring

theorem trace_unitary_conjugation {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : Matrix ι ι ℂ} (hT : IsUnitary T) (Y : Matrix ι ι ℂ) :
    Matrix.trace (T * Y * T.conjTranspose) = Matrix.trace Y := by
  rw [Matrix.trace_mul_comm (T * Y) T.conjTranspose,
    ← Matrix.mul_assoc, hT.1, one_mul]

theorem channel_trace {T : PairMatrix} (hT : IsUnitary T) (X : UnaryMatrix) :
    Matrix.trace (channel T X) = Matrix.trace X := by
  rw [channel, trace_marginal, trace_unitary_conjugation hT, trace_firstLift]
  ring

theorem channel_hermitian (T : PairMatrix) {X : UnaryMatrix}
    (hX : Hermitian X) : Hermitian (channel T X) := by
  change (channel T X).conjTranspose = channel T X
  rw [← channel_adjoint, hX]

theorem channel_traceless {T : PairMatrix} (hT : IsUnitary T) {X : UnaryMatrix}
    (hX : Matrix.trace X = 0) : Matrix.trace (channel T X) = 0 := by
  rw [channel_trace hT, hX]

/-! ## The actual Hilbert–Schmidt adjoint and F = Phi* Phi -/

def hsPair {ι : Type*} [Fintype ι] (X Y : Matrix ι ι ℂ) : ℂ :=
  Matrix.trace (X.conjTranspose * Y)

/-- This is an identity of finite sums. Its factor 2 matters in the
contraction/equality argument. -/
theorem hsPair_firstLift (X : UnaryMatrix) (Y : PairMatrix) :
    hsPair (firstLift X) Y = 2 * hsPair X (marginal Y) := by
  simp [hsPair, Matrix.trace, Matrix.mul_apply, Matrix.conjTranspose_apply,
    firstLift, pairTensor, marginal, Fintype.sum_prod_type, Fin.sum_univ_two,
    Matrix.one_apply]
  ring

theorem hsPair_channel (T : PairMatrix) (X Y : UnaryMatrix) :
    hsPair X (channel T Y) = hsPair (channel T.conjTranspose X) Y := by
  have hleft := hsPair_firstLift X (T * firstLift Y * T.conjTranspose)
  have hright := hsPair_firstLift Y (T.conjTranspose * firstLift X * T)
  have hcycle :
      hsPair (firstLift X) (T * firstLift Y * T.conjTranspose) =
      hsPair (T.conjTranspose * firstLift X * T) (firstLift Y) := by
    simp only [hsPair, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc
      Matrix.trace ((firstLift X).conjTranspose * (T * firstLift Y * T.conjTranspose)) =
          Matrix.trace (((firstLift X).conjTranspose * T * firstLift Y) * T.conjTranspose) := by
        congr 1 <;> noncomm_ring
      _ = Matrix.trace (T.conjTranspose *
          ((firstLift X).conjTranspose * T * firstLift Y)) :=
        Matrix.trace_mul_comm _ _
      _ = Matrix.trace (T.conjTranspose * ((firstLift X).conjTranspose * T) *
          firstLift Y) := by congr 1 <;> noncomm_ring
  have hsymP (A B : PairMatrix) : star (hsPair A B) = hsPair B A := by
    simp only [hsPair, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
  have hsymU (A B : UnaryMatrix) : star (hsPair A B) = hsPair B A := by
    simp only [hsPair, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
  have hright' : hsPair (T.conjTranspose * firstLift X * T) (firstLift Y) =
      2 * hsPair (marginal (T.conjTranspose * firstLift X * T)) Y := by
    calc
      _ = star (hsPair (firstLift Y) (T.conjTranspose * firstLift X * T)) :=
        (hsymP _ _).symm
      _ = star (2 * hsPair Y (marginal (T.conjTranspose * firstLift X * T))) :=
        congrArg (fun z : ℂ => star z) hright
      _ = _ := by rw [star_mul', hsymU]; norm_num
  have hmain : (2 : ℂ) * hsPair X (channel T Y) =
      2 * hsPair (channel T.conjTranspose X) Y := by
    calc
      (2 : ℂ) * hsPair X (channel T Y) =
          hsPair (firstLift X) (T * firstLift Y * T.conjTranspose) := hleft.symm
      _ = hsPair (T.conjTranspose * firstLift X * T) (firstLift Y) := hcycle
      _ = 2 * hsPair (channel T.conjTranspose X) Y := by
        simpa only [channel, Matrix.conjTranspose_conjTranspose, mul_comm] using hright'
  exact (mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0)) hmain

/-- An explicit formula for the Hilbert–Schmidt adjoint, proved above. -/
def adjointChannel (T : PairMatrix) : UnaryMatrix →ₗ[ℂ] UnaryMatrix :=
  channelLinear T.conjTranspose

def channelGram (T : PairMatrix) : UnaryMatrix →ₗ[ℂ] UnaryMatrix :=
  (adjointChannel T).comp (channelLinear T)

@[simp] theorem channelGram_apply (T : PairMatrix) (X : UnaryMatrix) :
    channelGram T X = channel T.conjTranspose (channel T X) := rfl

theorem hsPair_channelGram (T : PairMatrix) (X Y : UnaryMatrix) :
    hsPair X (channelGram T Y) = hsPair (channel T X) (channel T Y) := by
  simpa only [channelGram_apply, Matrix.conjTranspose_conjTranspose] using
    hsPair_channel T.conjTranspose X (channel T Y)

theorem channelGram_selfAdjoint (T : PairMatrix) (X Y : UnaryMatrix) :
    hsPair X (channelGram T Y) = hsPair (channelGram T X) Y := by
  rw [hsPair_channelGram]
  exact hsPair_channel T (channel T X) Y

@[simp] theorem channelGram_one {T : PairMatrix} (hT : IsUnitary T) :
    channelGram T 1 = 1 := by
  rw [channelGram_apply, channel_one hT,
    channel_one (conjTranspose_isUnitary hT)]

theorem channelGram_hermitian (T : PairMatrix) {X : UnaryMatrix}
    (hX : Hermitian X) : Hermitian (channelGram T X) :=
  channel_hermitian T.conjTranspose (channel_hermitian T hX)

theorem channelGram_traceless {T : PairMatrix} (hT : IsUnitary T)
    {X : UnaryMatrix} (hX : Matrix.trace X = 0) :
    Matrix.trace (channelGram T X) = 0 :=
  channel_traceless (conjTranspose_isUnitary hT) (channel_traceless hT hX)

/-! ## Orthogonal projection and the equality criterion, without spectral axioms -/

/-- Squared Hilbert–Schmidt norm. This is not the supremum norm on a Pi type. -/
def hsNormSq {ι : Type*} [Fintype ι] (Y : Matrix ι ι ℂ) : ℝ :=
  (hsPair Y Y).re

theorem hsNormSq_entries {ι : Type*} [Fintype ι] (Y : Matrix ι ι ℂ) :
    hsNormSq Y = ∑ i, ∑ j, ((Y i j).re ^ 2 + (Y i j).im ^ 2) := by
  classical
  unfold hsNormSq hsPair
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Complex.re_sum, Complex.star_def,
    Complex.mul_re, Complex.conj_re, Complex.conj_im]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem hsNormSq_nonneg {ι : Type*} [Fintype ι] (Y : Matrix ι ι ℂ) :
    0 ≤ hsNormSq Y := by
  rw [hsNormSq_entries]
  exact Finset.sum_nonneg (fun i _ => Finset.sum_nonneg
    (fun j _ => add_nonneg (sq_nonneg _) (sq_nonneg _)))

theorem hsNormSq_eq_zero_iff {ι : Type*} [Fintype ι] (Y : Matrix ι ι ℂ) :
    hsNormSq Y = 0 ↔ Y = 0 := by
  classical
  constructor
  · intro h
    rw [hsNormSq_entries] at h
    ext i j
    have hij : (Y i j).re ^ 2 + (Y i j).im ^ 2 ≤
        ∑ a, ∑ b, ((Y a b).re ^ 2 + (Y a b).im ^ 2) := by
      exact (Finset.single_le_sum
        (fun b _ => add_nonneg (sq_nonneg (Y i b).re) (sq_nonneg (Y i b).im))
        (Finset.mem_univ j)).trans
        (Finset.single_le_sum (fun a _ => Finset.sum_nonneg
          (fun b _ => add_nonneg (sq_nonneg (Y a b).re) (sq_nonneg (Y a b).im)))
          (Finset.mem_univ i))
    rw [h] at hij
    apply Complex.ext <;> simp only [Matrix.zero_apply, Complex.zero_re, Complex.zero_im]
    · nlinarith [sq_nonneg (Y i j).im]
    · nlinarith [sq_nonneg (Y i j).re]
  · rintro rfl
    simp [hsNormSq_entries]

theorem hsNormSq_firstLift (X : UnaryMatrix) :
    hsNormSq (firstLift X) = 2 * hsNormSq X := by
  unfold hsNormSq
  rw [hsPair_firstLift, marginal_firstLift]
  simp

theorem hsNormSq_unitary_conjugation {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : Matrix ι ι ℂ} (hT : IsUnitary T) (Y : Matrix ι ι ℂ) :
    hsNormSq (T * Y * T.conjTranspose) = hsNormSq Y := by
  unfold hsNormSq hsPair
  have h : (T * Y * T.conjTranspose).conjTranspose *
      (T * Y * T.conjTranspose) = T * (Y.conjTranspose * Y) * T.conjTranspose := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc
      T * (Y.conjTranspose * T.conjTranspose) * (T * Y * T.conjTranspose) =
          T * Y.conjTranspose * (T.conjTranspose * T) * Y * T.conjTranspose := by
        noncomm_ring
      _ = T * (Y.conjTranspose * Y) * T.conjTranspose := by
        rw [hT.1]
        simp only [mul_one, Matrix.mul_assoc]
  rw [h, trace_unitary_conjugation hT]

def localProjection (Y : PairMatrix) : PairMatrix := firstLift (marginal Y)

@[simp] theorem localProjection_idempotent (Y : PairMatrix) :
    localProjection (localProjection Y) = localProjection Y := by
  simp [localProjection]

/-- Exact Pythagoras for the actual normalized partial trace. Proved by
finite entries, so it needs no external orthogonal-projection hypothesis. -/
theorem hsNormSq_projection_split (Y : PairMatrix) :
    hsNormSq Y = 2 * hsNormSq (marginal Y) +
      hsNormSq (Y - localProjection Y) := by
  simp [hsNormSq_entries, localProjection, firstLift, pairTensor, marginal,
    Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.one_apply,
    Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im,
    Complex.normSq]
  ring

theorem marginal_contraction (Y : PairMatrix) :
    2 * hsNormSq (marginal Y) ≤ hsNormSq Y := by
  rw [hsNormSq_projection_split]
  exact le_add_of_nonneg_right (hsNormSq_nonneg _)

theorem marginal_norm_equality_iff (Y : PairMatrix) :
    2 * hsNormSq (marginal Y) = hsNormSq Y ↔ localProjection Y = Y := by
  rw [hsNormSq_projection_split]
  constructor
  · intro h
    have hz : hsNormSq (Y - localProjection Y) = 0 := by linarith
    exact (sub_eq_zero.mp ((hsNormSq_eq_zero_iff _).mp hz)).symm
  · intro h
    rw [h, sub_self]
    simp [hsNormSq_entries]

theorem localProjection_fixed_iff (Y : PairMatrix) :
    localProjection Y = Y ↔ ∃ X : UnaryMatrix, Y = firstLift X := by
  constructor
  · intro h
    exact ⟨marginal Y, h.symm⟩
  · rintro ⟨X, rfl⟩
    simp [localProjection]

/-- The bistochastic channel is contractive in Hilbert–Schmidt norm. -/
theorem channel_contraction {T : PairMatrix} (hT : IsUnitary T) (X : UnaryMatrix) :
    hsNormSq (channel T X) ≤ hsNormSq X := by
  have h := marginal_contraction (T * firstLift X * T.conjTranspose)
  rw [hsNormSq_unitary_conjugation hT, hsNormSq_firstLift] at h
  change 2 * hsNormSq (channel T X) ≤ 2 * hsNormSq X at h
  linarith

/-- Equality means the conjugated first-replica observable is genuinely in
M₂(C) tensor I. This is the source's singular-value-one algebra bridge. -/
theorem channel_norm_equality_iff {T : PairMatrix} (hT : IsUnitary T)
    (X : UnaryMatrix) :
    hsNormSq (channel T X) = hsNormSq X ↔
      ∃ Y : UnaryMatrix, T * firstLift X * T.conjTranspose = firstLift Y := by
  have he := marginal_norm_equality_iff (T * firstLift X * T.conjTranspose)
  rw [hsNormSq_unitary_conjugation hT, hsNormSq_firstLift,
    localProjection_fixed_iff] at he
  change (2 * hsNormSq (channel T X) = 2 * hsNormSq X) ↔ _ at he
  constructor
  · intro h
    exact he.mp (congrArg (fun r : ℝ => 2 * r) h)
  · intro h
    have hh := he.mpr h
    linarith

theorem channelGram_nonnegative (T : PairMatrix) (X : UnaryMatrix) :
    0 ≤ (hsPair X (channelGram T X)).re := by
  rw [hsPair_channelGram]
  exact hsNormSq_nonneg _

theorem channelGram_le_identity {T : PairMatrix} (hT : IsUnitary T)
    (X : UnaryMatrix) : (hsPair X (channelGram T X)).re ≤ hsNormSq X := by
  rw [hsPair_channelGram]
  exact channel_contraction hT X

theorem channelGram_fixed_local {T : PairMatrix} (hT : IsUnitary T)
    {X : UnaryMatrix} (hX : channelGram T X = X) :
    ∃ Y : UnaryMatrix, T * firstLift X * T.conjTranspose = firstLift Y := by
  apply (channel_norm_equality_iff hT X).mp
  change (hsPair (channel T X) (channel T X)).re = (hsPair X X).re
  rw [← hsPair_channelGram, hX]


/-! ## Actual nonzero eigenvectors have eigenvalues in [0,1] -/

theorem hsPair_smul_right {ι : Type*} [Fintype ι]
    (X Y : Matrix ι ι ℂ) (c : ℂ) : hsPair X (c • Y) = c * hsPair X Y := by
  simp [hsPair, mul_smul_comm, Matrix.trace_smul]

theorem channelGram_eigenvalue_bounds {T : PairMatrix} (hT : IsUnitary T)
    {X : UnaryMatrix} (hX : X ≠ 0) {μ : ℝ}
    (he : channelGram T X = (μ : ℂ) • X) : 0 ≤ μ ∧ μ ≤ 1 := by
  have hpos : 0 < hsNormSq X := lt_of_le_of_ne (hsNormSq_nonneg X)
    (Ne.symm (fun hz => hX ((hsNormSq_eq_zero_iff X).mp hz)))
  have heq : (hsPair X (channelGram T X)).re = μ * hsNormSq X := by
    rw [he, hsPair_smul_right]
    simp [hsNormSq, Complex.mul_re]
  have hlo := channelGram_nonnegative T X
  have hhi := channelGram_le_identity hT X
  rw [heq] at hlo hhi
  constructor <;> nlinarith

/-! ## The actual Pauli expansion and the correlation cofactors -/

abbrev PauliIndex := Fin 4
abbrev CorrelationIndex := Fin 3
abbrev CorrelationMatrix := Matrix CorrelationIndex CorrelationIndex ℝ

def pairPauli (a b : PauliIndex) : PairMatrix :=
  pairTensor (PauliSamplingCoordinates.unaryPauli a)
    (PauliSamplingCoordinates.unaryPauli b)

def sigma (a : CorrelationIndex) : UnaryMatrix :=
  PauliSamplingCoordinates.unaryPauli a.succ

def pairCoefficient (Y : PairMatrix) (a b : PauliIndex) : ℂ :=
  Matrix.trace (pairPauli a b * Y) / 4

def realPairCoefficient (Y : PairMatrix) (a b : PauliIndex) : ℝ :=
  (pairCoefficient Y a b).re

def correlation (Y : PairMatrix) : CorrelationMatrix :=
  fun a b => realPairCoefficient Y a.succ b.succ

@[simp] theorem pairPauli_hermitian (a b : PauliIndex) :
    (pairPauli a b).conjTranspose = pairPauli a b := by
  simp [pairPauli]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Completeness is checked in the full complex 4-by-4 space, not assumed
only for Hermitian inputs. All sixteen coordinates are literal traces. -/
theorem pairPauli_complete (Y : PairMatrix) :
    Y = ∑ a : PauliIndex, ∑ b : PauliIndex, pairCoefficient Y a b • pairPauli a b := by
  ext i j
  rcases i with ⟨i, u⟩
  rcases j with ⟨j, v⟩
  fin_cases i <;> fin_cases j <;> fin_cases u <;> fin_cases v <;>
    apply Complex.ext <;>
    simp [pairCoefficient, pairPauli, pairTensor,
      PauliSamplingCoordinates.unaryPauli, pauliX, pauliY, pauliZ,
      Matrix.trace, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_succ,
      Matrix.one_apply, Complex.mul_re, Complex.mul_im,
      Complex.div_re, Complex.div_im, Complex.normSq] <;> ring

theorem pairCoefficient_real {Y : PairMatrix} (hY : Y.conjTranspose = Y)
    (a b : PauliIndex) : (realPairCoefficient Y a b : ℂ) = pairCoefficient Y a b := by
  have ht := PauliSamplingCoordinates.trace_mul_star_of_hermitian
    (pairPauli a b) Y (pairPauli_hermitian a b) hY
  have hc : star (pairCoefficient Y a b) = pairCoefficient Y a b := by
    simpa [pairCoefficient] using congrArg (fun z : ℂ => z / 4) ht
  have hi := congrArg Complex.im hc
  apply Complex.ext
  · rfl
  · simp only [Complex.star_def, Complex.conj_im] at hi
    change 0 = (pairCoefficient Y a b).im
    linarith

theorem pairPauli_complete_real {Y : PairMatrix} (hY : Y.conjTranspose = Y) :
    Y = ∑ a : PauliIndex, ∑ b : PauliIndex,
      (realPairCoefficient Y a b : ℂ) • pairPauli a b := by
  simpa only [pairCoefficient_real hY] using pairPauli_complete Y

/-- Vanishing marginal removes the complete I-on-second-factor column,
including the scalar coefficient. -/
theorem pairCoefficient_first_zero {Y : PairMatrix} (hY : marginal Y = 0)
    (a : PauliIndex) : pairCoefficient Y a 0 = 0 := by
  have h := hsPair_firstLift (PauliSamplingCoordinates.unaryPauli a) Y
  have hpa : pairPauli a 0 = firstLift (PauliSamplingCoordinates.unaryPauli a) := rfl
  rw [hY] at h
  simp only [hsPair, ← firstLift_adjoint,
    PauliSamplingCoordinates.unaryPauli_hermitian, mul_zero, Matrix.trace_zero,
    mul_zero] at h
  simp only [pairCoefficient, hpa, h, zero_div]

/-- This is exactly I tensor b.sigma plus the real correlation tensor. -/
def zeroMarginalForm (b : CorrelationIndex → ℝ) (C : CorrelationMatrix) : PairMatrix :=
  (∑ j, (b j : ℂ) • secondLift (sigma j)) +
    ∑ i, ∑ j, (C i j : ℂ) • pairTensor (sigma i) (sigma j)

theorem zero_marginal_hermitian_expansion {Y : PairMatrix}
    (hH : Y.conjTranspose = Y) (hY : marginal Y = 0) :
    Y = zeroMarginalForm (fun j => realPairCoefficient Y 0 j.succ) (correlation Y) := by
  have hz (a : PauliIndex) : realPairCoefficient Y a 0 = 0 := by
    simp [realPairCoefficient, pairCoefficient_first_zero hY a]
  calc
    Y = ∑ a : PauliIndex, ∑ b : PauliIndex,
        (realPairCoefficient Y a b : ℂ) • pairPauli a b := pairPauli_complete_real hH
    _ = zeroMarginalForm (fun j => realPairCoefficient Y 0 j.succ) (correlation Y) := by
      simp [zeroMarginalForm, correlation, Fin.sum_univ_succ, hz,
        pairPauli, sigma, secondLift, PauliSamplingCoordinates.unaryPauli]

/-- The signed 2-by-2 cofactors, in the source's row/column convention. -/
def cofactor3 (C : CorrelationMatrix) : CorrelationMatrix :=
  !![C 1 1 * C 2 2 - C 1 2 * C 2 1,
       C 1 2 * C 2 0 - C 1 0 * C 2 2,
       C 1 0 * C 2 1 - C 1 1 * C 2 0;
     C 0 2 * C 2 1 - C 0 1 * C 2 2,
       C 0 0 * C 2 2 - C 0 2 * C 2 0,
       C 0 1 * C 2 0 - C 0 0 * C 2 1;
     C 0 1 * C 1 2 - C 0 2 * C 1 1,
       C 0 2 * C 1 0 - C 0 0 * C 1 2,
       C 0 0 * C 1 1 - C 0 1 * C 1 0]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Source equation tensor:pauli-cofactor, with its minus sign and factor 2.
The unary b term cancels from every correlation coefficient. -/
theorem square_correlation_cofactor (b : CorrelationIndex → ℝ)
    (C : CorrelationMatrix) (i j : CorrelationIndex) :
    correlation (zeroMarginalForm b C * zeroMarginalForm b C) i j =
      -2 * cofactor3 C i j := by
  fin_cases i <;> fin_cases j <;>
    simp [correlation, realPairCoefficient, pairCoefficient, pairPauli,
      zeroMarginalForm, secondLift, pairTensor, sigma,
      PauliSamplingCoordinates.unaryPauli, pauliX, pauliY, pauliZ, cofactor3,
      Matrix.trace, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_succ,
      Matrix.one_apply, Complex.mul_re, Complex.mul_im,
      Complex.div_re, Complex.div_im, Complex.normSq] <;> ring

@[simp] theorem correlation_scalar (z : ℂ) : correlation (z • (1 : PairMatrix)) = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [correlation, realPairCoefficient, pairCoefficient, pairPauli, pairTensor,
      PauliSamplingCoordinates.unaryPauli, pauliX, pauliY, pauliZ,
      Matrix.trace, Matrix.mul_apply, Fintype.sum_prod_type,
      Fin.sum_univ_succ, Matrix.one_apply]

theorem cofactor_zero_of_scalar_square {b : CorrelationIndex → ℝ}
    {C : CorrelationMatrix} {z : ℂ}
    (h : zeroMarginalForm b C * zeroMarginalForm b C = z • (1 : PairMatrix)) :
    cofactor3 C = 0 := by
  ext i j
  have hh := square_correlation_cofactor b C i j
  rw [h, correlation_scalar] at hh
  change 0 = -2 * cofactor3 C i j at hh
  change cofactor3 C i j = 0
  linarith

set_option maxHeartbeats 1000000 in
/-- Vanishing of the nine concrete cofactors is precisely vanishing of
all polynomial minors, including redundant or reordered index choices. -/
theorem vanishingMinors_of_cofactor_zero {C : CorrelationMatrix}
    (h : cofactor3 C = 0) : TwoReplicaRankOneFactors.VanishingMinors C := by
  have hc (i j : CorrelationIndex) : cofactor3 C i j = 0 :=
    congrFun (congrFun h i) j
  have h00 := hc 0 0
  have h01 := hc 0 1
  have h02 := hc 0 2
  have h10 := hc 1 0
  have h11 := hc 1 1
  have h12 := hc 1 2
  have h20 := hc 2 0
  have h21 := hc 2 1
  have h22 := hc 2 2
  simp [cofactor3] at h00 h01 h02 h10 h11 h12 h20 h21 h22
  intro i k j l
  fin_cases i <;> fin_cases k <;> fin_cases j <;> fin_cases l <;>
    simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    nlinarith only [h00, h01, h02, h10, h11, h12, h20, h21, h22]

/-- Applied to an actual Hermitian operator, rather than a supplied formal
correlation expansion. The expansion and all minor equations are derived. -/
theorem correlation_vanishingMinors {Y : PairMatrix}
    (hH : Y.conjTranspose = Y) (hY : marginal Y = 0)
    {z : ℂ} (hsq : Y * Y = z • (1 : PairMatrix)) :
    TwoReplicaRankOneFactors.VanishingMinors (correlation Y) := by
  have he := zero_marginal_hermitian_expansion hH hY
  rw [he] at hsq
  exact vanishingMinors_of_cofactor_zero (cofactor_zero_of_scalar_square hsq)

/-! ## The common-right commutator really produces a common left axis -/

/-- The two operands have a common, not necessarily unit, right axis q. -/
def rightFactorForm (b a q : Coordinates) : PairMatrix :=
  secondLift (axis b) + pairTensor (axis a) (axis q)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem marginal_common_right_commutator (b a d c q : Coordinates) :
    marginal (rightFactorForm b a q * rightFactorForm d c q -
      rightFactorForm d c q * rightFactorForm b a q) =
      ((2 * Complex.I) * (normSq q : ℂ)) • axis (cross a c) := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [marginal, rightFactorForm, secondLift, pairTensor, axis, matrix,
      cross, normSq, dot, Matrix.mul_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, Matrix.one_apply, Complex.mul_re, Complex.mul_im,
      Complex.div_re, Complex.div_im, Complex.normSq] <;> ring

theorem common_right_cross_zero {b a d c q : Coordinates}
    (hq : q ≠ zeroCoordinates)
    (hm : marginal (rightFactorForm b a q * rightFactorForm d c q -
      rightFactorForm d c q * rightFactorForm b a q) = 0) :
    cross a c = zeroCoordinates := by
  rw [marginal_common_right_commutator] at hm
  have hnorm : (normSq q : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (normSq_pos_of_ne_zero hq))
  have hcoef : (2 * Complex.I) * (normSq q : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) hnorm
  have hz : axis (cross a c) = 0 := (smul_eq_zero.mp hm).resolve_left hcoef
  exact (matrix_eq_zero_iff 0 (cross a c)).mp hz |>.2

theorem common_right_parallel {b a d c q : Coordinates}
    (hq : q ≠ zeroCoordinates) (ha : a ≠ zeroCoordinates)
    (hm : marginal (rightFactorForm b a q * rightFactorForm d c q -
      rightFactorForm d c q * rightFactorForm b a q) = 0) :
    ∃ r : ℝ, c = scale r a :=
  (cross_eq_zero_iff_parallel ha).mp (common_right_cross_zero hq hm)

/-- A common left axis commutes with every operator in that form. -/
theorem first_axis_commutes_left_form (p b c : Coordinates) :
    firstLift (axis p) * (secondLift (axis b) + pairTensor (axis p) (axis c)) =
      (secondLift (axis b) + pairTensor (axis p) (axis c)) * firstLift (axis p) := by
  simp only [firstLift, secondLift, mul_add, add_mul, pairTensor_mul,
    one_mul, mul_one]


/-! ## Apply the common-factor theorem to the actual conjugated algebra -/

theorem channelGram_zero_iff (T : PairMatrix) (X : UnaryMatrix) :
    channelGram T X = 0 ↔ channel T X = 0 := by
  constructor
  · intro h
    apply (hsNormSq_eq_zero_iff _).mp
    change (hsPair (channel T X) (channel T X)).re = 0
    rw [← hsPair_channelGram, h]
    simp [hsPair]
  · intro h
    change channelLinear T.conjTranspose (channel T X) = 0
    rw [h, map_zero]

private theorem real_smul_pair_eq (r : ℝ) (Y : PairMatrix) :
    r • Y = (r : ℂ) • Y := by
  ext i j
  change r • Y i j = (r : ℂ) * Y i j
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]

/-- The correlation coefficients form a literal real-linear map on all
complex matrices. Hermiticity is not needed for this linearity statement. -/
def correlationLinear : PairMatrix →ₗ[ℝ] CorrelationMatrix where
  toFun := correlation
  map_add' Y Z := by
    ext i j
    simp [correlation, realPairCoefficient, pairCoefficient,
      mul_add, Matrix.trace_add, add_div]
  map_smul' r Y := by
    rw [real_smul_pair_eq]
    ext i j
    simp [correlation, realPairCoefficient, pairCoefficient,
      mul_smul_comm, Matrix.trace_smul, smul_eq_mul,
      Complex.mul_re, Complex.div_re, Complex.div_im, Complex.normSq]
    ring

def coordinatesAxis (v : CorrelationIndex → ℝ) : UnaryMatrix :=
  axis ⟨v 0, v 1, v 2⟩

/-- Range parametrization of the *actual* conjugate of the first replica's
traceless Hermitian matrices. No abstract copy of M₂ is an input. -/
def conjugatedAxisLinear (T : PairMatrix) :
    (CorrelationIndex → ℝ) →ₗ[ℝ] PairMatrix where
  toFun v := T * firstLift (coordinatesAxis v) * T.conjTranspose
  map_add' v w := by
    have he : firstLift (coordinatesAxis (v + w)) =
        firstLift (coordinatesAxis v) + firstLift (coordinatesAxis w) := by
      ext i j
      rcases i with ⟨i, a⟩
      rcases j with ⟨j, b⟩
      fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
        simp [firstLift, pairTensor, coordinatesAxis, axis, matrix,
          Complex.mul_re, Complex.mul_im] <;> ring
    rw [he, mul_add, add_mul]
  map_smul' r v := by
    have he : firstLift (coordinatesAxis (r • v)) =
        r • firstLift (coordinatesAxis v) := by
      rw [real_smul_pair_eq]
      ext i j
      rcases i with ⟨i, a⟩
      rcases j with ⟨j, b⟩
      fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
        simp [firstLift, pairTensor, coordinatesAxis, axis, matrix,
          Complex.mul_re, Complex.mul_im] <;> ring
    rw [he, mul_smul_comm, smul_mul_assoc]
    rfl

theorem conjugatedAxis_hermitian (T : PairMatrix) (v : CorrelationIndex → ℝ) :
    (conjugatedAxisLinear T v).conjTranspose = conjugatedAxisLinear T v := by
  change (T * firstLift (coordinatesAxis v) * T.conjTranspose).conjTranspose =
    T * firstLift (coordinatesAxis v) * T.conjTranspose
  have hh : (coordinatesAxis v).conjTranspose = coordinatesAxis v := matrix_hermitian _ _
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    ← firstLift_adjoint, hh, Matrix.mul_assoc]

theorem conjugatedAxis_square {T : PairMatrix} (hT : IsUnitary T)
    (v : CorrelationIndex → ℝ) :
    conjugatedAxisLinear T v * conjugatedAxisLinear T v =
      (normSq ⟨v 0, v 1, v 2⟩ : ℂ) • (1 : PairMatrix) := by
  let X := coordinatesAxis v
  have hX : X * X = (normSq ⟨v 0, v 1, v 2⟩ : ℂ) • (1 : UnaryMatrix) :=
    axis_square _
  have hlift (c : ℂ) : firstLift (c • (1 : UnaryMatrix)) = c • (1 : PairMatrix) := by
    ext i j
    change (c * (1 : UnaryMatrix) i.1 j.1) * (1 : UnaryMatrix) i.2 j.2 = _
    have he := congrFun (congrFun pairTensor_one i) j
    change (1 : UnaryMatrix) i.1 j.1 * (1 : UnaryMatrix) i.2 j.2 =
      (1 : PairMatrix) i j at he
    simpa only [mul_assoc, he, Matrix.smul_apply, smul_eq_mul]
  change (T * firstLift X * T.conjTranspose) *
    (T * firstLift X * T.conjTranspose) = _
  calc
    (T * firstLift X * T.conjTranspose) * (T * firstLift X * T.conjTranspose) =
        T * firstLift X * (T.conjTranspose * T) * firstLift X * T.conjTranspose := by
      noncomm_ring
    _ = T * firstLift (X * X) * T.conjTranspose := by
      rw [hT.1, mul_one, firstLift_mul]
      simp only [Matrix.mul_assoc]
    _ = (normSq ⟨v 0, v 1, v 2⟩ : ℂ) • (1 : PairMatrix) := by
      rw [hX, hlift, mul_smul_comm, mul_one, smul_mul_assoc, hT.2]

/-- In the zero-channel branch the common-factor conclusion is now derived
for C(P) of the actual conjugated Pauli algebra. The only branch premise is
that the actual Gram map vanishes on its actual traceless input space. -/
theorem zero_gram_correlation_common_factor {T : PairMatrix} (hT : IsUnitary T)
    (hzero : ∀ v : CorrelationIndex → ℝ, channelGram T (coordinatesAxis v) = 0) :
    (∃ u : CorrelationIndex → ℝ, ∀ v : CorrelationIndex → ℝ,
      ∃ w : CorrelationIndex → ℝ, ∀ i j,
        correlation (conjugatedAxisLinear T v) i j = u i * w j) ∨
    (∃ w : CorrelationIndex → ℝ, ∀ v : CorrelationIndex → ℝ,
      ∃ u : CorrelationIndex → ℝ, ∀ i j,
        correlation (conjugatedAxisLinear T v) i j = u i * w j) := by
  let C := correlationLinear.comp (conjugatedAxisLinear T)
  have hmin : ∀ v, TwoReplicaRankOneFactors.VanishingMinors (C v) := by
    intro v
    apply correlation_vanishingMinors (conjugatedAxis_hermitian T v)
    · exact (channelGram_zero_iff T (coordinatesAxis v)).mp (hzero v)
    · exact conjugatedAxis_square hT v
  exact TwoReplicaRankOneFactors.common_factor_of_linearMap C hmin


/-! ## A genuine local matrix-algebra normalizer is a product -/

@[simp] theorem firstLift_add (A B : UnaryMatrix) :
    firstLift (A + B) = firstLift A + firstLift B := by
  ext i j
  simp [firstLift, pairTensor, add_mul]

@[simp] theorem firstLift_sub (A B : UnaryMatrix) :
    firstLift (A - B) = firstLift A - firstLift B := by
  ext i j
  simp [firstLift, pairTensor, sub_mul]

@[simp] theorem firstLift_smul (c : ℂ) (A : UnaryMatrix) :
    firstLift (c • A) = c • firstLift A := by
  ext i j
  simp [firstLift, pairTensor, mul_assoc]

@[simp] theorem firstLift_zero : firstLift 0 = 0 := by
  ext i j
  simp [firstLift, pairTensor]

theorem firstLift_injective : Function.Injective firstLift := by
  intro A B h
  have he := congrArg marginal h
  simpa only [marginal_firstLift] using he

theorem secondLift_injective : Function.Injective secondLift := by
  intro A B h
  ext i j
  have he := congrFun (congrFun h (0, i)) (0, j)
  simpa [secondLift, pairTensor] using he

theorem pairTensor_unitary {A B : UnaryMatrix} (hA : IsUnitary A) (hB : IsUnitary B) :
    IsUnitary (pairTensor A B) := by
  constructor <;>
    simp only [pairTensor_adjoint, pairTensor_mul, hA.1, hA.2, hB.1, hB.2,
      pairTensor_one]

theorem secondLift_unitary_iff (B : UnaryMatrix) :
    IsUnitary (secondLift B) ↔ IsUnitary B := by
  constructor
  · rintro ⟨hl, hr⟩
    constructor
    · apply secondLift_injective
      simpa only [secondLift, pairTensor_adjoint, Matrix.conjTranspose_one,
        pairTensor_mul, one_mul, ← pairTensor_one] using hl
    · apply secondLift_injective
      simpa only [secondLift, pairTensor_adjoint, Matrix.conjTranspose_one,
        pairTensor_mul, one_mul, ← pairTensor_one] using hr
  · exact pairTensor_unitary isUnitary_one

/-- Two physical Pauli generators already detect the entire first-factor
commutant. Its remaining matrix B is the explicit top-left block of W. -/
theorem firstFactor_commutant (W : PairMatrix)
    (hX : W * firstLift pauliX = firstLift pauliX * W)
    (hZ : W * firstLift pauliZ = firstLift pauliZ * W) :
    W = secondLift (fun i j => W (0, i) (0, j)) := by
  have h01 (a b : Bit) : W (0, a) (1, b) = 0 := by
    have h := congrFun (congrFun hZ (0, a)) (1, b)
    fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, firstLift, pairTensor, pauliZ,
        Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.one_apply] at h <;>
      simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      linear_combination -(1 / 2 : ℂ) * h
  have h10 (a b : Bit) : W (1, a) (0, b) = 0 := by
    have h := congrFun (congrFun hZ (1, a)) (0, b)
    fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, firstLift, pairTensor, pauliZ,
        Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.one_apply] at h <;>
      simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      linear_combination (1 / 2 : ℂ) * h
  have h11 (a b : Bit) : W (1, a) (1, b) = W (0, a) (0, b) := by
    have h := congrFun (congrFun hX (0, a)) (1, b)
    fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, firstLift, pairTensor, pauliX,
        Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.one_apply] at h <;>
      exact h.symm
  ext i j
  rcases i with ⟨i, a⟩
  rcases j with ⟨j, b⟩
  fin_cases i <;> fin_cases j <;>
    simp [secondLift, pairTensor, Matrix.one_apply, h01, h10, h11]

theorem conjugate_product {T : PairMatrix} (hT : IsUnitary T) (X Y : PairMatrix) :
    (T * X * T.conjTranspose) * (T * Y * T.conjTranspose) =
      T * (X * Y) * T.conjTranspose := by
  calc
    (T * X * T.conjTranspose) * (T * Y * T.conjTranspose) =
        T * X * (T.conjTranspose * T) * Y * T.conjTranspose := by noncomm_ring
    _ = T * (X * Y) * T.conjTranspose := by
      rw [hT.1]
      simp only [mul_one, Matrix.mul_assoc]

theorem local_image_axis {T : PairMatrix} (hT : IsUnitary T)
    {X P : UnaryMatrix} (hX : IsUnaryAxis X)
    (hP : T * firstLift X * T.conjTranspose = firstLift P) : IsUnaryAxis P := by
  refine ⟨?_, ?_, ?_⟩
  · change P.conjTranspose = P
    apply firstLift_injective
    rw [firstLift_adjoint, ← hP]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      ← firstLift_adjoint, show X.conjTranspose = X from hX.1, Matrix.mul_assoc]
  · have ht := congrArg Matrix.trace hP
    rw [trace_unitary_conjugation hT, trace_firstLift, trace_firstLift, hX.2.1] at ht
    linear_combination -(1 / 2 : ℂ) * ht
  · apply firstLift_injective
    rw [firstLift_mul, ← hP, conjugate_product hT, ← firstLift_mul,
      hX.2.2, firstLift_one, mul_one, hT.2]

theorem local_images_anticommute {T : PairMatrix} (hT : IsUnitary T)
    {X Y P Q : UnaryMatrix}
    (hP : T * firstLift X * T.conjTranspose = firstLift P)
    (hQ : T * firstLift Y * T.conjTranspose = firstLift Q)
    (hanti : X * Y + Y * X = 0) : P * Q + Q * P = 0 := by
  apply firstLift_injective
  rw [firstLift_add, firstLift_zero, firstLift_mul, firstLift_mul,
    ← hP, ← hQ, conjugate_product hT, conjugate_product hT,
    ← add_mul, ← mul_add, ← firstLift_mul, ← firstLift_mul,
    ← firstLift_add, hanti, firstLift_zero, mul_zero, zero_mul]

/-- Only actual containment of the images of Z and X is supplied. Their
unitary implementation and the second unitary tensor factor are derived. -/
theorem product_of_first_generators_local {T : PairMatrix} (hT : IsUnitary T)
    (hZ : ∃ P : UnaryMatrix, T * firstLift pauliZ * T.conjTranspose = firstLift P)
    (hX : ∃ Q : UnaryMatrix, T * firstLift pauliX * T.conjTranspose = firstLift Q) :
    ∃ A B : UnaryMatrix, IsUnitary A ∧ IsUnitary B ∧ T = pairTensor A B := by
  obtain ⟨P, hP⟩ := hZ
  obtain ⟨Q, hQ⟩ := hX
  have hZaxis : IsUnaryAxis pauliZ := (isUnaryAxis_iff _).mpr
    ⟨CommonUnaryFrame.north, CommonUnaryFrame.north_normSq, CommonUnaryFrame.axis_north.symm⟩
  have hXaxis : IsUnaryAxis pauliX := (isUnaryAxis_iff _).mpr
    ⟨CommonUnaryFrame.east, CommonUnaryFrame.east_normSq, CommonUnaryFrame.axis_east.symm⟩
  have hanti : pauliZ * pauliX + pauliX * pauliZ = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pauliZ, pauliX, Matrix.mul_apply, Fin.sum_univ_two]
  obtain ⟨V, hVP, hVQ⟩ := CommonUnaryFrame.exists_pair_frame
    (local_image_axis hT hZaxis hP) (local_image_axis hT hXaxis hQ)
    (local_images_anticommute hT hP hQ hanti)
  let W := firstLift V.matrix.conjTranspose * T
  have hW : IsUnitary W :=
    (pairTensor_unitary (conjTranspose_isUnitary V.unitary) isUnitary_one).mul hT
  have hfix (X R : UnaryMatrix)
      (hR : T * firstLift X * T.conjTranspose = firstLift R)
      (hVR : CommonUnaryFrame.unaryConj V R = X) :
      W * firstLift X * W.conjTranspose = firstLift X := by
    change (firstLift V.matrix.conjTranspose * T) * firstLift X *
      (firstLift V.matrix.conjTranspose * T).conjTranspose = _
    simp only [Matrix.conjTranspose_mul, ← firstLift_adjoint,
      Matrix.conjTranspose_conjTranspose]
    calc
      (firstLift V.matrix.conjTranspose * T) * firstLift X *
          (T.conjTranspose * firstLift V.matrix) =
          firstLift V.matrix.conjTranspose * (T * firstLift X * T.conjTranspose) *
            firstLift V.matrix := by noncomm_ring
      _ = firstLift (V.matrix.conjTranspose * R * V.matrix) := by
        rw [hR, firstLift_mul, firstLift_mul]
      _ = firstLift X := congrArg firstLift hVR
  have hcomm (X : UnaryMatrix) (h : W * firstLift X * W.conjTranspose = firstLift X) :
      W * firstLift X = firstLift X * W := by
    have hh := congrArg (fun M : PairMatrix => M * W) h
    simpa only [Matrix.mul_assoc, hW.1, mul_one] using hh
  let B : UnaryMatrix := fun i j => W (0, i) (0, j)
  have hB : W = secondLift B :=
    firstFactor_commutant W (hcomm pauliX (hfix pauliX Q hQ hVQ))
      (hcomm pauliZ (hfix pauliZ P hP hVP))
  refine ⟨V.matrix, B, V.unitary, (secondLift_unitary_iff B).mp (hB ▸ hW), ?_⟩
  calc
    T = firstLift V.matrix * W := by
      dsimp [W]
      rw [← Matrix.mul_assoc, ← firstLift_mul, V.unitary.2, firstLift_one, one_mul]
    _ = pairTensor V.matrix B := by
      rw [hB]
      simp only [firstLift, secondLift, pairTensor_mul, mul_one, one_mul]

/-! ## The dimension-at-least-two singular-value-one branch is complete -/

/-- Actual inverse image of the first matrix algebra under conjugation. -/
def locallyMapped (T : PairMatrix) : Submodule ℝ UnaryMatrix where
  carrier := {X | ∃ Y : UnaryMatrix, T * firstLift X * T.conjTranspose = firstLift Y}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro X Y ⟨A, hA⟩ ⟨B, hB⟩
    exact ⟨A + B, by rw [firstLift_add, mul_add, add_mul, hA, hB, firstLift_add]⟩
  smul_mem' := by
    rintro r X ⟨A, hA⟩
    refine ⟨r • A, ?_⟩
    rw [AxisLineNormalization.real_smul_unary_eq,
      AxisLineNormalization.real_smul_unary_eq, firstLift_smul,
      firstLift_smul, mul_smul_comm, smul_mul_assoc, hA]

theorem locallyMapped_bracket_closed {T : PairMatrix} (hT : IsUnitary T) :
    LocalAdjointProductRigidity.BracketClosed (locallyMapped T) := by
  rintro X ⟨A, hA⟩ Y ⟨B, hB⟩
  refine ⟨LocalAdjointProductRigidity.hermitianBracket A B, ?_⟩
  simp only [LocalAdjointProductRigidity.hermitianBracket, firstLift_smul,
    firstLift_sub, firstLift_mul, mul_smul_comm, smul_mul_assoc,
    mul_sub, sub_mul]
  congr 1
  rw [← conjugate_product hT, ← conjugate_product hT, hA, hB]

/-- For the *actual* Gram map F, two independent traceless fixed directions
already force a tensor product of actual unary unitaries. No library or
spectral-normalizer classification premise is needed for this branch. -/
theorem product_of_fixed_traceless_dimension_two {T : PairMatrix}
    (hT : IsUnitary T) (L : Submodule ℝ UnaryMatrix)
    (hL : L ≤ LocalAdjointProductRigidity.tracelessHermitian)
    (hd : 2 ≤ Module.finrank ℝ L)
    (hfix : ∀ X ∈ L, channelGram T X = X) :
    ∃ A B : UnaryMatrix, IsUnitary A ∧ IsUnitary B ∧ T = pairTensor A B := by
  have hLK : L ≤ locallyMapped T := by
    intro X hX
    exact channelGram_fixed_local hT (hfix X hX)
  have hgen : LocalAdjointProductRigidity.tracelessHermitian ≤ locallyMapped T := by
    rw [← LocalAdjointProductRigidity.unary_bracketClosure_eq L hL hd]
    exact LocalAdjointProductRigidity.bracketClosure_le hLK (locallyMapped_bracket_closed hT)
  apply product_of_first_generators_local hT
  · apply hgen
    simpa only [CommonUnaryFrame.axis_north] using
      LocalAdjointProductRigidity.axis_mem_tracelessHermitian CommonUnaryFrame.north
  · apply hgen
    simpa only [CommonUnaryFrame.axis_east] using
      LocalAdjointProductRigidity.axis_mem_tracelessHermitian CommonUnaryFrame.east

end
end AdditiveDichotomyRebuild.TwoReplicaUnitaryRigidity
