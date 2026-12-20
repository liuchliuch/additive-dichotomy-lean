import AdditiveDichotomyRebuild.PlacementUnitary
import AdditiveDichotomyRebuild.AncillaCoordinateMaps
import AdditiveDichotomyRebuild.TensorFrameReflection
import AdditiveDichotomyRebuild.CleanComposition

/-!
# Computational endpoint blocks on finite complex Hilbert spaces

On `Hilbert D = EuclideanSpace ℂ D`, fixing the ancillary input `a`
and output `b` gives the operator `endpointBlock U a b = E_b† U E_a`.
Its matrix entry at `(y, x)` is `U (y, b) (x, a)`. Unitarity of `U`
makes this unnormalized block a contraction in the operator norm.

For two operations with disjoint fresh ancillary registers, padding by
identities and summing over the intermediate basis gives the product
of the individual blocks. Contractivity then bounds the error of a
sequence by the sum of the local errors, allowing a phase per factor.
These estimates concern the operators and their errors, independently
of the cost of synthesizing the circuits.
-/

namespace AdditiveDichotomyRebuild.CleanEndpointBlocks

open GateSemantics
open TensorMonomialReflection (reindex bitsBlockEquiv joinBits)
open TensorFrameReflection (reindex_isUnitary)
open scoped BigOperators

noncomputable section

/-! ## Matrix unitarity, Hilbert action, and the literal endpoint kernel -/

section MatrixAction

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- The ordinary concrete inverse equations imply that the associated
Hilbert-space operator is a unitary element. No norm premise is inserted. -/
theorem toEuclideanCLM_mem_unitary {U : Matrix D D ℂ} (hU : IsUnitary U) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) U ∈ unitary (Operator D) := by
  have h : U ∈ unitary (Matrix D D ℂ) := by
    exact Unitary.mem_iff.mpr hU
  exact Unitary.map_mem (Matrix.toEuclideanCLM (𝕜 := ℂ)) h

theorem toEuclideanCLM_norm_map {U : Matrix D D ℂ} (hU : IsUnitary U)
    (x : Hilbert D) : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) U x‖ = ‖x‖ := by
  exact Unitary.norm_map
    (⟨Matrix.toEuclideanCLM (𝕜 := ℂ) U, toEuclideanCLM_mem_unitary hU⟩ :
      unitary (Operator D)) x

/-- The inequality, rather than equality, includes the zero-dimensional
Hilbert space without a hidden nonempty-index assumption. -/
theorem toEuclideanCLM_norm_le_one {U : Matrix D D ℂ} (hU : IsUnitary U) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) U‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  simpa only [one_mul, toEuclideanCLM_norm_map hU] using (le_rfl : ‖x‖ ≤ ‖x‖)

end MatrixAction

section Endpoint

variable {D A : Type*} [Fintype D] [Fintype A]
  [DecidableEq D] [DecidableEq A]

/-- Literal matrix block: output ancillary string `b`, input string `a`.
Every entry is one complete entry of the full unitary, not a conditional
amplitude or a sum over unobserved ancillary outputs. -/
def endpointMatrix (U : Matrix (D × A) (D × A) ℂ) (a b : A) : Matrix D D ℂ :=
  fun y x => U (y, b) (x, a)

/-- The exact operator `(I ⊗ ⟨b|) U (I ⊗ |a⟩)` on the data Hilbert space. -/
def endpointBlock (U : Matrix (D × A) (D × A) ℂ) (a b : A) : Operator D :=
  (ancillaProjection b).comp
    ((Matrix.toEuclideanCLM (𝕜 := ℂ) U).comp (ancillaEmbedding a).toContinuousLinearMap)

/-- Coordinate identification with actual matrix multiplication. -/
theorem endpointBlock_apply (U : Matrix (D × A) (D × A) ℂ)
    (a b : A) (x : Hilbert D) (y : D) :
    (endpointBlock U a b x).ofLp y = ∑ d : D, U (y, b) (d, a) * x.ofLp d := by
  change (Matrix.toEuclideanCLM (𝕜 := ℂ) U (ancillaEmbedding a x)).ofLp (y, b) = _
  rw [Matrix.ofLp_toEuclideanCLM]
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, mul_ite]

/-- Thus the operator is precisely the standard Hilbert action of the
literal endpoint matrix, not an unrelated abstract contraction. -/
theorem endpointBlock_eq_toEuclideanCLM
    (U : Matrix (D × A) (D × A) ℂ) (a b : A) :
    endpointBlock U a b = Matrix.toEuclideanCLM (𝕜 := ℂ) (endpointMatrix U a b) := by
  apply ContinuousLinearMap.ext
  intro x
  apply WithLp.ofLp_injective
  funext y
  rw [endpointBlock_apply, Matrix.ofLp_toEuclideanCLM]
  rfl

/-- Applying a computational data ket recovers the complete matrix entry. -/
theorem endpointBlock_basis_entry (U : Matrix (D × A) (D × A) ℂ)
    (a b : A) (x y : D) :
    (endpointBlock U a b (EuclideanSpace.single x 1)).ofLp y = U (y, b) (x, a) := by
  rw [endpointBlock_apply]
  simp [EuclideanSpace.single]

/-- Pointwise Hilbert-norm contraction derived only from matrix unitarity. -/
theorem endpointBlock_norm_apply_le {U : Matrix (D × A) (D × A) ℂ}
    (hU : IsUnitary U) (a b : A) (x : Hilbert D) :
    ‖endpointBlock U a b x‖ ≤ ‖x‖ := by
  calc
    ‖endpointBlock U a b x‖ ≤
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ) U (ancillaEmbedding a x)‖ :=
      ancillaProjection_norm_le b _
    _ = ‖ancillaEmbedding a x‖ := toEuclideanCLM_norm_map hU _
    _ = ‖x‖ := (ancillaEmbedding a).norm_map x

/-- `eq:ic-endpoint-block`: genuine operator norm at most one. -/
theorem endpointBlock_norm_le_one {U : Matrix (D × A) (D × A) ℂ}
    (hU : IsUnitary U) (a b : A) : ‖endpointBlock U a b‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  simpa only [one_mul] using endpointBlock_norm_apply_le hU a b x

/-- Same statement explicitly through the standard matrix-to-Hilbert map. -/
theorem endpointMatrix_operator_norm_le_one {U : Matrix (D × A) (D × A) ℂ}
    (hU : IsUnitary U) (a b : A) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (endpointMatrix U a b)‖ ≤ 1 := by
  rw [← endpointBlock_eq_toEuclideanCLM]
  exact endpointBlock_norm_le_one hU a b

theorem endpointBlock_dist_le {U : Matrix (D × A) (D × A) ℂ}
    (hU : IsUnitary U) (a b : A) (x y : Hilbert D) :
    dist (endpointBlock U a b x) (endpointBlock U a b y) ≤ dist x y := by
  rw [dist_eq_norm, dist_eq_norm, ← map_sub]
  exact endpointBlock_norm_apply_le hU a b (x - y)

end Endpoint

/-! ## Fresh disjoint ancillary registers, with no intermediate endpoint -/

section Padding

variable {I J : Type*} [Fintype I] [Fintype J]
  [DecidableEq I] [DecidableEq J]

/-- Actual `U ⊗ I`, with an unchanged spectator basis label. -/
def padRight (U : Matrix I I ℂ) : Matrix (I × J) (I × J) ℂ :=
  fun y x => if y.2 = x.2 then U y.1 x.1 else 0

@[simp] theorem padRight_one : padRight (J := J) (1 : Matrix I I ℂ) = 1 := by
  ext p q
  rcases p with ⟨i, a⟩
  rcases q with ⟨j, b⟩
  by_cases hij : i = j <;> by_cases hab : a = b <;>
    simp [padRight, Matrix.one_apply, hij, hab]

theorem padRight_mul (U V : Matrix I I ℂ) :
    padRight (J := J) (U * V) = padRight U * padRight V := by
  ext p q
  rcases p with ⟨i, a⟩
  rcases q with ⟨j, b⟩
  by_cases hab : a = b
  · subst b
    simp [padRight, Matrix.mul_apply, Fintype.sum_prod_type, ite_mul, mul_ite]
  · change (if a = b then (U * V) i j else 0) = ∑ p : I × J,
        (if a = p.2 then U i p.1 else 0) *
          (if p.2 = b then V p.1 j else 0)
    rw [if_neg hab, Fintype.sum_prod_type]
    symm
    apply Finset.sum_eq_zero
    intro k hk
    apply Finset.sum_eq_zero
    intro c hc
    by_cases hac : a = c
    · subst c
      simp [hab]
    · simp [hac]

@[simp] theorem padRight_conjTranspose (U : Matrix I I ℂ) :
    (padRight (J := J) U).conjTranspose = padRight U.conjTranspose := by
  ext p q
  by_cases hpq : p.2 = q.2
  · simp only [Matrix.conjTranspose_apply, padRight, if_pos hpq, if_pos hpq.symm]
  · simp only [Matrix.conjTranspose_apply, padRight, if_neg hpq, if_neg (Ne.symm hpq), star_zero]

theorem padRight_isUnitary {U : Matrix I I ℂ} (hU : IsUnitary U) :
    IsUnitary (padRight (J := J) U) := by
  constructor
  · rw [padRight_conjTranspose, ← padRight_mul, hU.1, padRight_one]
  · rw [padRight_conjTranspose, ← padRight_mul, hU.2, padRight_one]

end Padding

section FreshComposition

variable {D A B : Type*} [Fintype D] [Fintype A] [Fintype B]
  [DecidableEq D] [DecidableEq A] [DecidableEq B]

/-- Group data with the first ancilla and keep the second as spectator. -/
def firstRegisterEquiv : D × (A × B) ≃ (D × A) × B where
  toFun p := ((p.1, p.2.1), p.2.2)
  invFun p := (p.1.1, (p.1.2, p.2))
  left_inv p := by rcases p with ⟨d, a, b⟩; rfl
  right_inv p := by rcases p with ⟨⟨d, a⟩, b⟩; rfl

/-- Group data with the second ancilla and keep the first as spectator. -/
def secondRegisterEquiv : D × (A × B) ≃ (D × B) × A where
  toFun p := ((p.1, p.2.2), p.2.1)
  invFun p := (p.1.1, (p.2, p.1.2))
  left_inv p := by rcases p with ⟨d, a, b⟩; rfl
  right_inv p := by rcases p with ⟨⟨d, b⟩, a⟩; rfl

def freshLiftFirst (U : Matrix (D × A) (D × A) ℂ) :
    Matrix (D × (A × B)) (D × (A × B)) ℂ :=
  reindex firstRegisterEquiv firstRegisterEquiv (padRight (J := B) U)

def freshLiftSecond (V : Matrix (D × B) (D × B) ℂ) :
    Matrix (D × (A × B)) (D × (A × B)) ℂ :=
  reindex secondRegisterEquiv secondRegisterEquiv (padRight (J := A) V)

@[simp] theorem freshLiftFirst_apply (U : Matrix (D × A) (D × A) ℂ)
    (y x : D) (a' a : A) (b' b : B) :
    freshLiftFirst U (y, (a', b')) (x, (a, b)) =
      if b' = b then U (y, a') (x, a) else 0 := rfl

@[simp] theorem freshLiftSecond_apply (V : Matrix (D × B) (D × B) ℂ)
    (y x : D) (a' a : A) (b' b : B) :
    freshLiftSecond V (y, (a', b')) (x, (a, b)) =
      if a' = a then V (y, b') (x, b) else 0 := rfl

/-- Full-register chronological composition. There is no ancillary
projection in this definition. -/
def freshCompose (U : Matrix (D × A) (D × A) ℂ)
    (V : Matrix (D × B) (D × B) ℂ) :
    Matrix (D × (A × B)) (D × (A × B)) ℂ :=
  freshLiftSecond V * freshLiftFirst U

theorem freshLiftFirst_isUnitary {U : Matrix (D × A) (D × A) ℂ}
    (hU : IsUnitary U) : IsUnitary (freshLiftFirst (B := B) U) :=
  reindex_isUnitary firstRegisterEquiv (padRight_isUnitary hU)

theorem freshLiftSecond_isUnitary {V : Matrix (D × B) (D × B) ℂ}
    (hV : IsUnitary V) : IsUnitary (freshLiftSecond (A := A) V) :=
  reindex_isUnitary secondRegisterEquiv (padRight_isUnitary hV)

theorem freshCompose_isUnitary {U : Matrix (D × A) (D × A) ℂ}
    {V : Matrix (D × B) (D × B) ℂ} (hU : IsUnitary U) (hV : IsUnitary V) :
    IsUnitary (freshCompose U V) :=
  (freshLiftSecond_isUnitary hV).mul (freshLiftFirst_isUnitary hU)

/-- One final complete ancilla endpoint of the full matrix product equals
`K₂ K₁`. The identity holds even without unitarity: it is a consequence of
fresh spectator labels and a full intermediate-basis sum. -/
theorem endpointMatrix_freshCompose
    (U : Matrix (D × A) (D × A) ℂ) (V : Matrix (D × B) (D × B) ℂ)
    (a₁ b₁ : A) (a₂ b₂ : B) :
    endpointMatrix (freshCompose U V) (a₁, a₂) (b₁, b₂) =
      endpointMatrix V a₂ b₂ * endpointMatrix U a₁ b₁ := by
  ext y x
  simp [endpointMatrix, freshCompose, Matrix.mul_apply,
    Fintype.sum_prod_type, ite_mul, mul_ite]

/-- The fresh-ancilla identity in the same operator algebra used by all norm
and error estimates. Multiplication is composition, with the first step rightmost. -/
theorem endpointBlock_freshCompose
    (U : Matrix (D × A) (D × A) ℂ) (V : Matrix (D × B) (D × B) ℂ)
    (a₁ b₁ : A) (a₂ b₂ : B) :
    endpointBlock (freshCompose U V) (a₁, a₂) (b₁, b₂) =
      endpointBlock V a₂ b₂ * endpointBlock U a₁ b₁ := by
  simp only [endpointBlock_eq_toEuclideanCLM, endpointMatrix_freshCompose, map_mul]

theorem endpointBlock_freshCompose_norm_le_one
    {U : Matrix (D × A) (D × A) ℂ} {V : Matrix (D × B) (D × B) ℂ}
    (hU : IsUnitary U) (hV : IsUnitary V) (a₁ b₁ : A) (a₂ b₂ : B) :
    ‖endpointBlock (freshCompose U V) (a₁, a₂) (b₁, b₂)‖ ≤ 1 :=
  endpointBlock_norm_le_one (freshCompose_isUnitary hU hV) _ _

end FreshComposition

/-! ## The native-circuit specialization uses complete `Fin 2` bitstrings -/

section Circuits

/-- The already defined data/ancilla split of an actually evaluated native
circuit. The equivalence is implemented by explicit bit concatenation. -/
def circuitSplitMatrix {G : GateLibrary} {n m : ℕ} (c : Circuit G (n + m)) :
    Matrix (Bits n × Bits m) (Bits n × Bits m) ℂ :=
  reindex (bitsBlockEquiv n m).symm (bitsBlockEquiv n m).symm (evaluate c)

theorem circuitSplitMatrix_isUnitary {G : GateLibrary} {n m : ℕ}
    (c : Circuit G (n + m)) : IsUnitary (circuitSplitMatrix c) :=
  reindex_isUnitary (bitsBlockEquiv n m).symm (evaluate_isUnitary c)

def circuitEndpointBlock {G : GateLibrary} {n m : ℕ}
    (c : Circuit G (n + m)) (a b : Bits m) : Operator (Bits n) :=
  endpointBlock (circuitSplitMatrix c) a b

/-- A data basis entry is literally one original full-circuit amplitude.
Input/output order agrees with `GateSemantics.amplitude`. -/
theorem circuitEndpointBlock_basis_entry {G : GateLibrary} {n m : ℕ}
    (c : Circuit G (n + m)) (a b : Bits m) (x y : Bits n) :
    (circuitEndpointBlock c a b (EuclideanSpace.single x 1)).ofLp y =
      amplitude c (joinBits (x, a)) (joinBits (y, b)) := by
  unfold circuitEndpointBlock
  rw [endpointBlock_basis_entry]
  rfl

/-- There is no additional contraction or normalization hypothesis for a
native circuit: its matrix unitarity follows from ordered gate placement. -/
theorem circuitEndpointBlock_norm_le_one {G : GateLibrary} {n m : ℕ}
    (c : Circuit G (n + m)) (a b : Bits m) : ‖circuitEndpointBlock c a b‖ ≤ 1 :=
  endpointBlock_norm_le_one (circuitSplitMatrix_isUnitary c) a b

end Circuits

/-! ## Operator-norm accumulation, derived from actual endpoint blocks -/

section Accumulation

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- Chronological product of data operators, including the empty product. -/
def prefixOperators (T : ℕ → Operator D) : ℕ → Operator D
  | 0 => 1
  | n + 1 => T n * prefixOperators T n

@[simp] theorem prefixOperators_zero (T : ℕ → Operator D) :
    prefixOperators T 0 = 1 := rfl

@[simp] theorem prefixOperators_succ (T : ℕ → Operator D) (n : ℕ) :
    prefixOperators T (n + 1) = T n * prefixOperators T n := rfl

theorem prefixOperators_norm_le_one (T : ℕ → Operator D)
    (hT : ∀ i, ‖T i‖ ≤ 1) (n : ℕ) : ‖prefixOperators T n‖ ≤ 1 := by
  induction n with
  | zero =>
      exact ContinuousLinearMap.norm_id_le
  | succ n ih =>
      calc
        ‖prefixOperators T (n + 1)‖ ≤ ‖T n‖ * ‖prefixOperators T n‖ := norm_mul_le _ _
        _ ≤ 1 * 1 := mul_le_mul (hT n) ih (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1

/-- Left composition by a proved contractive operator is nonexpansive in
operator norm, not merely on individual basis entries. -/
theorem operator_left_mul_dist_le (T : Operator D) (hT : ‖T‖ ≤ 1)
    (X Y : Operator D) : dist (T * X) (T * Y) ≤ dist X Y := by
  rw [dist_eq_norm, dist_eq_norm, ← mul_sub]
  calc
    ‖T * (X - Y)‖ ≤ ‖T‖ * ‖X - Y‖ := norm_mul_le _ _
    _ ≤ 1 * ‖X - Y‖ := mul_le_mul_of_nonneg_right hT (norm_nonneg _)
    _ = ‖X - Y‖ := one_mul _

/-- The metric induction applied in the operator algebra. Concrete block
contraction is supplied by `endpointBlock_norm_le_one` below, not postulated
as an extra hypothesis of the concrete endpoint theorems. -/
theorem contractive_product_error_bound
    (K W : ℕ → Operator D) (ε : ℕ → ℝ)
    (hK : ∀ i, ‖K i‖ ≤ 1) (hW : ∀ i, ‖W i‖ ≤ 1)
    (herror : ∀ i, ‖K i - W i‖ ≤ ε i) (n : ℕ) :
    ‖prefixOperators K n - prefixOperators W n‖ ≤
      ∑ i ∈ Finset.range n, ε i := by
  have hlocal : ∀ i,
      dist (K i * prefixOperators W i) (prefixOperators W (i + 1)) ≤ ε i := by
    intro i
    rw [dist_eq_norm, prefixOperators_succ, ← sub_mul]
    calc
      ‖(K i - W i) * prefixOperators W i‖ ≤
          ‖K i - W i‖ * ‖prefixOperators W i‖ := norm_mul_le _ _
      _ ≤ ‖K i - W i‖ * 1 :=
        mul_le_mul_of_nonneg_left (prefixOperators_norm_le_one W hW i) (norm_nonneg _)
      _ = ‖K i - W i‖ := mul_one _
      _ ≤ ε i := herror i
  have h := CleanComposition.trajectory_error_bound_same_start
    (fun i X => K i * X) (prefixOperators K) (prefixOperators W) ε
    (fun i => rfl) (fun i X Y => operator_left_mul_dist_le (K i) (hK i) X Y)
    hlocal rfl n
  simpa only [dist_eq_norm] using h

/-- Finite operator-norm error accumulation for actual unnormalized blocks.
Ancilla spaces and complete endpoint labels may vary with the step. The
local error is in the genuine Hilbert operator norm, and ideal operations
are given by actual unitary matrices. No code-space invariance is required.

This specializes `CleanComposition.trajectory_error_bound_same_start` to
the algebra of continuous linear maps through the preceding lemma. -/
theorem endpointBlock_product_error_bound
    {A : ℕ → Type*} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    (U : ∀ i, Matrix (D × A i) (D × A i) ℂ)
    (a b : ∀ i, A i) (V : ℕ → Matrix D D ℂ) (ε : ℕ → ℝ)
    (hU : ∀ i, IsUnitary (U i)) (hV : ∀ i, IsUnitary (V i))
    (herror : ∀ i,
      ‖endpointBlock (U i) (a i) (b i) - Matrix.toEuclideanCLM (𝕜 := ℂ) (V i)‖ ≤ ε i)
    (n : ℕ) :
    ‖prefixOperators (fun i => endpointBlock (U i) (a i) (b i)) n -
      prefixOperators (fun i => Matrix.toEuclideanCLM (𝕜 := ℂ) (V i)) n‖ ≤
        ∑ i ∈ Finset.range n, ε i :=
  contractive_product_error_bound _ _ ε
    (fun i => endpointBlock_norm_le_one (hU i) _ _)
    (fun i => toEuclideanCLM_norm_le_one (hV i)) herror n

/-- Scalar comparison phases factor into one common scalar of the entire
product. This is not coherent control of a phase-ambiguous simulator. -/
theorem prefixOperators_smul (ζ : ℕ → ℂ) (T : ℕ → Operator D) (n : ℕ) :
    prefixOperators (fun i => ζ i • T i) n =
      (∏ i ∈ Finset.range n, ζ i) • prefixOperators T n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [prefixOperators_succ, ih, prefixOperators_succ, Finset.prod_range_succ,
        smul_mul_smul_comm]
      rw [mul_comm (ζ n)]

/-- The phase of the complete comparison still has modulus one. -/
theorem norm_phase_product (ζ : ℕ → ℂ) (hζ : ∀ i, ‖ζ i‖ = 1) (n : ℕ) :
    ‖∏ i ∈ Finset.range n, ζ i‖ = 1 := by
  simp [norm_prod, hζ]

/-- The telescope estimate with the actual unit-modulus comparison phases
from `eq:ic-clean-error`. The conclusion has just one common phase. -/
theorem endpointBlock_product_error_bound_phase
    {A : ℕ → Type*} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    (U : ∀ i, Matrix (D × A i) (D × A i) ℂ)
    (a b : ∀ i, A i) (V : ℕ → Matrix D D ℂ)
    (ζ : ℕ → ℂ) (ε : ℕ → ℝ)
    (hU : ∀ i, IsUnitary (U i)) (hV : ∀ i, IsUnitary (V i))
    (hζ : ∀ i, ‖ζ i‖ = 1)
    (herror : ∀ i,
      ‖endpointBlock (U i) (a i) (b i) - ζ i • Matrix.toEuclideanCLM (𝕜 := ℂ) (V i)‖ ≤ ε i)
    (n : ℕ) :
    ‖prefixOperators (fun i => endpointBlock (U i) (a i) (b i)) n -
      (∏ i ∈ Finset.range n, ζ i) •
        prefixOperators (fun i => Matrix.toEuclideanCLM (𝕜 := ℂ) (V i)) n‖ ≤
      ∑ i ∈ Finset.range n, ε i := by
  have hW : ∀ i, ‖ζ i • Matrix.toEuclideanCLM (𝕜 := ℂ) (V i)‖ ≤ 1 := by
    intro i
    rw [norm_smul, hζ i, one_mul]
    exact toEuclideanCLM_norm_le_one (hV i)
  have h := contractive_product_error_bound
    (fun i => endpointBlock (U i) (a i) (b i))
    (fun i => ζ i • Matrix.toEuclideanCLM (𝕜 := ℂ) (V i)) ε
    (fun i => endpointBlock_norm_le_one (hU i) _ _) hW herror n
  simpa only [prefixOperators_smul] using h

/-- A uniform local operator-norm budget accumulates linearly. This asserts
an estimate for supplied blocks, not an algorithm producing those blocks. -/
theorem endpointBlock_product_error_bound_uniform
    {A : ℕ → Type*} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    (U : ∀ i, Matrix (D × A i) (D × A i) ℂ)
    (a b : ∀ i, A i) (V : ℕ → Matrix D D ℂ) (ε : ℝ)
    (hU : ∀ i, IsUnitary (U i)) (hV : ∀ i, IsUnitary (V i))
    (herror : ∀ i,
      ‖endpointBlock (U i) (a i) (b i) - Matrix.toEuclideanCLM (𝕜 := ℂ) (V i)‖ ≤ ε)
    (n : ℕ) :
    ‖prefixOperators (fun i => endpointBlock (U i) (a i) (b i)) n -
      prefixOperators (fun i => Matrix.toEuclideanCLM (𝕜 := ℂ) (V i)) n‖ ≤ (n : ℝ) * ε := by
  simpa using endpointBlock_product_error_bound U a b V (fun _ => ε) hU hV herror n

end Accumulation

end

end AdditiveDichotomyRebuild.CleanEndpointBlocks
