import AdditiveDichotomyRebuild.FreshCompressionRealization
import AdditiveDichotomyRebuild.GroupCommutatorBounds
import AdditiveDichotomyRebuild.PositiveWordSubstitution

/-!
# Composition of clean Lie formulas using full unitary words

For `def:ic-clean-control` and `lem:ic-calculus`, clean implementations of
the elementary flows give implementations of their sums and brackets.
Each output is a finite list of unitary matrices acting on fresh registers.
The construction computes its length exactly. All endpoints are unnormalized
and all comparison phases are global.

When the elementary words use only forward native gates, composition
pads and regroups their letters. The bounds here concern word length
and error. Encoded compilation and classical bit complexity are separate.
-/

namespace AdditiveDichotomyRebuild.AdmissibleLieClosure

open WeakCompressionBounds FreshCompressionRealization LieProductFormulaBounds
  GroupCommutatorBounds
open scoped BigOperators Kronecker

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- A literal finite full-space word, not an existential abstract contraction.
The leftmost listed matrix acts last, so evaluation is `List.prod`. -/
structure UnitaryWord (I : Type) [Fintype I] [DecidableEq I] where
  gates : List (Matrix I I ℂ)
  letters_unitary : ∀ U ∈ gates, U ∈ unitary (Matrix I I ℂ)

namespace UnitaryWord
variable {I : Type} [Fintype I] [DecidableEq I]

def eval (w : UnitaryWord I) : Matrix I I ℂ := w.gates.prod

def length (w : UnitaryWord I) : ℕ := w.gates.length

theorem eval_mem_unitary (w : UnitaryWord I) : w.eval ∈ unitary (Matrix I I ℂ) := by
  exact (unitary _).list_prod_mem w.letters_unitary

def empty : UnitaryWord I := ⟨[], by simp⟩

@[simp] theorem eval_empty : (empty : UnitaryWord I).eval = 1 := rfl
@[simp] theorem length_empty : (empty : UnitaryWord I).length = 0 := rfl
end UnitaryWord

section FreshWords
variable {D P Q : Type} [Fintype D] [Fintype P] [Fintype Q]
  [DecidableEq D] [DecidableEq P] [DecidableEq Q]

def liftFirstHom : Matrix (D × P) (D × P) ℂ →* Matrix (D × (P × Q)) (D × (P × Q)) ℂ where
  toFun := liftFirst
  map_one' := by
    simp only [liftFirst, Matrix.one_kronecker_one]
    exact map_one (Matrix.reindexAlgEquiv ℂ ℂ (firstGrouping (D := D) (P := P) (Q := Q)).symm)
  map_mul' U V := by
    have h : (U * V) ⊗ₖ (1 : Matrix Q Q ℂ) = (U ⊗ₖ 1) * (V ⊗ₖ 1) := by
      simpa using Matrix.mul_kronecker_mul U V (1 : Matrix Q Q ℂ) 1
    simp only [liftFirst, h]
    exact (Matrix.reindexAlgEquiv ℂ ℂ firstGrouping.symm).map_mul _ _

def liftLastHom : Matrix (D × Q) (D × Q) ℂ →* Matrix (D × (P × Q)) (D × (P × Q)) ℂ where
  toFun := liftLast
  map_one' := by
    simp only [liftLast, Matrix.one_kronecker_one]
    exact map_one (Matrix.reindexAlgEquiv ℂ ℂ (lastGrouping (D := D) (P := P) (Q := Q)).symm)
  map_mul' U V := by
    have h : (U * V) ⊗ₖ (1 : Matrix P P ℂ) = (U ⊗ₖ 1) * (V ⊗ₖ 1) := by
      simpa using Matrix.mul_kronecker_mul U V (1 : Matrix P P ℂ) 1
    simp only [liftLast, h]
    exact (Matrix.reindexAlgEquiv ℂ ℂ lastGrouping.symm).map_mul _ _

/-- Only identity spectators and the displayed register regroupings are
applied to input letters. There is no inverse or controlled-word constructor. -/
def appendFreshWord (u : UnitaryWord (D × P)) (v : UnitaryWord (D × Q)) :
    UnitaryWord (D × (P × Q)) where
  gates := v.gates.map liftLast ++ u.gates.map liftFirst
  letters_unitary U hU := by
    rcases List.mem_append.mp hU with h | h
    · obtain ⟨V, hV, rfl⟩ := List.mem_map.mp h
      exact reindex_mem_unitary lastGrouping.symm _ (kronecker_one_mem_unitary V (v.letters_unitary V hV))
    · obtain ⟨V, hV, rfl⟩ := List.mem_map.mp h
      exact reindex_mem_unitary firstGrouping.symm _ (kronecker_one_mem_unitary V (u.letters_unitary V hV))

@[simp] theorem appendFreshWord_eval (u : UnitaryWord (D × P)) (v : UnitaryWord (D × Q)) :
    (appendFreshWord u v).eval = appendFresh u.eval v.eval := by
  change (v.gates.map liftLast ++ u.gates.map liftFirst).prod = _
  rw [List.prod_append]
  have hv := (map_list_prod (liftLastHom (D := D) (P := P) (Q := Q)) v.gates).symm
  have hu := (map_list_prod (liftFirstHom (D := D) (P := P) (Q := Q)) u.gates).symm
  exact congrArg₂ (· * ·) hv hu

@[simp] theorem appendFreshWord_length (u : UnitaryWord (D × P)) (v : UnitaryWord (D × Q)) :
    (appendFreshWord u v).length = u.length + v.length := by
  simp [appendFreshWord, UnitaryWord.length, Nat.add_comm]

/-- Different complete input and output strings are supported. -/
def endpoint (U : Matrix (D × Q) (D × Q) ℂ) (a b : Q) : Operator D :=
  (computationalEmbedding b).toContinuousLinearMap.adjoint.comp
    ((Matrix.toEuclideanCLM (𝕜 := ℂ) U).comp (computationalEmbedding a).toContinuousLinearMap)

/-- Literal full matrix entries at the two complete computational labels. -/
def endpointMatrix (U : Matrix (D × Q) (D × Q) ℂ) (a b : Q) : Matrix D D ℂ :=
  fun y x => U (y, b) (x, a)

theorem endpoint_eq_matrix (U : Matrix (D × Q) (D × Q) ℂ) (a b : Q) :
    endpoint U a b = Matrix.toEuclideanCLM (𝕜 := ℂ) (endpointMatrix U a b) := by
  ext x y
  change (computationalProjection b (Matrix.toEuclideanCLM (𝕜 := ℂ) U (computationalEmbedding a x))).ofLp y = _
  rw [computationalProjection_apply, Matrix.ofLp_toEuclideanCLM, Matrix.ofLp_toEuclideanCLM]
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, endpointMatrix, mul_ite]

theorem endpoint_norm_le (U : Matrix (D × Q) (D × Q) ℂ) (a b : Q) :
    ‖endpoint U a b‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) U‖ := by
  have ha := (computationalEmbedding (D := D) a).norm_toContinuousLinearMap_le
  have hb : ‖(computationalEmbedding (D := D) b).toContinuousLinearMap.adjoint‖ ≤ 1 := by
    simpa only [LinearIsometryEquiv.norm_map] using
      (computationalEmbedding (D := D) b).norm_toContinuousLinearMap_le
  calc
    _ ≤ ‖(computationalEmbedding (D := D) b).toContinuousLinearMap.adjoint‖ *
        ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) U).comp (computationalEmbedding a).toContinuousLinearMap‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * (‖Matrix.toEuclideanCLM (𝕜 := ℂ) U‖ * 1) :=
      mul_le_mul hb ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_left ha (norm_nonneg _))) (norm_nonneg _) zero_le_one
    _ = _ := by ring

theorem endpoint_contraction (U : Matrix (D × Q) (D × Q) ℂ)
    (hU : U ∈ unitary (Matrix (D × Q) (D × Q) ℂ)) (a b : Q) :
    ‖endpoint U a b‖ ≤ 1 := by
  apply (endpoint_norm_le U a b).trans
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  simpa only [one_mul] using le_of_eq
    (Unitary.norm_map (⟨Matrix.toEuclideanCLM (𝕜 := ℂ) U, Unitary.map_mem (Matrix.toEuclideanCLM (𝕜 := ℂ)) hU⟩ :
      unitary (Operator (D × Q))) x)

theorem endpoint_appendFresh (U : Matrix (D × P) (D × P) ℂ)
    (V : Matrix (D × Q) (D × Q) ℂ) (a b : P) (c d : Q) :
    endpoint (appendFresh U V) (a, c) (b, d) = endpoint V c d * endpoint U a b := by
  simp only [endpoint_eq_matrix, ← map_mul]
  congr 1
  ext y x
  simp [endpointMatrix, appendFresh, Matrix.mul_apply, Fintype.sum_prod_type, mul_ite, ite_mul]
end FreshWords

/-- A clean implementation contains its entire word and both complete
auxiliary labels. Its block is always the literal unnormalized endpoint. -/
structure CleanWord (D : Type) [Fintype D] [DecidableEq D] where
  Q : Type
  fintypeQ : Fintype Q
  decidableQ : DecidableEq Q
  word : @UnitaryWord (D × Q) (instFintypeProd _ _) (instDecidableEqProd)
  input : Q
  output : Q

attribute [instance] CleanWord.fintypeQ CleanWord.decidableQ

namespace CleanWord
variable {D : Type} [Fintype D] [DecidableEq D]

def block (u : CleanWord D) : Operator D := endpoint u.word.eval u.input u.output

def length (u : CleanWord D) : ℕ := u.word.length

theorem norm_block_le_one (u : CleanWord D) : ‖u.block‖ ≤ 1 :=
  endpoint_contraction _ u.word.eval_mem_unitary _ _

/-- `thenFresh u v` implements v after u, on disjoint auxiliary blocks. -/
def thenFresh (u v : CleanWord D) : CleanWord D where
  Q := u.Q × v.Q
  fintypeQ := inferInstance
  decidableQ := inferInstance
  word := appendFreshWord u.word v.word
  input := (u.input, v.input)
  output := (u.output, v.output)

@[simp] theorem thenFresh_block (u v : CleanWord D) :
    (thenFresh u v).block = v.block * u.block := by
  exact (congrArg (fun U => endpoint U (u.input, v.input) (u.output, v.output))
    (appendFreshWord_eval u.word v.word)).trans
    (endpoint_appendFresh _ _ _ _ _ _)

@[simp] theorem thenFresh_length (u v : CleanWord D) :
    (thenFresh u v).length = u.length + v.length := appendFreshWord_length _ _

def empty : CleanWord D where
  Q := PUnit
  fintypeQ := inferInstance
  decidableQ := inferInstance
  word := UnitaryWord.empty
  input := PUnit.unit
  output := PUnit.unit

@[simp] theorem empty_length : (empty : CleanWord D).length = 0 := rfl
@[simp] theorem empty_block : (empty : CleanWord D).block = 1 := by
  change endpoint (1 : Matrix (D × PUnit) (D × PUnit) ℂ) PUnit.unit PUnit.unit = 1
  rw [endpoint_eq_matrix]
  have h : endpointMatrix (1 : Matrix (D × PUnit) (D × PUnit) ℂ) PUnit.unit PUnit.unit = 1 := by
    ext y x
    simp [endpointMatrix, Matrix.one_apply]
  rw [h, map_one]

/-- The endpoint is selected only after all r distinct copies are run. -/
def repeatFresh (u : CleanWord D) : ℕ → CleanWord D
  | 0 => empty
  | r + 1 => thenFresh (repeatFresh u r) u

@[simp] theorem repeat_block (u : CleanWord D) (r : ℕ) : (u.repeatFresh r).block = u.block ^ r := by
  induction r with
  | zero => simp [repeatFresh]
  | succ r ih => simp only [repeatFresh, thenFresh_block, ih, pow_succ']

@[simp] theorem repeat_length (u : CleanWord D) (r : ℕ) : (u.repeatFresh r).length = r * u.length := by
  induction r with
  | zero => simp [repeatFresh]
  | succ r ih => simp [repeatFresh, ih, Nat.succ_mul]

/-- Ancillary Hilbert dimension is the product of the two fresh dimensions. -/
@[simp] theorem thenFresh_card (u v : CleanWord D) :
    Fintype.card (thenFresh u v).Q = Fintype.card u.Q * Fintype.card v.Q := Fintype.card_prod _ _

/-- No ancilla is reused. If a word has q qubits, r repetitions have rq. -/
theorem repeat_card (u : CleanWord D) (r : ℕ) :
    Fintype.card (u.repeatFresh r).Q = Fintype.card u.Q ^ r := by
  induction r with
  | zero => exact Fintype.card_punit
  | succ r ih =>
    change Fintype.card ((u.repeatFresh r).Q × u.Q) = _
    rw [Fintype.card_prod, ih, pow_succ]
end CleanWord

section PhaseErrors
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem contraction_mul_error (K L V W : E →L[ℂ] E)
    (hK : ‖K‖ ≤ 1) (hW : ‖W‖ ≤ 1) :
    ‖K * L - V * W‖ ≤ ‖K - V‖ + ‖L - W‖ := by
  have hid : K * L - V * W = (K - V) * W + K * (L - W) := by noncomm_ring
  rw [hid]
  exact (norm_add_le _ _).trans ((add_le_add
    ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hW (norm_nonneg _)))
    ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hK (norm_nonneg _)))).trans_eq
      (by ring))

theorem norm_phase_smul (ζ : ℂ) (hζ : ‖ζ‖ = 1) (V : E →L[ℂ] E) : ‖ζ • V‖ = ‖V‖ := by
  simp only [norm_smul, hζ, one_mul]

/-- Comparison phases need not agree or be known. -/
theorem phased_product_error (K L V W : E →L[ℂ] E)
    (hK : ‖K‖ ≤ 1) (hW : ‖W‖ ≤ 1) (ζ ξ : ℂ) (hξ : ‖ξ‖ = 1) :
    ‖K * L - (ζ * ξ) • (V * W)‖ ≤ ‖K - ζ • V‖ + ‖L - ξ • W‖ := by
  rw [← smul_mul_smul_comm]
  exact contraction_mul_error _ _ _ _ hK (by rwa [norm_phase_smul ξ hξ])

/-- Powers multiply the common phase; they do not require its cancellation. -/
theorem phased_power_error (K V : E →L[ℂ] E) (hK : ‖K‖ ≤ 1) (hV : ‖V‖ ≤ 1)
    (ζ : ℂ) (hζ : ‖ζ‖ = 1) (r : ℕ) :
    ‖K ^ r - ζ ^ r • V ^ r‖ ≤ (r : ℝ) * ‖K - ζ • V‖ := by
  rw [← smul_pow]
  exact contraction_pow_error K (ζ • V) hK (by rwa [norm_phase_smul ζ hζ]) r

/-- Add analytic product-formula error after implementing the actual word. -/
theorem phased_final_error (K V W : E →L[ℂ] E) (ζ : ℂ) (hζ : ‖ζ‖ = 1) :
    ‖K - ζ • W‖ ≤ ‖K - ζ • V‖ + ‖V - W‖ := by
  have h := norm_sub_le (K - ζ • V) (ζ • W - ζ • V)
  have h1 : (K - ζ • V) - (ζ • W - ζ • V) = K - ζ • W := by abel
  rw [h1, ← smul_sub, norm_phase_smul ζ hζ] at h
  simpa only [norm_sub_rev W V] using h
end PhaseErrors

namespace CleanWord
variable {D : Type} [Fintype D] [DecidableEq D]

/-- One existential common scalar, never a controlled unknown phase. -/
def Approximates (u : CleanWord D) (V : Operator D) (ε : ℝ) : Prop :=
  ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ‖u.block - ζ • V‖ ≤ ε

/-- Product order matches the operator algebra, while construction still
uses fresh chronological composition. -/
def mul (u v : CleanWord D) : CleanWord D := thenFresh v u

@[simp] theorem mul_block (u v : CleanWord D) : (u.mul v).block = u.block * v.block :=
  thenFresh_block v u
@[simp] theorem mul_length (u v : CleanWord D) : (u.mul v).length = u.length + v.length := by
  simp [mul, Nat.add_comm]
@[simp] theorem mul_card (u v : CleanWord D) :
    Fintype.card (u.mul v).Q = Fintype.card u.Q * Fintype.card v.Q := by
  simp only [mul, thenFresh_card, Nat.mul_comm]

theorem Approximates.mono {u : CleanWord D} {V : Operator D} {ε η : ℝ}
    (h : u.Approximates V ε) (hε : ε ≤ η) : u.Approximates V η := by
  obtain ⟨ζ, hζ, he⟩ := h
  exact ⟨ζ, hζ, he.trans hε⟩

theorem Approximates.mul {u v : CleanWord D} {V W : Operator D} {ε η : ℝ}
    (hu : u.Approximates V ε) (hv : v.Approximates W η) (hW : ‖W‖ ≤ 1) :
    (u.mul v).Approximates (V * W) (ε + η) := by
  obtain ⟨ζ, hζ, he⟩ := hu
  obtain ⟨ξ, hξ, hf⟩ := hv
  refine ⟨ζ * ξ, by simp [hζ, hξ], ?_⟩
  rw [mul_block]
  exact (phased_product_error _ _ _ _ u.norm_block_le_one hW ζ ξ hξ).trans
    (add_le_add he hf)

theorem Approximates.repeatFresh {u : CleanWord D} {V : Operator D} {ε : ℝ}
    (hu : u.Approximates V ε) (hV : ‖V‖ ≤ 1) (r : ℕ) :
    (u.repeatFresh r).Approximates (V ^ r) ((r : ℝ) * ε) := by
  obtain ⟨ζ, hζ, he⟩ := hu
  refine ⟨ζ ^ r, by simp [norm_pow, hζ], ?_⟩
  rw [repeat_block]
  exact (phased_power_error _ _ u.norm_block_le_one hV ζ hζ r).trans
    (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg r))

theorem Approximates.analytic {u : CleanWord D} {V W : Operator D} {ε η : ℝ}
    (hu : u.Approximates V ε) (hVW : ‖V - W‖ ≤ η) :
    u.Approximates W (ε + η) := by
  obtain ⟨ζ, hζ, he⟩ := hu
  exact ⟨ζ, hζ, (phased_final_error _ _ _ ζ hζ).trans (add_le_add he hVW)⟩

end CleanWord

section Sum
variable {D : Type} [Fintype D] [DecidableEq D]

/-- Two actual clean elementary words, repeated on disjoint auxiliaries. -/
def sumWord (u v : CleanWord D) (r : ℕ) : CleanWord D := (u.mul v).repeatFresh r

@[simp] theorem sumWord_length (u v : CleanWord D) (r : ℕ) :
    (sumWord u v r).length = r * (u.length + v.length) := by
  simp [sumWord]

@[simp] theorem sumWord_card (u v : CleanWord D) (r : ℕ) :
    Fintype.card (sumWord u v r).Q = (Fintype.card u.Q * Fintype.card v.Q) ^ r := by
  simp only [sumWord, CleanWord.repeat_card, CleanWord.mul_card]

/-- Quantitative clean sum closure, with an actual full-unitary word,
complete fresh endpoints, two independent comparison phases, and exact
length `r * (length u + length v)`. No local Taylor estimate is assumed. -/
theorem sumWord_error (A B : Operator D)
    (hA : A ∈ skewAdjoint (Operator D)) (hB : B ∈ skewAdjoint (Operator D))
    (t : ℝ) (r : ℕ) (hr : 0 < r) (hsmall : |t| * (‖A‖ + ‖B‖) ≤ (r : ℝ))
    (u v : CleanWord D) (ε η : ℝ)
    (hu : u.Approximates (NormedSpace.exp ((t / r) • A)) ε)
    (hv : v.Approximates (NormedSpace.exp ((t / r) • B)) η) :
    (sumWord u v r).Approximates (NormedSpace.exp (t • (A + B)))
      ((r : ℝ) * (ε + η) + 3 * t ^ 2 * (‖A‖ + ‖B‖) ^ 2 / r) := by
  have hVa := skew_exp_norm_le_one _ (real_smul_skewAdjoint A hA (t / r))
  have hVb := skew_exp_norm_le_one _ (real_smul_skewAdjoint B hB (t / r))
  exact ((hu.mul hv hVb).repeatFresh (contraction_mul_norm _ _ hVa hVb) r).analytic
    (repeated_sum_flow_error A B hA hB t r hr hsmall)
end Sum

section Bracket
variable {D : Type} [Fintype D] [DecidableEq D]

/-- Four supplied elementary clean flows. Negative time uses separately
supplied clean simulators, not an adjoint of a phase-ambiguous endpoint. -/
def commutatorWord (u v uminus vminus : CleanWord D) : CleanWord D :=
  ((u.mul v).mul uminus).mul vminus

@[simp] theorem commutatorWord_length (u v uminus vminus : CleanWord D) :
    (commutatorWord u v uminus vminus).length =
      u.length + v.length + uminus.length + vminus.length := by
  simp [commutatorWord]

@[simp] theorem commutatorWord_card (u v uminus vminus : CleanWord D) :
    Fintype.card (commutatorWord u v uminus vminus).Q =
      Fintype.card u.Q * Fintype.card v.Q * Fintype.card uminus.Q * Fintype.card vminus.Q := by
  simp [commutatorWord]

/-- All four errors add, while all four phases multiply into one scalar. -/
theorem commutatorWord_approx (A B : Operator D)
    (hA : A ∈ skewAdjoint (Operator D)) (hB : B ∈ skewAdjoint (Operator D)) (s : ℝ)
    (u v uminus vminus : CleanWord D) (ε₁ ε₂ ε₃ ε₄ : ℝ)
    (hu : u.Approximates (NormedSpace.exp (s • A)) ε₁)
    (hv : v.Approximates (NormedSpace.exp (s • B)) ε₂)
    (hum : uminus.Approximates (NormedSpace.exp ((-s) • A)) ε₃)
    (hvm : vminus.Approximates (NormedSpace.exp ((-s) • B)) ε₄) :
    (commutatorWord u v uminus vminus).Approximates (commutatorStep A B s)
      (ε₁ + ε₂ + ε₃ + ε₄) := by
  have hV := skew_exp_norm_le_one _ (real_smul_skewAdjoint B hB s)
  have hUm := skew_exp_norm_le_one _ (real_smul_skewAdjoint A hA (-s))
  have hVm := skew_exp_norm_le_one _ (real_smul_skewAdjoint B hB (-s))
  have h := ((hu.mul hv hV).mul hum hUm).mul hvm hVm
  have hAneg : (-s) • A = -(s • A) := neg_smul s A
  have hBneg : (-s) • B = -(s • B) := neg_smul s B
  rw [hAneg, hBneg] at h
  exact h

/-- Clean positive-time bracket formula. The error has a separately visible
four-flow implementation budget and the derived cubic analytic remainder. -/
theorem repeated_commutatorWord_error (A B : Operator D)
    (hA : A ∈ skewAdjoint (Operator D)) (hB : B ∈ skewAdjoint (Operator D))
    (s : ℝ) (r : ℕ) (hsmall : |s| * (‖A‖ + ‖B‖) ≤ 1 / 2)
    (u v uminus vminus : CleanWord D) (ε₁ ε₂ ε₃ ε₄ : ℝ)
    (hu : u.Approximates (NormedSpace.exp (s • A)) ε₁)
    (hv : v.Approximates (NormedSpace.exp (s • B)) ε₂)
    (hum : uminus.Approximates (NormedSpace.exp ((-s) • A)) ε₃)
    (hvm : vminus.Approximates (NormedSpace.exp ((-s) • B)) ε₄) :
    ((commutatorWord u v uminus vminus).repeatFresh r).Approximates
      (NormedSpace.exp (((r : ℝ) * s ^ 2) • bracket A B))
      ((r : ℝ) * (ε₁ + ε₂ + ε₃ + ε₄) +
        14 * (r : ℝ) * |s| ^ 3 * (‖A‖ + ‖B‖) ^ 3) := by
  exact ((commutatorWord_approx A B hA hB s u v uminus vminus ε₁ ε₂ ε₃ ε₄
    hu hv hum hvm).repeatFresh
    (groupCommutator_norm_le_one _ _ (real_smul_skewAdjoint A hA s)
      (real_smul_skewAdjoint B hB s)) r).analytic
    (repeated_commutatorStep_error A B hA hB s r hsmall)

/-- Signed target time is realized by reversing the four-flow order.
The selected small step is nonnegative in either branch. -/
def signedBracketWord (u v uminus vminus : CleanWord D) (t : ℝ) (r : ℕ) : CleanWord D :=
  (if 0 ≤ t then commutatorWord u v uminus vminus
    else commutatorWord v u vminus uminus).repeatFresh r

@[simp] theorem signedBracketWord_length (u v uminus vminus : CleanWord D) (t : ℝ) (r : ℕ) :
    (signedBracketWord u v uminus vminus t r).length =
      r * (u.length + v.length + uminus.length + vminus.length) := by
  unfold signedBracketWord
  split <;> simp [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]

/-- Both signs of time, explicit repetition threshold and a literal clean
word. Each elementary simulation is used exactly r times. -/
theorem signedBracketWord_error (A B : Operator D)
    (hA : A ∈ skewAdjoint (Operator D)) (hB : B ∈ skewAdjoint (Operator D))
    (t : ℝ) (r : ℕ) (hr : 0 < r)
    (hlarge : 4 * |t| * (‖A‖ + ‖B‖) ^ 2 ≤ (r : ℝ))
    (u v uminus vminus : CleanWord D) (ε : ℝ)
    (hu : u.Approximates (NormedSpace.exp (Real.sqrt (|t| / r) • A)) ε)
    (hv : v.Approximates (NormedSpace.exp (Real.sqrt (|t| / r) • B)) ε)
    (hum : uminus.Approximates (NormedSpace.exp ((-Real.sqrt (|t| / r)) • A)) ε)
    (hvm : vminus.Approximates (NormedSpace.exp ((-Real.sqrt (|t| / r)) • B)) ε) :
    (signedBracketWord u v uminus vminus t r).Approximates
      (NormedSpace.exp (t • bracket A B))
      (4 * (r : ℝ) * ε +
        14 * |t| * Real.sqrt |t| * (‖A‖ + ‖B‖) ^ 3 / Real.sqrt r) := by
  let s := Real.sqrt (|t| / r)
  let w := if 0 ≤ t then commutatorWord u v uminus vminus
    else commutatorWord v u vminus uminus
  have hw : w.Approximates (signedCommutatorStep A B t r) (4 * ε) := by
    by_cases ht : 0 ≤ t
    · simpa only [w, signedCommutatorStep, ite_eq_left ht, s, show ε + ε + ε + ε = 4 * ε by ring] using
        commutatorWord_approx A B hA hB s u v uminus vminus ε ε ε ε hu hv hum hvm
    · simpa only [w, signedCommutatorStep, ite_eq_right ht, s, show ε + ε + ε + ε = 4 * ε by ring] using
        commutatorWord_approx B A hB hA s v u vminus uminus ε ε ε ε hv hu hvm hum
  have hc : ‖signedCommutatorStep A B t r‖ ≤ 1 := by
    unfold signedCommutatorStep
    split
    · exact groupCommutator_norm_le_one _ _ (real_smul_skewAdjoint A hA _)
        (real_smul_skewAdjoint B hB _)
    · exact groupCommutator_norm_le_one _ _ (real_smul_skewAdjoint B hB _)
        (real_smul_skewAdjoint A hA _)
  have h := (hw.repeatFresh hc r).analytic (repeated_bracket_flow_error A B hA hB t r hr hlarge)
  simpa only [signedBracketWord, w, show (r : ℝ) * (4 * ε) = 4 * (r : ℝ) * ε by ring] using h
end Bracket

section Compression
variable {D Q : Type} [Fintype D] [Fintype Q] [DecidableEq D] [DecidableEq Q]

/-- Put the compressed computational register into the auxiliary list,
without changing any full-space matrix entry or omitting any old endpoint. -/
def compressWord (a : Q) (u : CleanWord (D × Q)) : CleanWord D where
  Q := Q × u.Q
  fintypeQ := inferInstance
  decidableQ := inferInstance
  word := {
    gates := u.word.gates.map (Matrix.reindex firstGrouping.symm firstGrouping.symm)
    letters_unitary := by
      intro V hV
      obtain ⟨U, hU, rfl⟩ := List.mem_map.mp hV
      exact reindex_mem_unitary firstGrouping.symm U (u.word.letters_unitary U hU) }
  input := (a, u.input)
  output := (a, u.output)

@[simp] theorem compressWord_length (a : Q) (u : CleanWord (D × Q)) :
    (compressWord a u).length = u.length := by simp [compressWord, CleanWord.length, UnitaryWord.length]

@[simp] theorem compressWord_card (a : Q) (u : CleanWord (D × Q)) :
    Fintype.card (compressWord a u).Q = Fintype.card Q * Fintype.card u.Q := Fintype.card_prod _ _

/-- Compression acts on the data operator literally, with no success divisor. -/
theorem compressWord_block (a : Q) (u : CleanWord (D × Q)) :
    (compressWord a u).block = compression (computationalEmbedding a) u.block := by
  have he : (compressWord a u).word.eval =
      Matrix.reindex firstGrouping.symm firstGrouping.symm u.word.eval := by
    exact (map_list_prod (Matrix.reindexAlgEquiv ℂ ℂ
      (firstGrouping (D := D) (P := Q) (Q := u.Q)).symm) u.word.gates).symm
  rw [CleanWord.block, he, endpoint_eq_matrix]
  rw [CleanWord.block, endpoint_eq_matrix, compression_eq_computationalBlock]
  rfl

/-- Compression cannot amplify any elementary implementation error,
including the unknown common scalar of the comparison. -/
theorem compressWord_approx (a : Q) (u : CleanWord (D × Q)) (V : Operator (D × Q)) (ε : ℝ)
    (hu : u.Approximates V ε) :
    (compressWord a u).Approximates (compression (computationalEmbedding a) V) ε := by
  obtain ⟨ζ, hζ, he⟩ := hu
  refine ⟨ζ, hζ, ?_⟩
  rw [compressWord_block, ← map_smul, ← map_sub]
  exact (compression_norm_le _ _).trans he

/-- A completely implemented fresh weak-compression formula. It combines
actual supplied clean flows with the checked quadratic remainder and repeats
all simulator and compression registers freshly. -/
theorem repeated_compressWord_error (a : Q) (A : Operator (D × Q))
    (hA : A ∈ skewAdjoint (Operator (D × Q))) (t : ℝ) (r : ℕ) (hr : 0 < r)
    (hsmall : |t| * ‖A‖ ≤ (r : ℝ)) (u : CleanWord (D × Q)) (ε : ℝ)
    (hu : u.Approximates (NormedSpace.exp ((t / r) • A)) ε) :
    ((compressWord a u).repeatFresh r).Approximates
      (NormedSpace.exp (t • compression (computationalEmbedding a) A))
      ((r : ℝ) * ε + 2 * t ^ 2 * ‖A‖ ^ 2 / r) := by
  exact ((compressWord_approx a u _ ε hu).repeatFresh
    (compression_flow_norm_le_one _ A hA (t / r)) r).analytic
    (computational_repeated_compression_error a A hA t r hr hsmall)
end Compression

end
end AdditiveDichotomyRebuild.AdmissibleLieClosure
