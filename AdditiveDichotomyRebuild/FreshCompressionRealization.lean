import AdditiveDichotomyRebuild.WeakCompressionBounds

/-!
# Literal fresh-register realization of weak compression

The full matrix is a product of padded unitaries on fresh registers. Only
its final complete computational endpoint is selected. The endpoint equals
the repeated unnormalized compressed block, so the operator-norm theorem
in `WeakCompressionBounds` applies without a success-amplitude divisor.
This constructs the mathematical ideal flow, not a positive native circuit.
-/

namespace AdditiveDichotomyRebuild.FreshCompressionRealization

open WeakCompressionBounds
open scoped BigOperators Kronecker

noncomputable section

section FreshPair

variable {D P Q I K : Type*} [Fintype D] [Fintype P] [Fintype Q]
  [DecidableEq D] [DecidableEq P] [DecidableEq Q]
  [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K]

/-- Literal identity padding preserves both unitary equations. -/
theorem kronecker_one_mem_unitary (U : Matrix I I ℂ)
    (hU : U ∈ unitary (Matrix I I ℂ)) :
    U ⊗ₖ (1 : Matrix K K ℂ) ∈ unitary (Matrix (I × K) (I × K) ℂ) := by
  rcases Unitary.mem_iff.mp hU with ⟨hl, hr⟩
  change U.conjTranspose * U = 1 at hl
  change U * U.conjTranspose = 1 at hr
  apply Unitary.mem_iff.mpr
  constructor
  · simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, one_mul,
      hl, Matrix.one_kronecker_one]
  · simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, one_mul,
      hr, Matrix.one_kronecker_one]

/-- Relabeling the full basis changes no amplitudes or unitarity equation. -/
theorem reindex_mem_unitary (e : I ≃ K) (U : Matrix I I ℂ)
    (hU : U ∈ unitary (Matrix I I ℂ)) :
    Matrix.reindex e e U ∈ unitary (Matrix K K ℂ) := by
  let f := Matrix.reindexAlgEquiv ℂ ℂ e
  have hs : (f U).conjTranspose = f U.conjTranspose :=
    Matrix.conjTranspose_reindex e e U
  rcases Unitary.mem_iff.mp hU with ⟨hl, hr⟩
  change U.conjTranspose * U = 1 at hl
  change U * U.conjTranspose = 1 at hr
  apply Unitary.mem_iff.mpr
  change (f U).conjTranspose * f U = 1 ∧ f U * (f U).conjTranspose = 1
  constructor
  · rw [hs, ← map_mul, hl, map_one]
  · rw [hs, ← map_mul, hr, map_one]

def firstGrouping : D × (P × Q) ≃ (D × P) × Q := (Equiv.prodAssoc D P Q).symm

def lastGrouping : D × (P × Q) ≃ (D × Q) × P where
  toFun p := ((p.1, p.2.2), p.2.1)
  invFun p := (p.1.1, (p.2, p.1.2))
  left_inv p := by rcases p with ⟨d, p, q⟩; rfl
  right_inv p := by rcases p with ⟨⟨d, q⟩, p⟩; rfl

def liftFirst (U : Matrix (D × P) (D × P) ℂ) :
    Matrix (D × (P × Q)) (D × (P × Q)) ℂ :=
  Matrix.reindex firstGrouping.symm firstGrouping.symm (U ⊗ₖ (1 : Matrix Q Q ℂ))

def liftLast (V : Matrix (D × Q) (D × Q) ℂ) :
    Matrix (D × (P × Q)) (D × (P × Q)) ℂ :=
  Matrix.reindex lastGrouping.symm lastGrouping.symm (V ⊗ₖ (1 : Matrix P P ℂ))

@[simp] theorem liftFirst_apply (U : Matrix (D × P) (D × P) ℂ)
    (y x : D) (p' p : P) (q' q : Q) :
    liftFirst U (y, (p', q')) (x, (p, q)) =
      U (y, p') (x, p) * (if q' = q then 1 else 0) := rfl

@[simp] theorem liftLast_apply (V : Matrix (D × Q) (D × Q) ℂ)
    (y x : D) (p' p : P) (q' q : Q) :
    liftLast V (y, (p', q')) (x, (p, q)) =
      V (y, q') (x, q) * (if p' = p then 1 else 0) := rfl

/-- Full-space chronological composition, before any endpoint is taken. -/
def appendFresh (U : Matrix (D × P) (D × P) ℂ)
    (V : Matrix (D × Q) (D × Q) ℂ) :
    Matrix (D × (P × Q)) (D × (P × Q)) ℂ := liftLast V * liftFirst U

theorem appendFresh_mem_unitary (U : Matrix (D × P) (D × P) ℂ)
    (V : Matrix (D × Q) (D × Q) ℂ)
    (hU : U ∈ unitary (Matrix (D × P) (D × P) ℂ))
    (hV : V ∈ unitary (Matrix (D × Q) (D × Q) ℂ)) :
    appendFresh U V ∈ unitary (Matrix (D × (P × Q)) (D × (P × Q)) ℂ) :=
  (unitary _).mul_mem
    (reindex_mem_unitary lastGrouping.symm _ (kronecker_one_mem_unitary V hV))
    (reindex_mem_unitary firstGrouping.symm _ (kronecker_one_mem_unitary U hU))

/-- Selecting both complete final auxiliary strings produces the product
of the two endpoint blocks. No intermediate measurement is performed. -/
theorem computationalBlock_appendFresh (U : Matrix (D × P) (D × P) ℂ)
    (V : Matrix (D × Q) (D × Q) ℂ) (p : P) (q : Q) :
    computationalBlock (appendFresh U V) (p, q) =
      computationalBlock V q * computationalBlock U p := by
  ext y x
  simp [computationalBlock, appendFresh, Matrix.mul_apply,
    Fintype.sum_prod_type, mul_ite, ite_mul]

end FreshPair

/-! A nested product stores every fresh auxiliary label, including all
labels from all earlier steps. The final endpoint specifies all of them. -/

def Registers (Q : Type*) : ℕ → Type _
  | 0 => PUnit
  | M + 1 => Registers Q M × Q

instance (priority := 100) registersFintype {Q : Type*} [Fintype Q] (M : ℕ) : Fintype (Registers Q M) := by
  induction M with
  | zero => exact inferInstanceAs (Fintype PUnit)
  | succ M ih =>
    change Fintype (Registers Q M × Q)
    letI := ih
    infer_instance

instance (priority := 100) registersDecidableEq {Q : Type*} [DecidableEq Q] (M : ℕ) :
    DecidableEq (Registers Q M) := by
  induction M with
  | zero => exact inferInstanceAs (DecidableEq PUnit)
  | succ M ih =>
    change DecidableEq (Registers Q M × Q)
    letI := ih
    infer_instance

def allEndpoints {Q : Type*} (a : Q) : (M : ℕ) → Registers Q M
  | 0 => PUnit.unit
  | M + 1 => (allEndpoints a M, a)

section Repeated

variable {D Q : Type*} [Fintype D] [Fintype Q] [DecidableEq D] [DecidableEq Q]

/-- The same ideal unitary interacts with the data and one new register
per step. All preceding registers are literal identity spectators. -/
def freshPower (U : Matrix (D × Q) (D × Q) ℂ) :
    (M : ℕ) → Matrix (D × Registers Q M) (D × Registers Q M) ℂ
  | 0 => 1
  | M + 1 => appendFresh (freshPower U M) U

theorem freshPower_mem_unitary (U : Matrix (D × Q) (D × Q) ℂ)
    (hU : U ∈ unitary (Matrix (D × Q) (D × Q) ℂ)) (M : ℕ) :
    freshPower U M ∈ unitary (Matrix (D × Registers Q M) (D × Registers Q M) ℂ) := by
  induction M with
  | zero => exact (unitary _).one_mem
  | succ M ih => exact appendFresh_mem_unitary _ U ih hU

/-- One final, complete endpoint of the entire fresh-register product is
exactly the power of the single unnormalized block. -/
theorem computationalBlock_freshPower (U : Matrix (D × Q) (D × Q) ℂ) (a : Q) (M : ℕ) :
    computationalBlock (freshPower U M) (allEndpoints a M) =
      computationalBlock U a ^ M := by
  induction M with
  | zero =>
    ext y x
    simp [computationalBlock, freshPower, Matrix.one_apply]
  | succ M ih =>
    change computationalBlock (appendFresh (freshPower U M) U) (allEndpoints a M, a) = _
    rw [computationalBlock_appendFresh, ih, pow_succ']

/-- Convert the actual Hilbert flow to its exact matrix, with no norm change. -/
def flowMatrix (A : Operator (D × Q)) (s : ℝ) : Matrix (D × Q) (D × Q) ℂ :=
  (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := D × Q)).symm (NormedSpace.exp (s • A))

theorem flowMatrix_mem_unitary (A : Operator (D × Q))
    (hA : A ∈ skewAdjoint (Operator (D × Q))) (s : ℝ) :
    flowMatrix A s ∈ unitary (Matrix (D × Q) (D × Q) ℂ) := by
  haveI : CompleteSpace (Hilbert (D × Q)) := PiLp.completeSpace 2 (fun _ : D × Q => ℂ)
  haveI : CompleteSpace (Operator (D × Q)) := ContinuousLinearMap.instCompleteSpace
  letI : NormedAlgebra ℚ (Operator (D × Q)) := .restrictScalars ℚ ℂ _
  exact Unitary.map_mem (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := D × Q)).symm
    (NormedSpace.exp_mem_unitary_of_mem_skewAdjoint (real_smul_skewAdjoint A hA s))

/-- The entire fresh-register ideal evolution is unitary before any
auxiliary endpoint is selected. -/
theorem fresh_flow_mem_unitary (A : Operator (D × Q))
    (hA : A ∈ skewAdjoint (Operator (D × Q))) (s : ℝ) (M : ℕ) :
    freshPower (flowMatrix A s) M ∈
      unitary (Matrix (D × Registers Q M) (D × Registers Q M) ℂ) :=
  freshPower_mem_unitary _ (flowMatrix_mem_unitary A hA s) M

/-- The quantitative theorem now concerns one complete endpoint of one
explicit full-space unitary, on M distinct fresh auxiliary registers. -/
theorem fresh_computational_compression_error (a : Q) (A : Operator (D × Q))
    (hA : A ∈ skewAdjoint (Operator (D × Q))) (t : ℝ) (M : ℕ)
    (hM : 0 < M) (hsmall : |t| * ‖A‖ ≤ (M : ℝ)) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ)
        (computationalBlock (freshPower (flowMatrix A (t / M)) M) (allEndpoints a M)) -
      NormedSpace.exp (t • compression (computationalEmbedding (D := D) a) A)‖ ≤
      2 * t ^ 2 * ‖A‖ ^ 2 / M := by
  rw [computationalBlock_freshPower, map_pow, ← compression_eq_computationalBlock]
  simpa only [flowMatrix, StarAlgEquiv.apply_symm_apply] using
    computational_repeated_compression_error a A hA t M hM hsmall

end Repeated

end

end AdditiveDichotomyRebuild.FreshCompressionRealization
