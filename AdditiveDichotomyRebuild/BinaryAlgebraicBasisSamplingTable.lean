import AdditiveDichotomyRebuild.BinaryProductBernoulliAlgorithm
import AdditiveDichotomyRebuild.BinaryFiniteLocalPermutationCircuitBits
import AdditiveDichotomyRebuild.NativeAlgebraicMonomialFrame

/-! The fixed two-entry Bernoulli table for the actual coordinates V†|x⟩.
Its row index is the original computational-basis input bit. -/
namespace AdditiveDichotomyRebuild.BinaryAlgebraicBasisSampling
open GateSemantics ComputationalBitModel CommonUnaryFrame TensorFrameReflection
open NativeFrameTowerTransport CollectiveConservation MonomialCircuitEstimator
open BinaryProductBernoulliSampler DyadicSamplingApproximation
open BinaryFiniteLocalPermutationCircuit
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

def bitIndex (b : Bool) : Bit := if b then 1 else 0

@[simp] theorem bitIndex_symbol (b : Bit) : bitIndex (symbol b) = b := by
  fin_cases b <;> rfl

theorem frame_row_mass (V : UnaryFrame) (b : Bit) :
    ‖V.matrix b 0‖ ^ 2 + ‖V.matrix b 1‖ ^ 2 = 1 := by
  simpa [Fin.sum_univ_succ,Matrix.conjTranspose_apply] using
    (conjTranspose_isUnitary V.unitary).sum_norm_sq b

def basisProbability (V : UnaryFrame) (hV : AlgebraicFrame V) (b : Bit) :
    FixedProbability where
  value := ‖V.matrix b 1‖ ^ 2
  algebraic := by
    have h := ((algebraic_re (hV b 1)).mul (algebraic_re (hV b 1))).add
      ((algebraic_im (hV b 1)).mul (algebraic_im (hV b 1)))
    simpa only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply] using h
  nonneg := sq_nonneg _
  le_one := by
    have h := frame_row_mass V b
    nlinarith [sq_nonneg ‖V.matrix b 0‖]

def basisTable (V : UnaryFrame) (hV : AlgebraicFrame V) : List FixedProbability :=
  [basisProbability V hV 0,basisProbability V hV 1]

def basisIndices (V : UnaryFrame) (hV : AlgebraicFrame V) {n : ℕ} (x : Bits n) :
    Fin n → Fin (basisTable V hV).length := x

@[simp] theorem basisTable_get (V : UnaryFrame) (hV : AlgebraicFrame V) (b : Bit) :
    (basisTable V hV).get b = basisProbability V hV b := by
  fin_cases b <;> rfl

/-- The true-coordinate probability uses row x, column 1 of V, since the
coordinate amplitude is conj(V[x,1]). -/
theorem bernoulli_basis_mass (V : UnaryFrame) (hV : AlgebraicFrame V)
    (x : Bit) (b : Bool) :
    (bernoulliLaw (basisProbability V hV x)).mass b =
      ‖V.matrix.conjTranspose (bitIndex b) x‖ ^ 2 := by
  have h := frame_row_mass V x
  cases b
  · simp only [bernoulliLaw,basisProbability,Bool.false_eq_true,ite_false,
      bitIndex,Matrix.conjTranspose_apply,norm_star]
    linarith
  · simp [bernoulliLaw,basisProbability,bitIndex,Matrix.conjTranspose_apply]

def basisLaw (V : UnaryFrame) (hV : AlgebraicFrame V) {n : ℕ} (x : Bits n) :
    FiniteLaw (Fin n → Bool) :=
  FiniteLaw.pi (fun i => bernoulliLaw (basisProbability V hV (x i)))

/-- This product law is exactly the squared mass of the original framed
computational-basis vector, with the original wire order. -/
theorem basisLaw_mass (V : UnaryFrame) (hV : AlgebraicFrame V)
    {n : ℕ} (x : Bits n) (z : Fin n → Bool) :
    (basisLaw V hV x).mass z =
      ‖framedEndpoint V x (ofBooleanConfiguration z)‖ ^ 2 := by
  rw [framedEndpoint_mass_product]
  change (∏ i, (bernoulliLaw (basisProbability V hV (x i))).mass (z i)) = _
  apply Finset.prod_congr rfl
  intro i _
  exact bernoulli_basis_mass V hV (x i) (z i)

theorem basisLaw_eq_table_product (V : UnaryFrame) (hV : AlgebraicFrame V)
    {n : ℕ} (x : Bits n) :
    basisLaw V hV x = FiniteLaw.pi
      (fun i => bernoulliLaw ((basisTable V hV).get (basisIndices V hV x i))) := by
  unfold basisLaw
  congr 1
  funext i
  rw [basisTable_get]
  rfl

end
end AdditiveDichotomyRebuild.BinaryAlgebraicBasisSampling
