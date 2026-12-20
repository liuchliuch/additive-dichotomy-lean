import AdditiveDichotomyRebuild.PauliSamplingCoordinates
import AdditiveDichotomyRebuild.BinaryAlgebraicBasisSamplingTable

/-! The actual four algebraic endpoint probabilities in the normalized
Hermitian Pauli basis, and their three conditional Bernoulli parameters. -/
namespace AdditiveDichotomyRebuild.BinaryAlgebraicPauliSampling
open GateSemantics CommonUnaryFrame NativeFrameTowerTransport CollectiveConservation
open TensorFrameReflection MonomialCircuitEstimator PauliSamplingCoordinates
open BinaryProductBernoulliSampler DyadicSamplingApproximation
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

def unaryEndpoint (V : UnaryFrame) (b : Bit) : UnaryState :=
  fun a => V.matrix.conjTranspose a b

theorem unaryEndpoint_normalized (V : UnaryFrame) (b : Bit) :
    UnaryNormalized (unaryEndpoint V b) :=
  (conjTranspose_isUnitary V.unitary).sum_norm_sq b

theorem unaryPauli_algebraic (j : Fin 4) : AlgebraicMatrix (unaryPauli j) := by
  fin_cases j
  · intro i k
    change IsAlgebraic ℚ ((1 : UnaryMatrix) i k)
    by_cases h : i = k
    · subst k
      rw [Matrix.one_apply_eq]
      exact isAlgebraic_one
    · rw [Matrix.one_apply_ne h]
      exact isAlgebraic_zero
  · exact pauliBasis_algebraic 0
  · exact pauliBasis_algebraic 1
  · exact pauliBasis_algebraic 2

def pauliMass (V : UnaryFrame) (b : Bit) (j : Fin 4) : ℝ :=
  ‖Matrix.trace (unaryPauli j * density (unaryEndpoint V b))‖^2/2

theorem pauliMass_nonneg (V : UnaryFrame) (b : Bit) (j : Fin 4) :
    0 ≤ pauliMass V b j := by unfold pauliMass; positivity

theorem pauliMass_sum (V : UnaryFrame) (b : Bit) : (∑ j, pauliMass V b j) = 1 :=
  unaryExpectation_mass_sum _ (unaryEndpoint_normalized V b)

theorem pauliMass_sum_four (V : UnaryFrame) (b : Bit) :
    pauliMass V b 0 + pauliMass V b 1 + pauliMass V b 2 + pauliMass V b 3 = 1 := by
  simpa [Fin.sum_univ_succ,add_assoc] using pauliMass_sum V b

theorem pauliMass_algebraic (V : UnaryFrame) (hV : AlgebraicFrame V) (b : Bit) (j : Fin 4) :
    IsAlgebraic ℚ (pauliMass V b j) := by
  have hs (a : Bit) : IsAlgebraic ℚ (unaryEndpoint V b a) :=
    CollectiveConservation.algebraic_star (hV b a)
  have hd : AlgebraicMatrix (density (unaryEndpoint V b)) := fun a c =>
    (hs a).mul (CollectiveConservation.algebraic_star (hs c))
  have hp := (unaryPauli_algebraic j).mul hd
  have ht : IsAlgebraic ℚ (Matrix.trace (unaryPauli j * density (unaryEndpoint V b))) :=
    algebraic_finset_sum _ _ (fun i _ => hp i i)
  have hnorm := ((algebraic_re ht).mul (algebraic_re ht)).add
    ((algebraic_im ht).mul (algebraic_im ht))
  have htwo : IsAlgebraic ℚ (2:ℝ) := isAlgebraic_natCast 2
  simpa only [pauliMass,← Complex.normSq_eq_norm_sq,Complex.normSq_apply,div_eq_mul_inv] using
    hnorm.mul htwo.inv

def pauliLaw (V : UnaryFrame) (b : Bit) : FiniteLaw (Fin 4) where
  mass := pauliMass V b
  nonneg := pauliMass_nonneg V b
  total := pauliMass_sum V b

/-- Conditional probability in a possibly zero-mass branch. Real division
totalizes the zero denominator to zero. -/
def conditionalProbability (p q : ℝ) (hp : IsAlgebraic ℚ p) (hq : IsAlgebraic ℚ q)
    (hp0 : 0 ≤ p) (hq0 : 0 ≤ q) : FixedProbability where
  value := q/(p+q)
  algebraic := hq.mul (hp.add hq).inv
  nonneg := div_nonneg hq0 (add_nonneg hp0 hq0)
  le_one := by
    by_cases he : p+q = 0
    · simp [he]
    · apply (div_le_one (lt_of_le_of_ne (add_nonneg hp0 hq0) (Ne.symm he))).mpr
      linarith

def parameter (V : UnaryFrame) (hV : AlgebraicFrame V) (b : Bit) : Fin 3 → FixedProbability
  | 0 =>
      { value := pauliMass V b 2 + pauliMass V b 3
        algebraic := (pauliMass_algebraic V hV b 2).add (pauliMass_algebraic V hV b 3)
        nonneg := add_nonneg (pauliMass_nonneg V b 2) (pauliMass_nonneg V b 3)
        le_one := by
          have hs := pauliMass_sum_four V b
          have h₀ := pauliMass_nonneg V b 0
          have h₁ := pauliMass_nonneg V b 1
          linarith }
  | 1 => conditionalProbability (pauliMass V b 0) (pauliMass V b 1)
      (pauliMass_algebraic V hV b 0) (pauliMass_algebraic V hV b 1)
      (pauliMass_nonneg V b 0) (pauliMass_nonneg V b 1)
  | 2 => conditionalProbability (pauliMass V b 2) (pauliMass V b 3)
      (pauliMass_algebraic V hV b 2) (pauliMass_algebraic V hV b 3)
      (pauliMass_nonneg V b 2) (pauliMass_nonneg V b 3)

def treeLabel (bits : Fin 3 → Bool) : Fin 4 :=
  if bits 0 then (if bits 2 then 3 else 2) else (if bits 1 then 1 else 0)

def treeLaw (V : UnaryFrame) (hV : AlgebraicFrame V) (b : Bit) : FiniteLaw (Fin 4) :=
  (FiniteLaw.pi (fun j => bernoulliLaw (parameter V hV b j))).map treeLabel

end
end AdditiveDichotomyRebuild.BinaryAlgebraicPauliSampling
