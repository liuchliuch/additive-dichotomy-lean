import AdditiveDichotomyRebuild.NativeSignedWordAlgebraic
import AdditiveDichotomyRebuild.BinaryFiniteAlgebraicMatrixLog
import AdditiveDichotomyRebuild.NativeInfiniteWordLogControl

/-! The original signed-word logarithms used by the native Lie-control
construction have actual polynomial-time numerical programs. The word,
matrix entries, common exponent and approximation code are not oracles. -/
namespace AdditiveDichotomyRebuild.NativeWordLogComputation
open GateSemantics ComputationalBitModel PositiveWordSubstitution
open NativeLocalMatrixLog NativeSignedWordAlgebraic
open ProjectiveTower NativePolynomialCleanControl EncodedNativeLieControls
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

def WordLogApproximation {G : GateLibrary} {n : ℕ}
    (w : SignedWord G n) (f : Binary → Binary) : Prop :=
  ∀ bits, ∃ A : BinaryFixedComplexMatrix.Data (Fintype.card (Bits n)),
    f bits = (BinaryFixedComplexMatrix.matrixCodec (Fintype.card (Bits n))).put A ∧
      operatorNorm (BinaryFiniteAlgebraicMatrixLog.unindexedValue (Bits n) A
        (3*bits.length+FixedMatrixLogPrecision.coefficientExponent (Fintype.card (Bits n))+12)-
          matrixLog (evaluateSigned w)) ≤ (2:ℝ)^(-(bits.length:ℤ))

def wordLogAlgorithm {G : GateLibrary} {n : ℕ} (w : SignedWord G n) : Binary → Binary :=
  BinaryFiniteAlgebraicMatrixLog.algorithm (evaluateSigned w) (evaluateSigned_algebraic w)

theorem bitPolyTime_wordLogAlgorithm {G : GateLibrary} {n : ℕ} (w : SignedWord G n) :
    BitPolyTime (wordLogAlgorithm w) :=
  BinaryFiniteAlgebraicMatrixLog.bitPolyTime_algorithm _ _

theorem wordLogAlgorithm_correct {G : GateLibrary} {n : ℕ} (w : SignedWord G n)
    (hnear : operatorNorm (evaluateSigned w-1) ≤ 1/2) :
    WordLogApproximation w (wordLogAlgorithm w) := by
  have hu := evaluateSigned_isUnitary w
  exact BinaryFiniteAlgebraicMatrixLog.algorithm_correct (evaluateSigned w)
    (evaluateSigned_algebraic w) hu.1 hu.2 hnear

/-- One signed word gives a polynomial native control and admits a
polynomial-time algorithm for approximating its matrix logarithm. -/
theorem infinite_nonmonomial_computable_control (G : GateLibrary)
    (hM : ¬ SatisfiesMonomialCondition G)
    (hinf : ∃ n, ¬ Finite (projectiveWidthGroup G n)) :
    ∃ (n : ℕ) (w : SignedWord G n) (A : QubitMatrix n),
      ‖evaluateSigned w-1‖ < 1/2 ∧
      A = (-Complex.I) • matrixLog (evaluateSigned w) ∧
      A.conjTranspose = A ∧ Matrix.trace A = 0 ∧ A ≠ 0 ∧
      (¬ ∃ c : ℂ, A = c • (1 : QubitMatrix n)) ∧
      PolynomialNativeCleanGenerator G (skewOperator A) ∧
      BitPolyTime (wordLogAlgorithm w) ∧ WordLogApproximation w (wordLogAlgorithm w) := by
  obtain ⟨n,w,A,hnear,hA,hhermitian,htrace,hne,hnonscalar,hcontrol⟩ :=
    NativeInfiniteWordLogControl.exists_word_log_polynomial_native_control G hM hinf
  exact ⟨n,w,A,hnear,hA,hhermitian,htrace,hne,hnonscalar,hcontrol,
    bitPolyTime_wordLogAlgorithm w,wordLogAlgorithm_correct w hnear.le⟩

end
end AdditiveDichotomyRebuild.NativeWordLogComputation
