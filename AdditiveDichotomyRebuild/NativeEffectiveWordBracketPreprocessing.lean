import AdditiveDichotomyRebuild.NativeWordGramComputation
import AdditiveDichotomyRebuild.NativeWordBracketCoordinates
import AdditiveDichotomyRebuild.ClosedMatrixPerfectCommutator
import AdditiveDichotomyRebuild.ClosedMatrixCommutatorClosureWords

/-! A real bracket basis selected from the original native words carries
its actual numerical programs. Gram nonsingularity is derived from the
basis rather than supplied as a certificate to the preprocessing result. -/
namespace AdditiveDichotomyRebuild.NativeEffectiveWordBracketPreprocessing
open GateSemantics ComputationalBitModel PositiveWordSubstitution NativeLocalMatrixLog
open NativeRestrictedWordNet ClosedMatrixFlowLie PositiveInvariantLieDecomposition
open NativeWordBracketCoordinates NativeWordBracketComputation NativeWordGramComputation
open ClosedMatrixIdentityComponent ClosedMatrixCommutatorClosure ClosedMatrixPerfectCommutator
open scoped BigOperators Matrix.Norms.L2Operator
attribute [local instance] LieRing.ofAssociativeRing
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

structure Preprocessing (G : GateLibrary) (n : ℕ) (H : Submonoid (QubitMatrix n))
    (hclosed : IsClosed (H : Set (QubitMatrix n))) where
  size : ℕ
  lengthBound : ℕ
  left : Fin size → SignedWord G n
  right : Fin size → SignedWord G n
  basis : Module.Basis (Fin size) ℝ (matrixFlowLieSubalgebra H hclosed).toSubmodule
  left_mem : ∀ i, evaluateSigned (left i) ∈ H
  right_mem : ∀ i, evaluateSigned (right i) ∈ H
  left_near : ∀ i, operatorNorm (evaluateSigned (left i)-1) ≤ 1/2
  right_near : ∀ i, operatorNorm (evaluateSigned (right i)-1) ≤ 1/2
  left_length : ∀ i, (left i).length ≤ lengthBound
  right_length : ∀ i, (right i).length ≤ lengthBound
  basis_eq : ∀ i, (basis i : QubitMatrix n) = wordLogBracket (left i) (right i)

theorem exists_preprocessing (G : GateLibrary) (n : ℕ)
    (H : Submonoid (QubitMatrix n)) (hclosed : IsClosed (H : Set (QubitMatrix n)))
    (hunitary : (H : Set (QubitMatrix n)) ⊆ unitary (QubitMatrix n))
    (hstar : ∀ U ∈ H, U.conjTranspose ∈ H)
    (hperfect : derived (matrixFlowLieSubalgebra H hclosed) = ⊤)
    (hdense : (H : Set (QubitMatrix n)) ⊆ closure (restrictedValues G n H)) :
    Nonempty (Preprocessing G n H hclosed) := by
  obtain ⟨ε,hε,hhalf,d,N,u,v,b,hwords,hdet,hbound,hreconstruct,hcoordinates⟩ :=
    exists_native_word_bracket_coordinates G n H hclosed hunitary hstar hperfect hdense
  exact ⟨{ size := d, lengthBound := N, left := u, right := v, basis := b
           left_mem := fun i => (hwords i).1
           right_mem := fun i => (hwords i).2.1
           left_near := fun i => (hwords i).2.2.1.le.trans hhalf
           right_near := fun i => (hwords i).2.2.2.1.le.trans hhalf
           left_length := fun i => (hwords i).2.2.2.2.1
           right_length := fun i => (hwords i).2.2.2.2.2.1
           basis_eq := fun i => (hwords i).2.2.2.2.2.2 }⟩

variable {G : GateLibrary} {n : ℕ} {H : Submonoid (QubitMatrix n)}
  {hclosed : IsClosed (H : Set (QubitMatrix n))}

theorem gram_det_ne_zero (p : Preprocessing G n H hclosed) : (realGram p.left p.right).det ≠ 0 := by
  have he : (fun i => (p.basis i : QubitMatrix n)) =
      fun i => wordLogBracket (p.left i) (p.right i) := funext p.basis_eq
  unfold realGram
  rw [← he]
  exact traceGram_basis_det_ne_zero _ p.basis

def inverseGramProgram (p : Preprocessing G n H hclosed) : Binary → Binary :=
  wordGramInverseProgram p.left p.right (gram_det_ne_zero p)

theorem bitPolyTime_inverseGramProgram (p : Preprocessing G n H hclosed) :
    BitPolyTime (inverseGramProgram p) := bitPolyTime_wordGramInverseProgram _ _ _

theorem inverseGramProgram_correct (p : Preprocessing G n H hclosed) (bits : Binary) :
    ∃ A : BinaryFixedComplexMatrix.Data p.size,
      inverseGramProgram p bits = (BinaryFixedComplexMatrix.matrixCodec p.size).put A ∧
      operatorNorm (BinaryFixedComplexMatrix.matrixValue A
        (bits.length+FixedMatrixLogPrecision.coefficientExponent p.size+2)-
          ((realGram p.left p.right)⁻¹).map (algebraMap ℝ ℂ)) ≤ (2:ℝ)^(-(bits.length:ℤ)) :=
  wordGramInverseProgram_correct_realGramInverse p.left p.right (gram_det_ne_zero p)
    p.left_near p.right_near bits

theorem reconstruct (p : Preprocessing G n H hclosed) (X : QubitMatrix n)
    (hX : X ∈ matrixFlowLieSubalgebra H hclosed) :
    (∑ j, gramCoordinate (fun i => wordLogBracket (p.left i) (p.right i)) X j •
      wordLogBracket (p.left j) (p.right j)) = X := by
  have he : (fun i => (p.basis i : QubitMatrix n)) =
      fun i => wordLogBracket (p.left i) (p.right i) := funext p.basis_eq
  have h := gramCoordinate_basis_reconstruct _ p.basis ⟨X,hX⟩
  rw [he] at h
  simpa only [p.basis_eq] using h

abbrev NativePreprocessing (G : GateLibrary) (n : ℕ) :=
  Preprocessing G n (commutatorClosure (nativeMatrixMonoid G n))
    (commutatorClosure_closed (nativeMatrixMonoid G n))

/-- All subgroup, perfectness, density and word-basis hypotheses are
derived for the original native library at the fixed width. -/
theorem exists_native_preprocessing (G : GateLibrary) (n : ℕ) :
    Nonempty (NativePreprocessing G n) :=
  exists_preprocessing G n (commutatorClosure (nativeMatrixMonoid G n))
    (commutatorClosure_closed (nativeMatrixMonoid G n))
    (commutatorClosure_unitary (nativeMatrixMonoid G n) (nativeMatrixMonoid_closed G n)
      (nativeMatrixMonoid_unitary G n) (nativeMatrixMonoid_star G n))
    (commutatorClosure_star (nativeMatrixMonoid G n))
    (commutator_flow_perfect (nativeMatrixMonoid G n) (nativeMatrixMonoid_closed G n)
      (nativeMatrixMonoid_unitary G n) (nativeMatrixMonoid_star G n))
    (native_commutatorClosure_restrictedValues_dense G n)

def nativePreprocessing (G : GateLibrary) (n : ℕ) : NativePreprocessing G n :=
  Classical.choice (exists_native_preprocessing G n)

def nativeInverseGramProgram (G : GateLibrary) (n : ℕ) : Binary → Binary :=
  inverseGramProgram (nativePreprocessing G n)

theorem bitPolyTime_nativeInverseGramProgram (G : GateLibrary) (n : ℕ) :
    BitPolyTime (nativeInverseGramProgram G n) := bitPolyTime_inverseGramProgram _

/-- The original library alone supplies the finite bit program and its
literal inverse-Gram numerical semantics; no preprocessing oracle is an input. -/
theorem nativeInverseGramProgram_correct (G : GateLibrary) (n : ℕ) (bits : Binary) :
    let p := nativePreprocessing G n
    ∃ A : BinaryFixedComplexMatrix.Data p.size,
      nativeInverseGramProgram G n bits = (BinaryFixedComplexMatrix.matrixCodec p.size).put A ∧
      operatorNorm (BinaryFixedComplexMatrix.matrixValue A
        (bits.length+FixedMatrixLogPrecision.coefficientExponent p.size+2)-
          ((realGram p.left p.right)⁻¹).map (algebraMap ℝ ℂ)) ≤ (2:ℝ)^(-(bits.length:ℤ)) :=
  inverseGramProgram_correct (nativePreprocessing G n) bits

end
end AdditiveDichotomyRebuild.NativeEffectiveWordBracketPreprocessing
