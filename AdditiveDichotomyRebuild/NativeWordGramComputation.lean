import AdditiveDichotomyRebuild.NativeWordGramComputationSource
import AdditiveDichotomyRebuild.NativeWordGramComputationPrecision
import AdditiveDichotomyRebuild.BinaryFixedComplexMatrixFamily
import AdditiveDichotomyRebuild.BinaryApproximateMatrixInverse

/-! Actual Gram and inverse-Gram programs for the original finite family
of signed-word logarithm brackets.  Every matrix program, index transport,
precision clock and inverse perturbation constant is constructed here
from the original words and the original real trace Gram matrix. -/
namespace AdditiveDichotomyRebuild.NativeWordGramComputation

open GateSemantics ComputationalBitModel PositiveWordSubstitution NativeLocalMatrixLog
open BinaryFixedComplexMatrix BinaryFiniteAlgebraicMatrixLog
open NativeWordBracketCoordinates NativeWordBracketComputation FixedMatrixLogPrecision
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

def gramInput (n r : ℕ) (bits : Binary) : Binary :=
  bits ++ List.replicate (gramShift (Fintype.card (Bits n)) r) true

@[simp] theorem gramInput_length (n r : ℕ) (bits : Binary) :
    (gramInput n r bits).length = bits.length + gramShift (Fintype.card (Bits n)) r := by
  simp only [gramInput, List.length_append, List.length_replicate]

theorem bitPolyTime_gramInput (n r : ℕ) : BitPolyTime (gramInput n r) :=
  BinarySuffixMachine.bitPolyTime_append_fixed _

def gramClock (n r : ℕ) : Binary → Binary := bracketPrecisionClock n ∘ gramInput n r

theorem bitPolyTime_gramClock (n r : ℕ) : BitPolyTime (gramClock n r) :=
  (bitPolyTime_bracketPrecisionClock n).comp (bitPolyTime_gramInput n r)

@[simp] theorem gramClock_length (n r : ℕ) (bits : Binary) :
    (gramClock n r bits).length =
      3*(bits.length + gramShift (Fintype.card (Bits n)) r + 3) +
        coefficientExponent (Fintype.card (Bits n)) + 12 := by
  simp only [gramClock, Function.comp_apply, bracketPrecisionClock_length, gramInput_length]

variable {G : GateLibrary} {n r : ℕ}

def bracketProgram (u v : Fin r → SignedWord G n) (i : Fin r) : Binary → Binary :=
  wordBracketAlgorithm (u i) (v i) ∘ gramInput n r

theorem bitPolyTime_bracketProgram (u v : Fin r → SignedWord G n) (i : Fin r) :
    BitPolyTime (bracketProgram u v i) :=
  (bitPolyTime_wordBracketAlgorithm (u i) (v i)).comp (bitPolyTime_gramInput n r)

def wordGramData (u v : Fin r → SignedWord G n) (bits : Binary) : Data r :=
  gramData (fun i => wordBracketData (u i) (v i) (gramInput n r bits))
    (gramClock n r bits).length

def wordGramProgram (u v : Fin r → SignedWord G n) : Binary → Binary :=
  familyGramOutput (Fintype.card (Bits n)) r (gramClock n r) (bracketProgram u v)

theorem bitPolyTime_wordGramProgram (u v : Fin r → SignedWord G n) :
    BitPolyTime (wordGramProgram u v) :=
  bitPolyTime_familyGramOutput _ _ _ _ (bitPolyTime_gramClock n r)
    (bitPolyTime_bracketProgram u v)

theorem wordGramProgram_encoded (u v : Fin r → SignedWord G n)
    (hu : ∀ i, operatorNorm (evaluateSigned (u i)-1) ≤ 1/2)
    (hv : ∀ i, operatorNorm (evaluateSigned (v i)-1) ≤ 1/2) (bits : Binary) :
    wordGramProgram u v bits = (matrixCodec r).put (wordGramData u v bits) := by
  have hf : (fun i => rawMatrix (Fintype.card (Bits n)) (bracketProgram u v i bits)) =
      fun i => wordBracketData (u i) (v i) (gramInput n r bits) := by
    funext i
    rw [bracketProgram, Function.comp_apply,
      wordBracketAlgorithm_encoded (u i) (v i) (hu i) (hv i), rawMatrix_put]
  rw [wordGramProgram, familyGramOutput_formula, hf]
  rfl

/-- The computed Gram matrix approximates the complexification of the
literal original real trace Gram matrix, before applying its inverse. -/
theorem wordGramData_error (u v : Fin r → SignedWord G n)
    (hu : ∀ i, operatorNorm (evaluateSigned (u i)-1) ≤ 1/2)
    (hv : ∀ i, operatorNorm (evaluateSigned (v i)-1) ≤ 1/2) (bits : Binary) :
    operatorNorm (matrixValue (wordGramData u v bits) (gramClock n r bits).length -
      complexGram u v) ≤ (2 : ℝ)^(-(bits.length : ℤ)) := by
  have hE : ∀ i, ‖indexedBracketFamily u v i‖ ≤ 2 :=
    fun i => indexed_bracket_norm_le (u i) (v i) (hu i) (hv i)
  have hclose : ∀ i,
      ‖matrixValue (wordBracketData (u i) (v i) (gramInput n r bits))
          (gramClock n r bits).length - indexedBracketFamily u v i‖ ≤
        δ (gramInput n r bits).length := by
    intro i
    simpa only [operatorNorm_eq, FixedMatrixLogPrecision.δ_eq_zpow, gramClock, Function.comp_apply,
      indexedBracketFamily] using
      wordBracketData_indexed_error (u i) (v i) (hu i) (hv i) (gramInput n r bits)
  have hM : (gramInput n r bits).length ≤ (gramClock n r bits).length := by
    rw [gramClock_length, gramInput_length]
    omega
  have h := gram_operator_error (indexedBracketFamily u v)
    (fun i => wordBracketData (u i) (v i) (gramInput n r bits))
    (gramClock n r bits).length (gramInput n r bits).length hE hclose hM
  have ht : complexTraceGram (indexedBracketFamily u v) = complexGram u v := by
    rw [complexGram_eq_indexed]
    rfl
  rw [ht, gramInput_length] at h
  change operatorNorm (matrixValue (wordGramData u v bits) (gramClock n r bits).length -
    complexGram u v) ≤ _ at h
  apply h.trans
  simpa only [FixedMatrixLogPrecision.δ_eq_zpow] using
    gram_precision (Fintype.card (Bits n)) r bits.length

theorem wordGramProgram_correct (u v : Fin r → SignedWord G n)
    (hu : ∀ i, operatorNorm (evaluateSigned (u i)-1) ≤ 1/2)
    (hv : ∀ i, operatorNorm (evaluateSigned (v i)-1) ≤ 1/2) (bits : Binary) :
    ∃ B : Data r, wordGramProgram u v bits = (matrixCodec r).put B ∧
      operatorNorm (matrixValue B (gramClock n r bits).length - complexGram u v) ≤
        (2 : ℝ)^(-(bits.length : ℤ)) :=
  ⟨wordGramData u v bits, wordGramProgram_encoded u v hu hv bits,
    wordGramData_error u v hu hv bits⟩

def wordGramInverseProgram (u v : Fin r → SignedWord G n)
    (hdet : (realGram u v).det ≠ 0) : Binary → Binary :=
  BinaryApproximateMatrixInverse.output (complexGram u v)
    (complexGram_det_ne_zero u v hdet) (wordGramProgram u v) (gramClock n r)

theorem bitPolyTime_wordGramInverseProgram (u v : Fin r → SignedWord G n)
    (hdet : (realGram u v).det ≠ 0) : BitPolyTime (wordGramInverseProgram u v hdet) :=
  BinaryApproximateMatrixInverse.bitPolyTime_output (complexGram u v)
    (complexGram_det_ne_zero u v hdet) (bitPolyTime_wordGramProgram u v)
    (bitPolyTime_gramClock n r)

/-- The only nonsingularity input is the original real Gram determinant.
All approximation code and all precision constants have been constructed
from the original words. -/
theorem wordGramInverseProgram_correct (u v : Fin r → SignedWord G n)
    (hdet : (realGram u v).det ≠ 0)
    (hu : ∀ i, operatorNorm (evaluateSigned (u i)-1) ≤ 1/2)
    (hv : ∀ i, operatorNorm (evaluateSigned (v i)-1) ≤ 1/2) (bits : Binary) :
    ∃ B : Data r, wordGramInverseProgram u v hdet bits = (matrixCodec r).put B ∧
      operatorNorm (matrixValue B (bits.length + coefficientExponent r + 2) -
        (complexGram u v)⁻¹) ≤ (2 : ℝ)^(-(bits.length : ℤ)) :=
  BinaryApproximateMatrixInverse.output_correct (complexGram u v)
    (complexGram_det_ne_zero u v hdet) (wordGramProgram u v) (gramClock n r)
    (wordGramProgram_correct u v hu hv) bits

/-- The same result with the literal original real inverse-Gram matrix
embedded entrywise in the complex matrices used by the bit codec. -/
theorem wordGramInverseProgram_correct_realGramInverse
    (u v : Fin r → SignedWord G n) (hdet : (realGram u v).det ≠ 0)
    (hu : ∀ i, operatorNorm (evaluateSigned (u i)-1) ≤ 1/2)
    (hv : ∀ i, operatorNorm (evaluateSigned (v i)-1) ≤ 1/2) (bits : Binary) :
    ∃ B : Data r, wordGramInverseProgram u v hdet bits = (matrixCodec r).put B ∧
      operatorNorm (matrixValue B (bits.length + coefficientExponent r + 2) -
        ((realGram u v)⁻¹).map (algebraMap ℝ ℂ)) ≤ (2 : ℝ)^(-(bits.length : ℤ)) := by
  obtain ⟨B, hB, he⟩ := wordGramInverseProgram_correct u v hdet hu hv bits
  exact ⟨B, hB, by simpa only [complexGram_inverse u v hdet] using he⟩

end
end AdditiveDichotomyRebuild.NativeWordGramComputation
