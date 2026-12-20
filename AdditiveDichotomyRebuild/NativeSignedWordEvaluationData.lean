import AdditiveDichotomyRebuild.PositiveNativeWordCodecDispatch
import AdditiveDichotomyRebuild.PositiveNativeWordCodecOperations
import AdditiveDichotomyRebuild.NativeSignedWordAlgebraic
import AdditiveDichotomyRebuild.BinaryFixedComplexMatrixPowers
import AdditiveDichotomyRebuild.BinaryFixedAlgebraicMatrix
import AdditiveDichotomyRebuild.BinaryFiniteAlgebraicMatrixLog

/-! Numerical evaluation of varying native words uses only a fixed table
of the original placed gates and their literal adjoints. -/
namespace AdditiveDichotomyRebuild.NativeSignedWordEvaluation
open GateSemantics ComputationalBitModel PositiveWordSubstitution PositiveNativeWordCodec
open BinaryFixedComplexMatrix BinaryFiniteAlgebraicMatrixLog NativeLocalMatrixLog
open BinaryBlockDecoderMachine BinarySecondBlockDecoder
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)
open BinaryNaturalDivision (bitPolyTime_const)
open FixedMatrixLogPrecision (δ)
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

abbrev dimension (n : ℕ) : ℕ := Fintype.card (Bits n)

def letterData {G : GateLibrary} {n : ℕ} (a : SignedApplication G n) (b : ℕ) :
    Data (dimension n) :=
  BinaryFixedAlgebraicMatrix.fixedMatrixData (indexedMatrix a.matrix)
    (algebraic_indexedMatrix _ (NativeSignedWordAlgebraic.signed_application_algebraic a)) b

def letterProgram (G : GateLibrary) (n : ℕ) : Binary → Binary :=
  signedDispatch G n firstPayload
    (fun bits => identityOutput (dimension n) (secondPayload bits ++ [false,false]))
    (fun a bits => BinaryFixedAlgebraicMatrix.fixedMatrixOutput (indexedMatrix a.matrix)
      (algebraic_indexedMatrix _ (NativeSignedWordAlgebraic.signed_application_algebraic a))
        (secondPayload bits))

theorem bitPolyTime_letterProgram (G : GateLibrary) (n : ℕ) :
    BitPolyTime (letterProgram G n) := by
  apply bitPolyTime_signedDispatch G n bitPolyTime_firstPayload
  · exact (bitPolyTime_identityOutput _).comp
      (bitPolyTime_secondPayload.append (bitPolyTime_const _))
  · intro a
    exact (BinaryFixedAlgebraicMatrix.bitPolyTime_fixedMatrixOutput _ _).comp bitPolyTime_secondPayload

theorem letterProgram_encoded {G : GateLibrary} {n : ℕ}
    (a : SignedApplication G n) (clock : Binary) :
    letterProgram G n (pack (signedApplicationPayload a) clock) =
      (matrixCodec (dimension n)).put (letterData a clock.length) := by
  rw [letterProgram, signedDispatch_exact G n _ _ _ _ a (firstPayload_pack _ _)]
  simp only [secondPayload_pack, BinaryFixedAlgebraicMatrix.fixedMatrixOutput_formula,letterData]

theorem letterProgram_canonical (G : GateLibrary) (n : ℕ) (bits : Binary) :
    ∃ A : Data (dimension n), letterProgram G n bits = (matrixCodec (dimension n)).put A := by
  apply signedDispatch_property G n _ _ _ bits
    (fun out => ∃ A : Data (dimension n), out = (matrixCodec (dimension n)).put A)
  · exact ⟨_, identityOutput_formula _ _⟩
  · intro a
    exact ⟨_, BinaryFixedAlgebraicMatrix.fixedMatrixOutput_formula _ _ _⟩

theorem letterData_error {G : GateLibrary} {n : ℕ} (a : SignedApplication G n) (b : ℕ) :
    operatorNorm (matrixValue (letterData a b) (b+2)-indexedMatrix a.matrix) ≤
      (dimension n : ℝ)^2 * δ b := by
  have h := BinaryFixedAlgebraicMatrix.fixedMatrixData_operator_error (indexedMatrix a.matrix)
      (algebraic_indexedMatrix _ (NativeSignedWordAlgebraic.signed_application_algebraic a))
        (List.replicate b false)
  simp only [List.length_replicate] at h
  rw [FixedMatrixLogPrecision.δ_eq_zpow]
  change operatorNorm (BinaryFixedAlgebraicMatrix.matrixValue (letterData a b) (b+2) -
    indexedMatrix a.matrix) ≤ (Fintype.card (Bits n) : ℝ)^2 * 2 ^ (-(b : ℤ))
  exact h

theorem indexed_word_norm {G : GateLibrary} {n : ℕ} (w : SignedWord G n) :
    operatorNorm (indexedMatrix (evaluateSigned w)) = 1 := by
  rw [operatorNorm_eq]
  change ‖indexEquiv (Bits n) (evaluateSigned w)‖ = 1
  rw [StarAlgEquiv.norm_map]
  exact CStarRing.norm_of_mem_unitary (Unitary.mem_iff.mpr (evaluateSigned_isUnitary w))

theorem indexed_letter_norm {G : GateLibrary} {n : ℕ} (a : SignedApplication G n) :
    operatorNorm (indexedMatrix a.matrix) = 1 := by
  simpa only [evaluateSigned, mul_one, one_mul] using indexed_word_norm [a]

def wordData {G : GateLibrary} {n : ℕ} (b : ℕ) : SignedWord G n → Data (dimension n)
  | [] => identityData (dimension n) (b+2)
  | a :: w => multiplyData (wordData b w) (letterData a b) (b+2)

def errorCoefficient (n : ℕ) : ℝ := (dimension n : ℝ)^2 + 2*(dimension n : ℝ)^3
def errorGrowth (n : ℕ) : ℝ := (dimension n : ℝ)^2+2

/-- Explicit accumulation in the genuine L2 operator norm.  Exponential
growth here costs only linear extra precision in the physical word length. -/
theorem wordData_error {G : GateLibrary} {n : ℕ} (b : ℕ) (w : SignedWord G n) :
    operatorNorm (matrixValue (wordData b w) (b+2)-indexedMatrix (evaluateSigned w)) ≤
      errorCoefficient n * errorGrowth n ^ w.length * δ b := by
  have hd : 0 ≤ (dimension n : ℝ) := Nat.cast_nonneg _
  have hδ : 0 ≤ δ b := by unfold δ; positivity
  have hδone : δ b ≤ 1 := by
    unfold δ
    exact (div_le_one (by positivity)).2 (one_le_pow₀ (by norm_num))
  have hC : 0 ≤ errorCoefficient n := by unfold errorCoefficient; positivity
  have hK : 1 ≤ errorGrowth n := by unfold errorGrowth; nlinarith [sq_nonneg (dimension n : ℝ)]
  induction w with
  | nil =>
    simp only [wordData,matrixValue_identity,evaluateSigned,indexedMatrix,map_one,sub_self,
      operatorNorm_eq,norm_zero,List.length_nil,pow_zero,mul_one]
    exact mul_nonneg hC hδ
  | cons a w ih =>
    let A := matrixValue (wordData b w) (b+2)
    let B := matrixValue (letterData a b) (b+2)
    let U := indexedMatrix (evaluateSigned w)
    let V := indexedMatrix a.matrix
    have he := letterData_error a b
    have hB : operatorNorm B ≤ 1+(dimension n : ℝ)^2 := by
      have ht : operatorNorm B ≤ operatorNorm (B-V)+operatorNorm V := by
        simpa only [operatorNorm_eq,sub_add_cancel] using norm_add_le (B-V) V
      calc
        operatorNorm B ≤ operatorNorm (B-V)+operatorNorm V := ht
        _ ≤ (dimension n : ℝ)^2 * δ b+1 := by
          have hV : operatorNorm V = 1 := indexed_letter_norm a
          rw [hV]
          exact add_le_add he (le_refl 1)
        _ ≤ 1+(dimension n : ℝ)^2 := by nlinarith [mul_le_mul_of_nonneg_left hδone (sq_nonneg (dimension n : ℝ))]
    have hprod : operatorNorm (A*B-U*V) ≤
        operatorNorm (A-U)*(1+(dimension n : ℝ)^2)+(dimension n : ℝ)^2*δ b := by
      have hid : A*B-U*V = (A-U)*B+U*(B-V) := by noncomm_ring
      rw [hid,operatorNorm_eq]
      apply (norm_add_le _ _).trans
      apply add_le_add
      · exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hB (norm_nonneg _))
      · have hh := (norm_mul_le U (B-V)).trans (mul_le_mul_of_nonneg_left he (norm_nonneg U))
        have hU : ‖U‖ = 1 := indexed_word_norm w
        simpa only [hU,one_mul] using hh
    have hr := multiplyData_operator_error (wordData b w) (letterData a b) (b+2)
    have hround : 2*(dimension n : ℝ)^3/(2:ℝ)^(b+2) ≤ 2*(dimension n : ℝ)^3*δ b := by
      unfold δ
      rw [mul_one_div]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_right₀ (by norm_num) (by omega))
    have hpow : 1 ≤ errorGrowth n ^ w.length := one_le_pow₀ hK
    have hrec : operatorNorm (matrixValue (wordData b (a::w)) (b+2)-indexedMatrix (evaluateSigned (a::w))) ≤
        errorCoefficient n*δ b +
          (errorCoefficient n*errorGrowth n^w.length*δ b)*(1+(dimension n:ℝ)^2) := by
      have ht := norm_sub_le_norm_sub_add_norm_sub
        (matrixValue (multiplyData (wordData b w) (letterData a b) (b+2)) (b+2)) (A*B) (U*V)
      change operatorNorm _ ≤ _ at ht
      have htot := ht.trans (add_le_add hr hprod)
      have hi := mul_le_mul_of_nonneg_right ih (show 0 ≤ 1+(dimension n:ℝ)^2 by positivity)
      change operatorNorm (matrixValue (wordData b (a::w)) (b+2)-indexedMatrix (evaluateSigned (a::w))) ≤ _
      have hm : indexedMatrix (evaluateSigned (a::w)) = U*V := map_mul (indexEquiv (Bits n)) _ _
      rw [hm]
      change operatorNorm (matrixValue (multiplyData (wordData b w) (letterData a b) (b+2)) (b+2)-U*V) ≤ _
      change operatorNorm (A-U) * (1+(dimension n:ℝ)^2) ≤ _ at hi
      refine htot.trans ((add_le_add hround (add_le_add hi (le_refl _))).trans (le_of_eq ?_))
      unfold errorCoefficient
      ring
    apply hrec.trans
    simp only [List.length_cons,pow_succ]
    calc
      _ ≤ (errorCoefficient n*errorGrowth n^w.length*δ b) +
          (errorCoefficient n*errorGrowth n^w.length*δ b)*(1+(dimension n:ℝ)^2) := by
        apply add_le_add _ (le_refl _)
        convert (mul_le_mul_of_nonneg_right hpow (mul_nonneg hC hδ)) using 1 <;> ring
      _ = _ := by
        suffices heq : errorGrowth n = 1 + (1+(dimension n:ℝ)^2) by rw [heq]; ring
        unfold errorGrowth
        ring

end
end AdditiveDichotomyRebuild.NativeSignedWordEvaluation
