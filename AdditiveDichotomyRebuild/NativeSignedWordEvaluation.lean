import AdditiveDichotomyRebuild.NativeSignedWordEvaluationIteration
import AdditiveDichotomyRebuild.BinaryProductStateSizeClock

/-! The numerical evaluator of a varying original signed word. Physical
accuracy and word length determine the precision and loop count. The
output carries the full fixed point exponent and the canonical matrix. -/
namespace AdditiveDichotomyRebuild.NativeSignedWordEvaluation

open GateSemantics ComputationalBitModel PositiveWordSubstitution PositiveNativeWordCodec
open BinaryFixedComplexMatrix BinaryFiniteAlgebraicMatrixLog NativeLocalMatrixLog
open BinaryBlockDecoderMachine BinarySecondBlockDecoder BinaryFramedListFold
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)
open BinaryNaturalDivision (bitPolyTime_const)
open BinaryProductStateSize (repeatFixed bitPolyTime_repeatFixed repeatFixed_length)
open FixedMatrixLogPrecision (δ coefficientExponent)
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

def request (accuracy signedWordBits : Binary) : Binary := pack accuracy signedWordBits

def precisionShift (n : ℕ) : ℕ := coefficientExponent (dimension n)+2

def baseClock (n : ℕ) (bits : Binary) : Binary :=
  firstPayload bits ++ repeatFixed (precisionShift n) (secondPayload bits) ++
    List.replicate (precisionShift n) false

theorem baseClock_length (n : ℕ) (bits : Binary) :
    (baseClock n bits).length =
      (firstPayload bits).length + precisionShift n * ((secondPayload bits).length+1) := by
  simp only [baseClock,List.length_append,repeatFixed_length,List.length_replicate,Nat.mul_add,Nat.mul_one]
  omega

def wordEvaluationClock (n : ℕ) (bits : Binary) : Binary := withOffset (baseClock n bits)

theorem wordEvaluationClock_length (n : ℕ) (bits : Binary) :
    (wordEvaluationClock n bits).length = (baseClock n bits).length+2 := by
  simp [wordEvaluationClock,withOffset]

def reversedStream (bits : Binary) : Binary := afterFirstBlock (reverseWordOutput (secondPayload bits))

def evaluationInput (n : ℕ) (bits : Binary) : Binary :=
  pack (evaluationState (baseClock n bits)
    (identityOutput (dimension n) (wordEvaluationClock n bits)) (reversedStream bits)) (reversedStream bits)

def wordEvaluationMatrix (G : GateLibrary) (n : ℕ) (bits : Binary) : Binary :=
  stateMatrix (unaryIteration (wordStep G n) (evaluationInput n bits))

def wordEvaluationProgram (G : GateLibrary) (n : ℕ) (bits : Binary) : Binary :=
  pack (wordEvaluationClock n bits) (wordEvaluationMatrix G n bits)

theorem bitPolyTime_baseClock (n : ℕ) : BitPolyTime (baseClock n) := by
  unfold baseClock
  simpa only [Function.comp_def,List.append_assoc] using
    bitPolyTime_firstPayload.append
      (((bitPolyTime_repeatFixed (precisionShift n)).comp bitPolyTime_secondPayload).append
        (bitPolyTime_const (List.replicate (precisionShift n) false)))

theorem bitPolyTime_wordEvaluationClock (n : ℕ) : BitPolyTime (wordEvaluationClock n) :=
  bitPolyTime_withOffset.comp (bitPolyTime_baseClock n)

theorem bitPolyTime_reversedStream : BitPolyTime reversedStream :=
  bitPolyTime_afterFirstBlock.comp (bitPolyTime_reverseWordOutput.comp bitPolyTime_secondPayload)

theorem bitPolyTime_evaluationInput (n : ℕ) : BitPolyTime (evaluationInput n) :=
  (((bitPolyTime_baseClock n).pair ((bitPolyTime_identityOutput _).comp
    (bitPolyTime_wordEvaluationClock n))).pair bitPolyTime_reversedStream).pair bitPolyTime_reversedStream

theorem bitPolyTime_wordEvaluationMatrix (G : GateLibrary) (n : ℕ) :
    BitPolyTime (wordEvaluationMatrix G n) :=
  bitPolyTime_stateMatrix.comp ((bitPolyTime_wordIteration G n).comp (bitPolyTime_evaluationInput n))

theorem bitPolyTime_wordEvaluationProgram (G : GateLibrary) (n : ℕ) :
    BitPolyTime (wordEvaluationProgram G n) :=
  (bitPolyTime_wordEvaluationClock n).pair (bitPolyTime_wordEvaluationMatrix G n)

theorem wordStep_canonical_matrix (G : GateLibrary) (n : ℕ) (bits : Binary)
    (h : ∃ A : Data (dimension n), stateMatrix bits = (matrixCodec (dimension n)).put A) :
    ∃ A : Data (dimension n), stateMatrix (wordStep G n bits) = (matrixCodec (dimension n)).put A := by
  by_cases hs : stateRest bits = []
  · simpa only [wordStep,ite_eq_left hs] using h
  · rw [wordStep_matrix G n bits hs,stateMatrix_state]
    exact ⟨_,rfl⟩

theorem wordEvaluationMatrix_canonical (G : GateLibrary) (n : ℕ) (bits : Binary) :
    ∃ A : Data (dimension n), wordEvaluationMatrix G n bits = (matrixCodec (dimension n)).put A := by
  simp only [wordEvaluationMatrix,unaryIteration,evaluationInput,firstPayload_pack,secondPayload_pack]
  generalize (reversedStream bits).length = k
  induction k with
  | zero =>
    simp only [Function.iterate_zero_apply,stateMatrix_state,identityOutput_formula]
    exact ⟨_,rfl⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact wordStep_canonical_matrix G n _ ih

theorem wordStep_nil (G : GateLibrary) (n : ℕ) (clock A : Binary) :
    wordStep G n (evaluationState clock A []) = evaluationState clock A [] := by
  simp [wordStep]

theorem wordStep_cons {G : GateLibrary} {n : ℕ} (clock : Binary)
    (A : Data (dimension n)) (a : SignedApplication G n) (w : SignedWord G n) :
    wordStep G n (evaluationState clock ((matrixCodec (dimension n)).put A)
      (stream ((a::w).map signedApplicationPayload))) =
      evaluationState clock ((matrixCodec (dimension n)).put
        (multiplyData A (letterData a clock.length) (clock.length+2)))
        (stream (w.map signedApplicationPayload)) := by
  have hs : stateRest (evaluationState clock ((matrixCodec (dimension n)).put A)
      (stream ((a::w).map signedApplicationPayload))) ≠ [] := by
    rw [stateRest_state,List.map_cons,stream_cons]
    intro h
    have hlen := congrArg List.length h
    simp only [List.length_append,length_block,List.length_nil] at hlen
    omega
  rw [wordStep_matrix G n _ hs]
  simp only [stepClock,withOffset,letterInput,stateClock_state,stateMatrix_state,stateRest_state,
    List.map_cons,stream_cons,firstPayload_block_append,afterFirstBlock_block_append,
    letterProgram_encoded,rawMatrix_put,List.length_append,List.length_cons,List.length_nil]

def evaluateLetters {G : GateLibrary} {n : ℕ} (b : ℕ)
    (w : SignedWord G n) (A : Data (dimension n)) : Data (dimension n) :=
  w.foldl (fun B a => multiplyData B (letterData a b) (b+2)) A

theorem wordIteration_encoded {G : GateLibrary} {n : ℕ} (clock : Binary)
    (w : SignedWord G n) (A : Data (dimension n)) (k : ℕ) (hk : w.length ≤ k) :
    (wordStep G n)^[k] (evaluationState clock ((matrixCodec (dimension n)).put A)
      (stream (w.map signedApplicationPayload))) =
      evaluationState clock ((matrixCodec (dimension n)).put (evaluateLetters clock.length w A)) [] := by
  induction w generalizing A k with
  | nil =>
    simp only [List.map_nil,stream_nil,evaluateLetters,List.foldl_nil]
    induction k with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply',ih (Nat.zero_le _),wordStep_nil]
  | cons a w ih =>
    cases k with
    | zero => simp at hk
    | succ j =>
      rw [Function.iterate_succ_apply,wordStep_cons,
        ih _ j (by simpa only [List.length_cons,Nat.succ_le_succ_iff] using hk)]
      rfl

theorem evaluateLetters_reverse {G : GateLibrary} {n : ℕ} (b : ℕ) (w : SignedWord G n) :
    evaluateLetters b w.reverse (identityData (dimension n) (b+2)) = wordData b w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [evaluateLetters,List.reverse_cons,List.foldl_append,List.foldl_cons,
      List.foldl_nil,wordData] at ih ⊢
    rw [ih]

theorem reversedStream_encoded {G : GateLibrary} {n : ℕ} (accuracy : Binary)
    (w : SignedWord G n) :
    reversedStream (request accuracy (encodeSignedWord w)) =
      stream (w.reverse.map signedApplicationPayload) := by
  rw [reversedStream,request,secondPayload_pack,reverseWordOutput_signed_encoded,encodeSignedWord_eq]
  simp only [natCodec,afterFirstBlock_block_append]

theorem wordEvaluationMatrix_encoded {G : GateLibrary} {n : ℕ} (accuracy : Binary)
    (w : SignedWord G n) :
    wordEvaluationMatrix G n (request accuracy (encodeSignedWord w)) =
      (matrixCodec (dimension n)).put (wordData (baseClock n (request accuracy (encodeSignedWord w))).length w) := by
  simp only [wordEvaluationMatrix,unaryIteration,evaluationInput,firstPayload_pack,secondPayload_pack,
    wordEvaluationClock_length,identityOutput_formula,reversedStream_encoded]
  rw [wordIteration_encoded _ _ _ _
    (by simpa only [List.length_map] using length_le_stream_length (w.reverse.map signedApplicationPayload)),
    stateMatrix_state,evaluateLetters_reverse]

theorem errorCoefficient_le_two_pow (n : ℕ) : errorCoefficient n ≤ (2:ℝ)^precisionShift n := by
  have hc := FixedMatrixLogPrecision.coefficient_le_two_pow (dimension n)
  have hs : errorCoefficient n ≤ FixedMatrixLogPrecision.C (dimension n) := by
    unfold errorCoefficient FixedMatrixLogPrecision.C
    nlinarith [sq_nonneg (dimension n : ℝ)]
  exact hs.trans (hc.trans (pow_le_pow_right₀ (by norm_num) (by unfold precisionShift; omega)))

theorem errorGrowth_le_two_pow (n : ℕ) : errorGrowth n ≤ (2:ℝ)^precisionShift n := by
  have hc := (FixedMatrixLogPrecision.d_sq_le_C (dimension n)).trans
    (FixedMatrixLogPrecision.coefficient_le_two_pow (dimension n))
  have h1 : (1:ℝ) ≤ 2^coefficientExponent (dimension n) := one_le_pow₀ (by norm_num)
  unfold errorGrowth precisionShift
  rw [pow_add,show (2:ℝ)^2 = 4 by norm_num]
  linarith only [hc,h1]

theorem evaluation_precision {G : GateLibrary} {n : ℕ} (accuracy : Binary)
    (w : SignedWord G n) :
    errorCoefficient n * errorGrowth n ^ w.length *
      δ (baseClock n (request accuracy (encodeSignedWord w))).length ≤ δ accuracy.length := by
  let s := precisionShift n
  let b := (baseClock n (request accuracy (encodeSignedWord w))).length
  have hb : b = accuracy.length+s*((encodeSignedWord w).length+1) := by
    simp only [b,s,baseClock_length,request,firstPayload_pack,secondPayload_pack]
  have hlen := signedWord_length_le_encoding_length w
  have hp := pow_le_pow_left₀ (show 0 ≤ errorGrowth n by unfold errorGrowth; positivity)
    (errorGrowth_le_two_pow n) w.length
  have hbound : errorCoefficient n * errorGrowth n ^ w.length ≤
      (2:ℝ)^(s*((encodeSignedWord w).length+1)) := by
    calc
      _ ≤ (2:ℝ)^s * ((2:ℝ)^s)^w.length :=
        mul_le_mul (errorCoefficient_le_two_pow n) hp
          (by unfold errorGrowth; positivity) (by positivity)
      _ = (2:ℝ)^(s*(w.length+1)) := by rw [Nat.mul_add,Nat.mul_one,pow_add,pow_mul,mul_comm]
      _ ≤ _ := pow_le_pow_right₀ (by norm_num)
        (Nat.mul_le_mul_left s (Nat.succ_le_succ hlen))
  change errorCoefficient n * errorGrowth n ^ w.length * δ b ≤ δ accuracy.length
  simp only [hb,δ,pow_add]
  have hPos : 0 < (2:ℝ)^accuracy.length * (2:ℝ)^(s*((encodeSignedWord w).length+1)) := by positivity
  rw [mul_one_div,div_le_iff₀ hPos]
  rw [← mul_assoc,one_div_mul_cancel (by positivity : (2:ℝ)^accuracy.length ≠ 0),one_mul]
  exact hbound

/-- The actual rounded result approximates the literal matrix of the
input native word, at original qubit indices and with the requested
accuracy. No bounds on the length of the supplied native word are needed. -/
theorem wordEvaluation_correct {G : GateLibrary} {n : ℕ} (accuracy : Binary)
    (w : SignedWord G n) :
    let bits := request accuracy (encodeSignedWord w)
    ∃ A : Data (dimension n),
      wordEvaluationMatrix G n bits = (matrixCodec (dimension n)).put A ∧
      operatorNorm (unindexedValue (Bits n) A (wordEvaluationClock n bits).length -
        evaluateSigned w) ≤ δ accuracy.length := by
  let bits := request accuracy (encodeSignedWord w)
  let b := (baseClock n bits).length
  refine ⟨wordData b w,wordEvaluationMatrix_encoded accuracy w,?_⟩
  rw [wordEvaluationClock_length]
  have h := (wordData_error b w).trans (evaluation_precision accuracy w)
  have hnorm := StarAlgEquiv.norm_map (indexEquiv (Bits n))
    (unindexedValue (Bits n) (wordData b w) (b+2)-evaluateSigned w)
  rw [map_sub,indexEquiv_unindexedValue] at hnorm
  rw [operatorNorm_eq,←hnorm]
  exact h

end
end AdditiveDichotomyRebuild.NativeSignedWordEvaluation
