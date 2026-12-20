import AdditiveDichotomyRebuild.NativeSignedWordEvaluationData

/-! The rounded evaluator parses physical letter blocks in reverse
chronological order. Its clock is fixed throughout the loop. Each product
adds only the bit bound of one placed gate and a fixed size overhead. -/
namespace AdditiveDichotomyRebuild.NativeSignedWordEvaluation

open GateSemantics ComputationalBitModel PositiveWordSubstitution PositiveNativeWordCodec
open BinaryFixedComplexMatrix BinaryBlockDecoderMachine BinarySecondBlockDecoder
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)
open BinaryFramedListFold BitMachineComposition
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

def evaluationState (clock matrix rest : Binary) : Binary := pack (pack clock matrix) rest
def stateClock (bits : Binary) : Binary := firstPayload (firstPayload bits)
def stateMatrix (bits : Binary) : Binary := secondPayload (firstPayload bits)
def stateRest (bits : Binary) : Binary := secondPayload bits

@[simp] theorem stateClock_state (c a s : Binary) : stateClock (evaluationState c a s) = c := by
  simp [stateClock,evaluationState]
@[simp] theorem stateMatrix_state (c a s : Binary) : stateMatrix (evaluationState c a s) = a := by
  simp [stateMatrix,evaluationState]
@[simp] theorem stateRest_state (c a s : Binary) : stateRest (evaluationState c a s) = s := by
  simp [stateRest,evaluationState]

theorem evaluationState_length (c a s : Binary) :
    (evaluationState c a s).length = 4*c.length+4*a.length+2*s.length+6 := by
  simp only [evaluationState, pack, List.length_append, length_block]
  omega

def letterInput (bits : Binary) : Binary := pack (firstPayload (stateRest bits)) (stateClock bits)
def withOffset (clock : Binary) : Binary := clock ++ [false,false]
def stepClock (bits : Binary) : Binary := withOffset (stateClock bits)

def multiplicationInput (G : GateLibrary) (n : ℕ) (bits : Binary) : Binary :=
  BinaryFixedComplexMatrix.request (stepClock bits) (stateMatrix bits)
    (letterProgram G n (letterInput bits))

def wordStep (G : GateLibrary) (n : ℕ) (bits : Binary) : Binary :=
  if stateRest bits = [] then bits
  else evaluationState (stateClock bits)
    (multiplyOutput (dimension n) (multiplicationInput G n bits))
    (afterFirstBlock (stateRest bits))

theorem bitPolyTime_stateClock : BitPolyTime stateClock :=
  bitPolyTime_firstPayload.comp bitPolyTime_firstPayload
theorem bitPolyTime_stateMatrix : BitPolyTime stateMatrix :=
  bitPolyTime_secondPayload.comp bitPolyTime_firstPayload
theorem bitPolyTime_stateRest : BitPolyTime stateRest := bitPolyTime_secondPayload
theorem bitPolyTime_letterInput : BitPolyTime letterInput :=
  (bitPolyTime_firstPayload.comp bitPolyTime_stateRest).pair bitPolyTime_stateClock
theorem bitPolyTime_withOffset : BitPolyTime withOffset :=
  bitPolyTime_id.append (BinaryNaturalDivision.bitPolyTime_const _)
theorem bitPolyTime_stepClock : BitPolyTime stepClock := bitPolyTime_withOffset.comp bitPolyTime_stateClock

theorem bitPolyTime_multiplicationInput (G : GateLibrary) (n : ℕ) :
    BitPolyTime (multiplicationInput G n) :=
  bitPolyTime_stepClock.pair (bitPolyTime_stateMatrix.pair
    ((bitPolyTime_letterProgram G n).comp bitPolyTime_letterInput))

theorem bitPolyTime_wordStep (G : GateLibrary) (n : ℕ) : BitPolyTime (wordStep G n) := by
  have htest := BinaryConditionalMachine.bitPolyTime_eq_nil.comp bitPolyTime_stateRest
  have hup := (bitPolyTime_multiplyOutput (dimension n)).comp (bitPolyTime_multiplicationInput G n)
  exact htest.ite bitPolyTime_id
    ((bitPolyTime_stateClock.pair hup).pair (bitPolyTime_afterFirstBlock.comp bitPolyTime_stateRest))

theorem step_stateClock (G : GateLibrary) (n : ℕ) (bits : Binary) :
    stateClock (wordStep G n bits) = stateClock bits := by
  simp only [wordStep]
  split <;> simp
theorem step_stateRest_le (G : GateLibrary) (n : ℕ) (bits : Binary) :
    (stateRest (wordStep G n bits)).length ≤ (stateRest bits).length := by
  simp only [wordStep]
  split
  · exact le_rfl
  · simpa only [stateRest_state] using BinaryNaturalPower.afterFirstBlock_length_le (stateRest bits)

theorem wordStep_matrix (G : GateLibrary) (n : ℕ) (bits : Binary)
    (h : stateRest bits ≠ []) :
    wordStep G n bits = evaluationState (stateClock bits) ((matrixCodec (dimension n)).put
      (multiplyData (rawMatrix (dimension n) (stateMatrix bits))
        (rawMatrix (dimension n) (letterProgram G n (letterInput bits))) (stepClock bits).length))
      (afterFirstBlock (stateRest bits)) := by
  simp only [wordStep,ite_eq_right h,multiplicationInput,multiplyOutput_formula,
    BinaryFixedComplexMatrix.request,clockField,leftField,rightField,firstPayload_pack,
    secondPayload_pack]

def gateIncrement (p : Polynomial ℕ) (n : ℕ) : Polynomial ℕ :=
  2 * p.comp (4 * Polynomial.X + 2) + Polynomial.C (5 + dimension n)

theorem gateIncrement_eval (p : Polynomial ℕ) (n L : ℕ) :
    (gateIncrement p n).eval L = 2*p.eval (4*L+2)+5+dimension n := by
  simp only [gateIncrement, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_comp,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_ofNat]
  omega

theorem letterInput_length_le (bits : Binary) (L : ℕ)
    (hc : (stateClock bits).length ≤ L) (hs : (stateRest bits).length ≤ L) :
    (letterInput bits).length ≤ 4*L+2 := by
  have hl := (BinaryNaturalPower.firstPayload_length_le (stateRest bits)).trans hs
  simp only [letterInput,pack,List.length_append,length_block]
  omega

theorem step_matrix_fits {G : GateLibrary} {n : ℕ} {p : Polynomial ℕ}
    (hp : ∀ b, (letterProgram G n b).length ≤ p.eval b.length)
    (bits : Binary) (L a : ℕ) (hc : (stateClock bits).length ≤ L)
    (hs : (stateRest bits).length ≤ L)
    (ha : matrixFits a (rawMatrix (dimension n) (stateMatrix bits))) :
    matrixFits (a+(gateIncrement p n).eval L) (rawMatrix (dimension n) (stateMatrix (wordStep G n bits))) := by
  by_cases h : stateRest bits = []
  · rw [wordStep,ite_eq_left h]
    exact matrixFits_mono (Nat.le_add_right _ _) ha
  rw [wordStep_matrix G n bits h, stateMatrix_state, rawMatrix_put, gateIncrement_eval]
  have hb := rawMatrix_fits (dimension n) (letterProgram G n (letterInput bits))
  have hlen : (letterProgram G n (letterInput bits)).length ≤ p.eval (4*L+2) :=
    (hp (letterInput bits)).trans (natPolynomial_eval_mono p (letterInput_length_le bits L hc hs))
  have hb' : matrixFits (2*p.eval (4*L+2)+3)
      (rawMatrix (dimension n) (letterProgram G n (letterInput bits))) :=
    matrixFits_mono (by omega) hb
  exact matrixFits_mono (by omega) (multiplyData_fits ha hb' (stepClock bits).length)

theorem stateClock_length_le (bits : Binary) : (stateClock bits).length ≤ bits.length :=
  (BinaryNaturalPower.firstPayload_length_le _).trans (BinaryNaturalPower.firstPayload_length_le _)
theorem stateMatrix_length_le (bits : Binary) : (stateMatrix bits).length ≤ bits.length :=
  (BinaryNaturalPower.secondPayload_length_le _).trans (BinaryNaturalPower.firstPayload_length_le _)

theorem wordStepIterate_bounds {G : GateLibrary} {n : ℕ} {p : Polynomial ℕ}
    (hp : ∀ b, (letterProgram G n b).length ≤ p.eval b.length)
    (bits : Binary) (L stage : ℕ) (hL : bits.length ≤ L) :
    let st := (wordStep G n)^[stage] bits
    (stateClock st).length ≤ L ∧ (stateRest st).length ≤ L ∧
    matrixFits (2*L+3+stage*(gateIncrement p n).eval L)
      (rawMatrix (dimension n) (stateMatrix st)) := by
  induction stage with
  | zero =>
    simp only [Function.iterate_zero_apply, Nat.zero_mul, Nat.add_zero]
    exact ⟨(stateClock_length_le _).trans hL,
      (BinaryNaturalPower.secondPayload_length_le _).trans hL,
      matrixFits_mono (by have hh := stateMatrix_length_le bits; omega) (rawMatrix_fits _ _)⟩
  | succ j ih =>
    simp only [Function.iterate_succ_apply'] at *
    have hf := step_matrix_fits hp _ L _ ih.1 ih.2.1 ih.2.2
    have he : 2*L+3+j*(gateIncrement p n).eval L+(gateIncrement p n).eval L =
        2*L+3+(j+1)*(gateIncrement p n).eval L := by ring
    rw [he] at hf
    exact ⟨by rw [step_stateClock]; exact ih.1, (step_stateRest_le _ _ _).trans ih.2.1,hf⟩

def wordFitSize (p : Polynomial ℕ) (n : ℕ) : Polynomial ℕ :=
  2 * Polynomial.X + 3 + Polynomial.X * gateIncrement p n

def wordLoopSize (p : Polynomial ℕ) (n : ℕ) : Polynomial ℕ :=
  6 * Polynomial.X + 6 + Polynomial.C (4*(dimension n*dimension n)) * (4*wordFitSize p n+12)

theorem wordIntermediateSize {G : GateLibrary} {n : ℕ} {p : Polynomial ℕ}
    (hp : ∀ b, (letterProgram G n b).length ≤ p.eval b.length) :
    PolynomialIntermediateSize (wordStep G n) (wordLoopSize p n) := by
  intro bits count stage hstage
  let L := bits.length+count
  let d := dimension n
  have hL : bits.length ≤ L := by unfold L; omega
  have hSL : stage ≤ L := by unfold L; omega
  have hsize (j : ℕ) (hj : j ≤ L) :
      ((wordStep G n)^[j] bits).length ≤ 6*L+6+4*(d*d)*(4*(2*L+3+L*(gateIncrement p n).eval L)+12) := by
    induction j with
    | zero => simpa only [Function.iterate_zero_apply] using hL.trans (by omega)
    | succ j ih =>
      let st := (wordStep G n)^[j] bits
      have he : (wordStep G n)^[j+1] bits = wordStep G n st := Function.iterate_succ_apply' _ _ _
      rw [he]
      by_cases hs : stateRest st = []
      · rw [wordStep,ite_eq_left hs]
        exact ih (by omega)
      · rw [wordStep_matrix G n st hs,evaluationState_length]
        obtain ⟨hc,hr,hf⟩ := wordStepIterate_bounds hp bits L j hL
        have hout := step_matrix_fits hp st L _ hc hr hf
        rw [wordStep_matrix G n st hs,stateMatrix_state,rawMatrix_put] at hout
        have hlen := matrixCodec_length_of_fits hout
        have hnext : (j+1)*(gateIncrement p n).eval L ≤ L*(gateIncrement p n).eval L :=
          Nat.mul_le_mul_right _ hj
        have hscaled : 4*(2*L+3+j*(gateIncrement p n).eval L+(gateIncrement p n).eval L)+12 ≤
            4*(2*L+3+L*(gateIncrement p n).eval L)+12 := by
          rw [Nat.add_mul] at hnext
          omega
        have hmat := Nat.mul_le_mul_left (d*d) hscaled
        have hplain := (BinaryNaturalPower.afterFirstBlock_length_le (stateRest st)).trans hr
        change (stateClock st).length ≤ L at hc
        dsimp only [d] at hmat ⊢
        have hmatrix := hlen.trans hmat
        calc
          _ ≤ 4*L + 4*(dimension n*dimension n)*(4*(2*L+3+L*(gateIncrement p n).eval L)+12) + 2*L + 6 := by
            rw [Nat.mul_assoc 4]
            omega
          _ = _ := by omega
  simpa only [wordLoopSize,wordFitSize,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
    Polynomial.eval_X,Polynomial.eval_ofNat,L,d] using hsize stage hSL

theorem bitPolyTime_wordIteration (G : GateLibrary) (n : ℕ) :
    BitPolyTime (unaryIteration (wordStep G n)) := by
  obtain ⟨p,hp⟩ := (bitPolyTime_letterProgram G n).output_length_bound
  exact (bitPolyTime_wordStep G n).unaryIteration (wordLoopSize p n) (wordIntermediateSize hp)

end
end AdditiveDichotomyRebuild.NativeSignedWordEvaluation
