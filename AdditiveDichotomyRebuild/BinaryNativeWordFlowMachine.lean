import AdditiveDichotomyRebuild.BinaryNativeWordFlowTaylor

namespace AdditiveDichotomyRebuild.BinaryNativeWordFlow
open ComputationalBitModel Computability BinaryFixedComplexMatrix BinaryComplexFixedPrecision
open BinaryBlockDecoderMachine BinarySecondBlockDecoder
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)
open BinaryNaturalDivision (bitPolyTime_const)
noncomputable section
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false

def runningPair {d : ℕ} (B : Data d) (m start : ℕ) (T S : Data d) : ℕ → Data d × Data d
  | 0 => (T,S)
  | k+1 => let prev := runningPair B m start T S k
           let next := divideData (multiplyData prev.1 B m) (start+k+1) m
           (next,prev.2+next)

theorem runningPair_fits {d a b : ℕ} {B T S : Data d}
    (hB : matrixFits b B) (hT : matrixFits a T) (hS : matrixFits a S)
    (m start k : ℕ) :
    matrixFits (a+k*(b+d+4)) (runningPair B m start T S k).1 ∧
      matrixFits (a+k*(b+d+4)) (runningPair B m start T S k).2 := by
  induction k with
  | zero => simpa only [runningPair,Nat.zero_mul,Nat.add_zero] using And.intro hT hS
  | succ k ih =>
    have ht := divideData_fits (multiplyData_fits ih.1 hB m) (start+k+1) m
    have ht' : matrixFits (a+(k+1)*(b+d+4)-1)
        (divideData (multiplyData (runningPair B m start T S k).1 B m) (start+k+1) m) := by
      apply matrixFits_mono _ ht
      have he : a+k*(b+d+4)+b+2+d+1+1 = a+(k+1)*(b+d+4) := by ring
      omega
    have hn : a+k*(b+d+4) ≤ a+(k+1)*(b+d+4)-1 := by
      have he : a+(k+1)*(b+d+4) = a+k*(b+d+4)+(b+d+4) := by ring
      omega
    have hs := matrixFits_add (matrixFits_mono hn ih.2) ht'
    constructor
    · exact matrixFits_mono (by omega) ht'
    · have hp : 1 ≤ a+(k+1)*(b+d+4) := by nlinarith
      simpa only [runningPair,max_self,Nat.sub_add_cancel hp] using hs

theorem runningPair_canonical {d : ℕ} (B : Data d) (m k : ℕ) :
    runningPair B m 0 (identityData d m) (identityData d m) k =
      (termData B m k,taylorData B m (k+1)) := by
  induction k with
  | zero => simp [runningPair,termData,taylorData]
  | succ k ih =>
    simp only [runningPair,ih,Nat.zero_add,termData,taylorData,Finset.sum_range_succ]

def expState (base term sum precision index : Binary) : Binary :=
  logState base (pack term sum) precision index
def expTerm (bits : Binary) : Binary := firstPayload (logAccumulator bits)
def expSum (bits : Binary) : Binary := secondPayload (logAccumulator bits)

theorem bitPolyTime_expTerm : BitPolyTime expTerm := bitPolyTime_firstPayload.comp bitPolyTime_logAccumulator
theorem bitPolyTime_expSum : BitPolyTime expSum := bitPolyTime_secondPayload.comp bitPolyTime_logAccumulator

@[simp] theorem expTerm_state (B T S clock index : Binary) :
    expTerm (expState B T S clock index) = T := by simp [expTerm,expState]
@[simp] theorem expSum_state (B T S clock index : Binary) :
    expSum (expState B T S clock index) = S := by simp [expSum,expState]
@[simp] theorem expBase_state (B T S clock index : Binary) :
    logBase (expState B T S clock index) = B := by simp [expState]
@[simp] theorem expPrecision_state (B T S clock index : Binary) :
    logPrecision (expState B T S clock index) = clock := by simp [expState]
@[simp] theorem expIndex_state (B T S clock index : Binary) :
    logIndex (expState B T S clock index) = index := by simp [expState]

theorem expState_length (B T S clock index : Binary) :
    (expState B T S clock index).length =
      2*B.length+8*T.length+8*S.length+8*clock.length+8*index.length+22 := by
  simp only [expState,logState_length,pack,List.length_append,length_block]
  omega

def nextTermOutput (d : ℕ) (bits : Binary) : Binary :=
  divideOutput d (request (logPrecision bits)
    (multiplyOutput d (request (logPrecision bits) (expTerm bits) (logBase bits)))
    (RationalToDyadic.lengthPayload (logIndex bits++[true])))

theorem bitPolyTime_nextTermOutput (d : ℕ) : BitPolyTime (nextTermOutput d) := by
  have hm := (bitPolyTime_multiplyOutput d).comp
    (bitPolyTime_logPrecision.pair (bitPolyTime_expTerm.pair bitPolyTime_logBase))
  have hi := RationalToDyadic.bitPolyTime_lengthPayload.comp
    (bitPolyTime_logIndex.append (bitPolyTime_const [true]))
  unfold nextTermOutput
  simpa only [request,pack,binaryCodec,Function.comp_def] using
    (bitPolyTime_divideOutput d).comp (bitPolyTime_logPrecision.pair (hm.pair hi))

theorem nextTermOutput_formula (d : ℕ) (bits : Binary) :
    nextTermOutput d bits = (matrixCodec d).put
      (divideData (multiplyData (rawMatrix d (expTerm bits)) (rawMatrix d (logBase bits))
        (logPrecision bits).length) ((logIndex bits).length+1) (logPrecision bits).length) := by
  simp only [nextTermOutput,divideOutput_formula,BinaryFixedComplexMatrix.multiplyOutput_formula,request,clockField,leftField,rightField,
    firstPayload_pack,secondPayload_pack,rawMatrix_put,RationalToDyadic.lengthPayload_formula,
    decode_encodeNat,List.length_append,List.length_cons,List.length_nil,Nat.add_zero]

def expStep (d : ℕ) (bits : Binary) : Binary :=
  expState (logBase bits) (nextTermOutput d bits)
    (addOutput d (pack (expSum bits) (nextTermOutput d bits)))
    (logPrecision bits) (logIndex bits++[true])

theorem bitPolyTime_expStep (d : ℕ) : BitPolyTime (expStep d) := by
  have hn := bitPolyTime_nextTermOutput d
  have ha := (bitPolyTime_addOutput d).comp (bitPolyTime_expSum.pair hn)
  unfold expStep expState logState powerState
  simpa only [pack,binaryCodec,Function.comp_def] using
    bitPolyTime_logBase.pair ((hn.pair ha).pair
      (bitPolyTime_logPrecision.pair (bitPolyTime_logIndex.append (bitPolyTime_const [true]))))

theorem expStep_formula (d : ℕ) (bits : Binary) :
    expStep d bits = expState (logBase bits)
      ((matrixCodec d).put (divideData
        (multiplyData (rawMatrix d (expTerm bits)) (rawMatrix d (logBase bits)) (logPrecision bits).length)
        ((logIndex bits).length+1) (logPrecision bits).length))
      ((matrixCodec d).put (rawMatrix d (expSum bits)+divideData
        (multiplyData (rawMatrix d (expTerm bits)) (rawMatrix d (logBase bits)) (logPrecision bits).length)
        ((logIndex bits).length+1) (logPrecision bits).length))
      (logPrecision bits) (logIndex bits++[true]) := by
  simp only [expStep,nextTermOutput_formula,addOutput_formula,firstPayload_pack,secondPayload_pack,rawMatrix_put]

theorem expStep_on_encoded (d : ℕ) (base clock index : Binary) (T S : Data d) :
    expStep d (expState base ((matrixCodec d).put T) ((matrixCodec d).put S) clock index) =
      expState base
        ((matrixCodec d).put (divideData (multiplyData T (rawMatrix d base) clock.length) (index.length+1) clock.length))
        ((matrixCodec d).put (S+divideData (multiplyData T (rawMatrix d base) clock.length) (index.length+1) clock.length))
        clock (index++[true]) := by
  simp only [expStep_formula,expBase_state,expPrecision_state,expIndex_state,expTerm_state,expSum_state,rawMatrix_put]

theorem expIterate_on_encoded (d k : ℕ) (base clock index : Binary) (T S : Data d) :
    (expStep d)^[k] (expState base ((matrixCodec d).put T) ((matrixCodec d).put S) clock index) =
      expState base
        ((matrixCodec d).put (runningPair (rawMatrix d base) clock.length index.length T S k).1)
        ((matrixCodec d).put (runningPair (rawMatrix d base) clock.length index.length T S k).2)
        clock (index++List.replicate k true) := by
  induction k with
  | zero => simp [runningPair]
  | succ k ih =>
    rw [Function.iterate_succ_apply',ih,expStep_on_encoded]
    simp only [List.length_append,List.length_replicate,runningPair,List.replicate_succ',List.append_assoc]

theorem expIterate_raw_succ (d k : ℕ) (bits : Binary) :
    (expStep d)^[k+1] bits = expState (logBase bits)
      ((matrixCodec d).put (runningPair (rawMatrix d (logBase bits)) (logPrecision bits).length
        (logIndex bits).length (rawMatrix d (expTerm bits)) (rawMatrix d (expSum bits)) (k+1)).1)
      ((matrixCodec d).put (runningPair (rawMatrix d (logBase bits)) (logPrecision bits).length
        (logIndex bits).length (rawMatrix d (expTerm bits)) (rawMatrix d (expSum bits)) (k+1)).2)
      (logPrecision bits) (logIndex bits++List.replicate (k+1) true) := by
  rw [Function.iterate_succ_apply]
  have hn : expStep d bits = expStep d (expState (logBase bits)
      ((matrixCodec d).put (rawMatrix d (expTerm bits)))
      ((matrixCodec d).put (rawMatrix d (expSum bits))) (logPrecision bits) (logIndex bits)) := by
    simp only [expStep_formula,expBase_state,expPrecision_state,expIndex_state,expTerm_state,expSum_state,rawMatrix_put]
  rw [hn,← Function.iterate_succ_apply,expIterate_on_encoded]

def expSize (d : ℕ) : Polynomial ℕ :=
  Polynomial.C (16*(d*d)*(4*(d+12)+12)+100)*(Polynomial.X+1)^2

theorem expIntermediateSize (d : ℕ) : PolynomialIntermediateSize (expStep d) (expSize d) := by
  intro bits count stage hs
  let X := bits.length+count+1
  have hX : 1 ≤ X := by dsimp [X]; omega
  have hL : bits.length ≤ X := by dsimp [X]; omega
  have hstage : stage ≤ X := by dsimp [X]; omega
  have hX2 : X ≤ X^2 := by nlinarith
  have hXsq : 1 ≤ X^2 := by nlinarith
  simp only [expSize,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,
    Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one]
  change ((expStep d)^[stage] bits).length ≤ (16*(d*d)*(4*(d+12)+12)+100)*X^2
  cases stage with
  | zero =>
    simp only [Function.iterate_zero_apply]
    exact hL.trans (hX2.trans (Nat.le_mul_of_pos_left _ (by omega)))
  | succ k =>
    have hb : (logBase bits).length ≤ bits.length := BinaryNaturalPower.firstPayload_length_le bits
    have hc : (logPrecision bits).length ≤ bits.length :=
      (BinaryNaturalPower.firstPayload_length_le _).trans
        ((BinaryNaturalPower.secondPayload_length_le _).trans (BinaryNaturalPower.secondPayload_length_le bits))
    have hi : (logIndex bits).length ≤ bits.length :=
      (BinaryNaturalPower.secondPayload_length_le _).trans
        ((BinaryNaturalPower.secondPayload_length_le _).trans (BinaryNaturalPower.secondPayload_length_le bits))
    have ht : (expTerm bits).length ≤ bits.length :=
      (BinaryNaturalPower.firstPayload_length_le _).trans
        ((BinaryNaturalPower.firstPayload_length_le _).trans (BinaryNaturalPower.secondPayload_length_le bits))
    have hu : (expSum bits).length ≤ bits.length :=
      (BinaryNaturalPower.secondPayload_length_le _).trans
        ((BinaryNaturalPower.firstPayload_length_le _).trans (BinaryNaturalPower.secondPayload_length_le bits))
    have hbf := matrixFits_mono (by omega : 2*(logBase bits).length+3 ≤ 2*bits.length+3) (rawMatrix_fits d (logBase bits))
    have htf := matrixFits_mono (by omega : 2*(expTerm bits).length+3 ≤ 2*bits.length+3) (rawMatrix_fits d (expTerm bits))
    have huf := matrixFits_mono (by omega : 2*(expSum bits).length+3 ≤ 2*bits.length+3) (rawMatrix_fits d (expSum bits))
    have hf := runningPair_fits hbf htf huf (logPrecision bits).length (logIndex bits).length (k+1)
    have hdelta : 2*bits.length+3+d+4 ≤ (d+9)*X := by nlinarith
    have hprod : (k+1)*(2*bits.length+3+d+4) ≤ (d+9)*X^2 := by
      have h := Nat.mul_le_mul hstage hdelta
      nlinarith
    have hbound : 2*bits.length+3+(k+1)*(2*bits.length+3+d+4) ≤ (d+14)*X^2 := by nlinarith
    have hcb : (d*d)*(4*(2*bits.length+3+(k+1)*(2*bits.length+3+d+4))+12) ≤
        (d*d)*(4*(d+12)+12)*X^2 := by
      have hdelta' : 2*bits.length+3+d+4 ≤ (d+9)*X := hdelta
      have hbound' : 2*bits.length+3+(k+1)*(2*bits.length+3+d+4) ≤ (d+12)*X^2 := by
        have hx : 2*bits.length+3 ≤ 3*X := by dsimp [X]; omega
        nlinarith
      have h : 4*(2*bits.length+3+(k+1)*(2*bits.length+3+d+4))+12 ≤ (4*(d+12)+12)*X^2 := by nlinarith
      simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left (d*d) h
    have hterm := (matrixCodec_length_of_fits hf.1).trans hcb
    have hsum := (matrixCodec_length_of_fits hf.2).trans hcb
    rw [expIterate_raw_succ,expState_length]
    simp only [List.length_append,List.length_replicate]
    have hplain : 2*(logBase bits).length+8*(logPrecision bits).length+
        8*((logIndex bits).length+(k+1))+22 ≤ 100*X^2 := by nlinarith
    nlinarith

theorem bitPolyTime_expIteration (d : ℕ) : BitPolyTime (unaryIteration (expStep d)) :=
  (bitPolyTime_expStep d).unaryIteration _ (expIntermediateSize d)

def expInput (d : ℕ) (bits : Binary) : Binary :=
  pack (expState (rightField bits) (identityOutput d (clockField bits))
    (identityOutput d (clockField bits)) (clockField bits) []) (leftField bits)

theorem bitPolyTime_expInput (d : ℕ) : BitPolyTime (expInput d) := by
  have hi := (bitPolyTime_identityOutput d).comp bitPolyTime_clockField
  unfold expInput expState logState powerState
  simpa only [pack,binaryCodec,Function.comp_def] using
    (bitPolyTime_rightField.pair ((hi.pair hi).pair
      (bitPolyTime_clockField.pair (bitPolyTime_const [])))).pair bitPolyTime_leftField

/-- Request: pack precisionClock (pack iterationClock matrixWord). -/
def expOutput (d : ℕ) (bits : Binary) : Binary :=
  expSum (unaryIteration (expStep d) (expInput d bits))

theorem bitPolyTime_expOutput (d : ℕ) : BitPolyTime (expOutput d) := by
  unfold expOutput
  simpa only [Function.comp_def] using bitPolyTime_expSum.comp
    ((bitPolyTime_expIteration d).comp (bitPolyTime_expInput d))

theorem expOutput_formula (d : ℕ) (bits : Binary) :
    expOutput d bits = (matrixCodec d).put
      (taylorData (rawMatrix d (rightField bits)) (clockField bits).length ((leftField bits).length+1)) := by
  simp only [expOutput,expInput,unaryIteration,firstPayload_pack,secondPayload_pack,
    identityOutput_formula,expIterate_on_encoded,expSum_state,List.length_nil,runningPair_canonical]

theorem expOutput_on_encoded {d : ℕ} (B : Data d) (precisionClock countClock : Binary) :
    expOutput d (request precisionClock countClock ((matrixCodec d).put B)) =
      (matrixCodec d).put (taylorData B precisionClock.length (countClock.length+1)) := by
  simp only [expOutput_formula,request,clockField,leftField,rightField,firstPayload_pack,secondPayload_pack,rawMatrix_put]

end
end AdditiveDichotomyRebuild.BinaryNativeWordFlow
