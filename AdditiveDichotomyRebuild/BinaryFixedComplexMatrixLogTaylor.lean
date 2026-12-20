import AdditiveDichotomyRebuild.BinaryFixedComplexMatrixPowers
import AdditiveDichotomyRebuild.NativeFixedMatrixLogTaylorError

/-! The finite logarithm polynomial as a physical-clock bit machine. Each
term recomputes a rounded matrix power, divides by its actual unary index,
and chooses the exact alternating sign by finite remainder computation. -/
namespace AdditiveDichotomyRebuild.BinaryFixedComplexMatrix
open ComputationalBitModel Computability BinaryComplexFixedPrecision
open BinaryComplexFixedPrecisionIteration BinaryIntegerArithmetic
open BinaryBlockDecoderMachine BinarySecondBlockDecoder
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)
open BinaryNaturalDivision (bitPolyTime_const)
open AdditiveDichotomyReconstruction.AlgebraicBisectionBits
open BinaryAlgebraicBisection BinaryAlgebraicComplexFixedPrecision
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false

def indexParityPayload (clock : Binary) : Binary :=
  secondPayload (BinaryNaturalDivision.divisionBlocks
    (pack (RationalToDyadic.lengthPayload clock) (encodeNat 2)))

theorem bitPolyTime_indexParityPayload : BitPolyTime indexParityPayload := by
  unfold indexParityPayload
  simpa only [pack,binaryCodec,Function.comp_def] using bitPolyTime_secondPayload.comp
    (BinaryNaturalDivision.bitPolyTime_divisionBlocks.comp
      (RationalToDyadic.bitPolyTime_lengthPayload.pair (bitPolyTime_const (encodeNat 2))))

theorem indexParityPayload_formula (clock : Binary) :
    indexParityPayload clock = encodeNat (clock.length%2) := by
  rw [indexParityPayload,RationalToDyadic.lengthPayload_formula]
  change secondPayload (BinaryNaturalDivision.divisionBlocks
    (natCodec.put clock.length ++ natCodec.put 2)) = _
  rw [BinaryNaturalDivision.divisionBlocks_on_encoded_pair _ 2 (by decide)]
  exact secondPayload_pack _ _

def dividedLogPowerOutput (d : ℕ) (bits : Binary) : Binary :=
  divideOutput d (request (clockField bits) (powersOutput d bits)
    (RationalToDyadic.lengthPayload (rightField bits)))

theorem bitPolyTime_dividedLogPowerOutput (d : ℕ) : BitPolyTime (dividedLogPowerOutput d) := by
  unfold dividedLogPowerOutput
  simpa only [request,pack,binaryCodec,Function.comp_def] using (bitPolyTime_divideOutput d).comp
    (bitPolyTime_clockField.pair ((bitPolyTime_powersOutput d).pair
      (RationalToDyadic.bitPolyTime_lengthPayload.comp bitPolyTime_rightField)))

theorem dividedLogPowerOutput_formula (d : ℕ) (bits : Binary) :
    dividedLogPowerOutput d bits = (matrixCodec d).put
      (divideData (powerData (rawMatrix d (leftField bits)) (clockField bits).length
        (rightField bits).length) (rightField bits).length (clockField bits).length) := by
  simp only [dividedLogPowerOutput,divideOutput_formula,request,clockField,leftField,rightField,
    firstPayload_pack,secondPayload_pack,powersOutput_formula,rawMatrix_put,
    RationalToDyadic.lengthPayload_formula,decode_encodeNat]

def logTermOutput (d : ℕ) (bits : Binary) : Binary :=
  if decodeNat (indexParityPayload (rightField bits))=0
  then negateOutput d (dividedLogPowerOutput d bits) else dividedLogPowerOutput d bits

theorem bitPolyTime_logTermOutput (d : ℕ) : BitPolyTime (logTermOutput d) := by
  have ht : BitPolyTime (fun bits => [decide
      (decodeNat (indexParityPayload (rightField bits))=0)]) := by
    simpa only [Function.comp_def] using
      (BinaryConditionalMachine.bitPolyTime_natPayloadEq_fixed 0).comp
        (bitPolyTime_indexParityPayload.comp bitPolyTime_rightField)
  have hn : BitPolyTime (fun bits => negateOutput d (dividedLogPowerOutput d bits)) :=
    (bitPolyTime_negateOutput d).comp (bitPolyTime_dividedLogPowerOutput d)
  exact ht.ite hn (bitPolyTime_dividedLogPowerOutput d)

theorem logTermData_sign {d : ℕ} (B : Data d) (m j : ℕ) :
    logTermData B m j = if j%2=0 then -divideData (powerData B m j) j m
      else divideData (powerData B m j) j m := by
  simp only [logTermData,neg_one_pow_eq_ite,Nat.even_add_one,Nat.even_iff]
  split_ifs <;> simp_all

theorem logTermOutput_formula (d : ℕ) (bits : Binary) :
    logTermOutput d bits = (matrixCodec d).put
      (logTermData (rawMatrix d (leftField bits)) (clockField bits).length (rightField bits).length) := by
  simp only [logTermOutput,indexParityPayload_formula,decode_encodeNat,
    dividedLogPowerOutput_formula,logTermData_sign]
  split_ifs <;> simp only [negateOutput_formula,rawMatrix_put]

def logState (base accumulator precision index : Binary) : Binary :=
  powerState base accumulator (pack precision index)
def logBase : Binary → Binary := powerBase
def logAccumulator : Binary → Binary := powerAccumulator
def logPrecision (bits : Binary) : Binary := firstPayload (powerClock bits)
def logIndex (bits : Binary) : Binary := secondPayload (powerClock bits)

theorem bitPolyTime_logBase : BitPolyTime logBase := bitPolyTime_powerBase
theorem bitPolyTime_logAccumulator : BitPolyTime logAccumulator := bitPolyTime_powerAccumulator
theorem bitPolyTime_logPrecision : BitPolyTime logPrecision := bitPolyTime_firstPayload.comp bitPolyTime_powerClock
theorem bitPolyTime_logIndex : BitPolyTime logIndex := bitPolyTime_secondPayload.comp bitPolyTime_powerClock

@[simp] theorem logBase_state (B A clock index : Binary) : logBase (logState B A clock index)=B := by
  simp [logBase,logState]
@[simp] theorem logAccumulator_state (B A clock index : Binary) : logAccumulator (logState B A clock index)=A := by
  simp [logAccumulator,logState]
@[simp] theorem logPrecision_state (B A clock index : Binary) : logPrecision (logState B A clock index)=clock := by
  simp [logPrecision,logState]
@[simp] theorem logIndex_state (B A clock index : Binary) : logIndex (logState B A clock index)=index := by
  simp [logIndex,logState]

theorem logState_length (B A clock index : Binary) :
    (logState B A clock index).length = 2*B.length+4*A.length+8*clock.length+8*index.length+14 := by
  simp only [logState,powerState_length,pack,List.length_append,length_block]
  omega

def logStep (d : ℕ) (bits : Binary) : Binary :=
  logState (logBase bits)
    (addOutput d (pack (logAccumulator bits)
      (logTermOutput d (request (logPrecision bits) (logBase bits) (logIndex bits)))))
    (logPrecision bits) (logIndex bits ++ [true])

theorem bitPolyTime_logStep (d : ℕ) : BitPolyTime (logStep d) := by
  have hr : BitPolyTime (fun bits => request (logPrecision bits) (logBase bits) (logIndex bits)) := by
    simpa only [request,pack,binaryCodec] using
      bitPolyTime_logPrecision.pair (bitPolyTime_logBase.pair bitPolyTime_logIndex)
  have ht := (bitPolyTime_logTermOutput d).comp hr
  have ha := (bitPolyTime_addOutput d).comp (bitPolyTime_logAccumulator.pair ht)
  have hi := bitPolyTime_logIndex.append (bitPolyTime_const [true])
  unfold logStep logState powerState
  simpa only [pack,binaryCodec,Function.comp_def] using
    bitPolyTime_logBase.pair (ha.pair (bitPolyTime_logPrecision.pair hi))

theorem logStep_formula (d : ℕ) (bits : Binary) :
    logStep d bits = logState (logBase bits)
      ((matrixCodec d).put (rawMatrix d (logAccumulator bits)+
        logTermData (rawMatrix d (logBase bits)) (logPrecision bits).length (logIndex bits).length))
      (logPrecision bits) (logIndex bits ++ [true]) := by
  simp only [logStep,addOutput_formula,firstPayload_pack,secondPayload_pack,
    logTermOutput_formula,request,clockField,leftField,rightField,
    rawMatrix_put]

theorem logStep_on_encoded (d : ℕ) (base clock index : Binary) (A : Data d) :
    logStep d (logState base ((matrixCodec d).put A) clock index) =
      logState base ((matrixCodec d).put
        (A+logTermData (rawMatrix d base) clock.length index.length)) clock (index++[true]) := by
  simp only [logStep_formula,logBase_state,logAccumulator_state,logPrecision_state,
    logIndex_state,rawMatrix_put]

def logRunningData {d : ℕ} (B : Data d) (m start count : ℕ) (A : Data d) : Data d :=
  A + ∑ j ∈ Finset.range count, logTermData B m (start+j)

theorem logIterate_on_encoded (d k : ℕ) (base clock index : Binary) (A : Data d) :
    (logStep d)^[k] (logState base ((matrixCodec d).put A) clock index) =
      logState base ((matrixCodec d).put
        (logRunningData (rawMatrix d base) clock.length index.length k A))
        clock (index++List.replicate k true) := by
  induction k with
  | zero => simp [logRunningData]
  | succ k ih =>
    rw [Function.iterate_succ_apply',ih,logStep_on_encoded]
    simp only [List.length_append,List.length_replicate,logRunningData,
      Finset.sum_range_succ,List.replicate_succ',List.append_assoc]
    congr 2
    abel

theorem logIterate_raw_succ (d k : ℕ) (bits : Binary) :
    (logStep d)^[k+1] bits =
      logState (logBase bits) ((matrixCodec d).put
        (logRunningData (rawMatrix d (logBase bits)) (logPrecision bits).length
          (logIndex bits).length (k+1) (rawMatrix d (logAccumulator bits))))
        (logPrecision bits) (logIndex bits++List.replicate (k+1) true) := by
  rw [Function.iterate_succ_apply]
  have hn : logStep d bits = logStep d
      (logState (logBase bits) ((matrixCodec d).put (rawMatrix d (logAccumulator bits)))
        (logPrecision bits) (logIndex bits)) := by
    simp only [logStep_formula,logBase_state,logAccumulator_state,logPrecision_state,
      logIndex_state,rawMatrix_put]
  rw [hn,← Function.iterate_succ_apply,logIterate_on_encoded]

theorem roundRational_natAbs_le (z : ℤ) (j m : ℕ) :
  (roundRational z (j*2^m) m).natAbs ≤ z.natAbs := by
  have hp : 0<2^m := by positivity
  unfold roundRational signedNumerator RationalToDyadic.approximation
  have he (s : Bool) (n : ℕ) : (signedValue s n).natAbs = n := by
    cases s <;> simp [signedValue]
  rw [he]
  dsimp only
  rw [Nat.mul_div_mul_right _ _ hp]
  exact Nat.div_le_self _ _

theorem divideData_fits {d b : ℕ} {A : Data d} (hA : matrixFits b A) (j m : ℕ) :
    matrixFits (b+1) (divideData A j m) := by
  intro i k
  unfold divideData
  split_ifs with hj
  · exact ⟨BinaryEmpiricalMeanEstimator.fits_zero _,BinaryEmpiricalMeanEstimator.fits_zero _⟩
  · exact ⟨fits_of_natAbs_le ((roundRational_natAbs_le _ _ _).trans
      (BinaryDyadicFixedPrecision.natAbs_le_pow_of_fits (hA i k).1)),
      fits_of_natAbs_le ((roundRational_natAbs_le _ _ _).trans
      (BinaryDyadicFixedPrecision.natAbs_le_pow_of_fits (hA i k).2))⟩

theorem matrixFits_neg {d b : ℕ} {A : Data d} (hA : matrixFits b A) :
    matrixFits (b+1) (-A) := by
  intro i j
  constructor <;> apply fits_of_natAbs_le
  · simpa only [Matrix.neg_apply,Prod.fst_neg,Int.natAbs_neg] using
      BinaryDyadicFixedPrecision.natAbs_le_pow_of_fits (hA i j).1
  · simpa only [Matrix.neg_apply,Prod.snd_neg,Int.natAbs_neg] using
      BinaryDyadicFixedPrecision.natAbs_le_pow_of_fits (hA i j).2

theorem matrixFits_add {d a b : ℕ} {A B : Data d} (hA : matrixFits a A) (hB : matrixFits b B) :
    matrixFits (max a b+1) (A+B) := by
  intro i j
  exact ⟨fits_add (fits_mono (Nat.le_max_left a b) (hA i j).1)
      (fits_mono (Nat.le_max_right a b) (hB i j).1),
    fits_add (fits_mono (Nat.le_max_left a b) (hA i j).2)
      (fits_mono (Nat.le_max_right a b) (hB i j).2)⟩

theorem identityData_fits (d m : ℕ) : matrixFits (m+1) (identityData d m) := by
  intro i j
  by_cases hij : i=j
  · simp only [identityData,hij,ite_true]
    constructor
    · apply fits_of_natAbs_le
      simp only [Int.natAbs_natCast]
      rfl
    · exact BinaryEmpiricalMeanEstimator.fits_zero _
  · simp only [identityData,hij,ite_false]
    exact ⟨BinaryEmpiricalMeanEstimator.fits_zero _,BinaryEmpiricalMeanEstimator.fits_zero _⟩

theorem powerData_fits {d b : ℕ} {B : Data d} (hB : matrixFits b B) (m j : ℕ) :
    matrixFits (m+1+j*(b+d+2)) (powerData B m j) := by
  rw [powerData_eq_multiplyIterate]
  exact multiplyIterate_fits (identityData_fits d m) hB m j

theorem logTermData_fits {d b : ℕ} {B : Data d} (hB : matrixFits b B) (m j : ℕ) :
    matrixFits (m+3+j*(b+d+2)) (logTermData B m j) := by
  have hd := divideData_fits (powerData_fits hB m j) j m
  have he : (-1:ℤ)^(j+1) = 1 ∨ (-1:ℤ)^(j+1) = -1 := by
    exact neg_one_pow_eq_or ℤ (j+1)
  rcases he with he | he
  · simp only [logTermData,he,one_smul]
    exact matrixFits_mono (by omega) hd
  · simp only [logTermData,he,neg_one_smul]
    convert matrixFits_neg hd using 1
    omega

theorem logRunningData_fits {d a b : ℕ} {A B : Data d}
    (hA : matrixFits a A) (hB : matrixFits b B) (m start count : ℕ) :
    matrixFits (max a (m+3+(start+count)*(b+d+2))+count+1)
      (A+∑ j ∈ Finset.range count, logTermData B m (start+j)) := by
  let bound := max a (m+3+(start+count)*(b+d+2))
  have ht (j : ℕ) (hj : j<count) : matrixFits bound (logTermData B m (start+j)) := by
    apply matrixFits_mono _ (logTermData_fits hB m (start+j))
    dsimp [bound]
    apply le_trans _ (Nat.le_max_right _ _)
    gcongr
  have hs : matrixFits (bound+count) (∑ j ∈ Finset.range count, logTermData B m (start+j)) := by
    intro i k
    have hr := BinaryEmpiricalMeanEstimator.sum_fits_of_all
      (List.ofFn (fun j : Fin count => (logTermData B m (start+j.val) i k).1))
      (fun z hz => by obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hz; exact (ht j.val j.isLt i k).1)
    have hi := BinaryEmpiricalMeanEstimator.sum_fits_of_all
      (List.ofFn (fun j : Fin count => (logTermData B m (start+j.val) i k).2))
      (fun z hz => by obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hz; exact (ht j.val j.isLt i k).2)
    simp only [List.length_ofFn,List.sum_ofFn] at hr hi
    rw [Fin.sum_univ_eq_sum_range (fun j => (logTermData B m (start+j) i k).1)] at hr
    rw [Fin.sum_univ_eq_sum_range (fun j => (logTermData B m (start+j) i k).2)] at hi
    simpa only [fitsPair,Matrix.sum_apply,Finset.sum_apply,Prod.fst_sum,Prod.snd_sum] using And.intro hr hi
  have hA' : matrixFits (bound+count) A := matrixFits_mono (by dsimp [bound]; omega) hA
  simpa only [max_self] using matrixFits_add hA' hs

def logSize (d : ℕ) : Polynomial ℕ :=
  Polynomial.C (4*(d*d)*(4*(d+24)+12)+40)*(Polynomial.X+1)^2

theorem logIntermediateSize (d : ℕ) : PolynomialIntermediateSize (logStep d) (logSize d) := by
  intro bits count stage hs
  let X := bits.length+count+1
  have hX : 1 ≤ X := by dsimp [X]; omega
  have hL : bits.length ≤ X := by dsimp [X]; omega
  have hstage : stage ≤ X := by dsimp [X]; omega
  have hX2 : X ≤ X^2 := by nlinarith
  have hXsq : 1 ≤ X^2 := by nlinarith
  simp only [logSize,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,
    Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one]
  change ((logStep d)^[stage] bits).length ≤ (4*(d*d)*(4*(d+24)+12)+40)*X^2
  cases stage with
  | zero =>
    simp only [Function.iterate_zero_apply]
    exact hL.trans (hX2.trans (Nat.le_mul_of_pos_left _ (by omega)))
  | succ k =>
    have hB : (logBase bits).length ≤ bits.length := BinaryNaturalPower.firstPayload_length_le bits
    have hA : (logAccumulator bits).length ≤ bits.length :=
      (BinaryNaturalPower.firstPayload_length_le _).trans (BinaryNaturalPower.secondPayload_length_le bits)
    have hclock : (logPrecision bits).length ≤ bits.length :=
      (BinaryNaturalPower.firstPayload_length_le _).trans
        ((BinaryNaturalPower.secondPayload_length_le _).trans (BinaryNaturalPower.secondPayload_length_le bits))
    have hindex : (logIndex bits).length ≤ bits.length :=
      (BinaryNaturalPower.secondPayload_length_le _).trans
        ((BinaryNaturalPower.secondPayload_length_le _).trans (BinaryNaturalPower.secondPayload_length_le bits))
    have hbf : matrixFits (2*bits.length+3) (rawMatrix d (logBase bits)) :=
      matrixFits_mono (by omega) (rawMatrix_fits d (logBase bits))
    have haf : matrixFits (2*bits.length+3) (rawMatrix d (logAccumulator bits)) :=
      matrixFits_mono (by omega) (rawMatrix_fits d (logAccumulator bits))
    have hfit := logRunningData_fits (a := 2*bits.length+3) (b := 2*bits.length+3)
      haf hbf (logPrecision bits).length (logIndex bits).length (k+1)
    have hlength := matrixCodec_length_of_fits hfit
    have hstart : (logIndex bits).length+(k+1) ≤ X := by dsimp [X]; omega
    have hdelta : 2*bits.length+3+d+2 ≤ (d+7)*X := by nlinarith
    have hproduct : ((logIndex bits).length+(k+1))*(2*bits.length+3+d+2) ≤ (d+7)*X^2 := by
      have hh := Nat.mul_le_mul hstart hdelta
      nlinarith
    have hsmall : 2*bits.length+3 ≤ 5*X := by omega
    have hterm : (logPrecision bits).length+3+
        ((logIndex bits).length+(k+1))*(2*bits.length+3+d+2) ≤ (d+11)*X^2 := by
      nlinarith
    have hbmax : max (2*bits.length+3) ((logPrecision bits).length+3+
        ((logIndex bits).length+(k+1))*(2*bits.length+3+d+2)) ≤ (d+16)*X^2 := by
      apply max_le
      · nlinarith
      · nlinarith
    have hbound : max (2*bits.length+3) ((logPrecision bits).length+3+
        ((logIndex bits).length+(k+1))*(2*bits.length+3+d+2))+(k+1)+1 ≤ (d+24)*X^2 := by
      nlinarith
    have hcb : (d*d)*(4*(max (2*bits.length+3) ((logPrecision bits).length+3+
        ((logIndex bits).length+(k+1))*(2*bits.length+3+d+2))+(k+1)+1)+12) ≤
        (d*d)*(4*(d+24)+12)*X^2 := by
      have hh : 4*(max (2*bits.length+3) ((logPrecision bits).length+3+
        ((logIndex bits).length+(k+1))*(2*bits.length+3+d+2))+(k+1)+1)+12 ≤
          (4*(d+24)+12)*X^2 := by nlinarith
      simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left (d*d) hh
    have hout := hlength.trans hcb
    rw [logIterate_raw_succ,logState_length]
    simp only [List.length_append,List.length_replicate,logRunningData]
    have hh := Nat.mul_le_mul_left 4 hout
    have hplain : 2*(logBase bits).length+8*(logPrecision bits).length+
        8*((logIndex bits).length+(k+1))+14 ≤ 40*X^2 := by nlinarith
    nlinarith

theorem bitPolyTime_logIteration (d : ℕ) : BitPolyTime (unaryIteration (logStep d)) :=
  (bitPolyTime_logStep d).unaryIteration (logSize d) (logIntermediateSize d)

/-- Input request is `pack precisionClock (pack countClock matrixWord)`. -/
def logTaylorInput (d : ℕ) (bits : Binary) : Binary :=
  pack (logState (rightField bits) ((matrixCodec d).put 0) (clockField bits) []) (leftField bits)

theorem bitPolyTime_logTaylorInput (d : ℕ) : BitPolyTime (logTaylorInput d) := by
  unfold logTaylorInput logState powerState
  simpa only [pack,binaryCodec,Function.comp_def] using
    (bitPolyTime_rightField.pair ((bitPolyTime_const ((matrixCodec d).put 0)).pair
      (bitPolyTime_clockField.pair (bitPolyTime_const [])))).pair bitPolyTime_leftField

def logTaylorOutput (d : ℕ) (bits : Binary) : Binary :=
  logAccumulator (unaryIteration (logStep d) (logTaylorInput d bits))

theorem bitPolyTime_logTaylorOutput (d : ℕ) : BitPolyTime (logTaylorOutput d) := by
  unfold logTaylorOutput
  simpa only [Function.comp_def] using bitPolyTime_logAccumulator.comp
    ((bitPolyTime_logIteration d).comp (bitPolyTime_logTaylorInput d))

theorem logTaylorOutput_formula (d : ℕ) (bits : Binary) :
    logTaylorOutput d bits = (matrixCodec d).put
      (logTaylorData (rawMatrix d (rightField bits)) (clockField bits).length (leftField bits).length) := by
  simp only [logTaylorOutput,logTaylorInput,unaryIteration,firstPayload_pack,secondPayload_pack,
    logIterate_on_encoded,logAccumulator_state,logRunningData,List.length_nil,zero_add,logTaylorData]

theorem logTaylorOutput_on_encoded {d : ℕ} (B : Data d) (precisionClock countClock : Binary) :
    logTaylorOutput d (request precisionClock countClock ((matrixCodec d).put B)) =
      (matrixCodec d).put (logTaylorData B precisionClock.length countClock.length) := by
  simp only [logTaylorOutput_formula,request,clockField,leftField,rightField,
    firstPayload_pack,secondPayload_pack,rawMatrix_put]

theorem logTaylorOutput_decodes {d : ℕ} (B : Data d) (precisionClock countClock : Binary) :
    (matrixCodec d).decode (logTaylorOutput d
      (request precisionClock countClock ((matrixCodec d).put B))) =
      some (logTaylorData B precisionClock.length countClock.length) := by
  rw [logTaylorOutput_on_encoded]
  exact (matrixCodec d).decode_put _

end
end AdditiveDichotomyRebuild.BinaryFixedComplexMatrix
