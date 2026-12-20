import AdditiveDichotomyRebuild.BinaryFixedComplexMatrixMachine
import AdditiveDichotomyRebuild.BinaryEmpiricalMeanEstimatorSum

/-! Internal signed-integer bounds for arbitrary raw fixed-matrix power
iterations. Each multiplication adds only the fixed base's bit bound, so
a physical unary iteration count gives polynomial intermediate lengths. -/
namespace AdditiveDichotomyRebuild.BinaryFixedComplexMatrix
open ComputationalBitModel BinaryComplexFixedPrecision BinaryComplexFixedPrecisionIteration
open BinaryAlgebraicBisection (fits_mono)
open AdditiveDichotomyReconstruction.AlgebraicBisectionBits (fits)
open BinaryBlockDecoderMachine BinarySecondBlockDecoder
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)
open BinaryNaturalDivision (bitPolyTime_const)
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

def matrixFits {d : ℕ} (b : ℕ) (A : Data d) : Prop := ∀ i j, fitsPair b (A i j)

theorem matrixFits_mono {d a b : ℕ} {A : Data d} (hab : a ≤ b) (hA : matrixFits a A) :
    matrixFits b A := fun i j => fitsPair_mono hab (hA i j)

theorem tupleCodec_length_of_fits (n b : ℕ) (v : Fin n → Numerator)
    (hv : ∀ k, fitsPair b (v k)) : ((tupleCodec n).put v).length ≤ n*(4*b+12) := by
  induction n with
  | zero => simp [tupleCodec]
  | succ n ih =>
    change (pairCodec.put (v 0) ++ (tupleCodec n).put (fun k => v k.succ)).length ≤ _
    rw [List.length_append]
    have hh := pairCodec_length_of_fits (hv 0)
    have ht := ih (fun k => v k.succ) (fun k => hv k.succ)
    nlinarith

theorem matrixCodec_length_of_fits {d b : ℕ} {A : Data d} (hA : matrixFits b A) :
    ((matrixCodec d).put A).length ≤ (d*d)*(4*b+12) :=
  tupleCodec_length_of_fits _ b (flatten A) (fun _k => hA _ _)

theorem afterEntries_length_le (bits : Binary) (k : ℕ) : (afterEntries k bits).length ≤ bits.length :=
  afterPair_iterate_length bits k

theorem rawMatrix_fits (d : ℕ) (bits : Binary) : matrixFits (2*bits.length+3) (rawMatrix d bits) := by
  intro i j
  apply fitsPair_mono _ (rawNumerator_fits (afterEntries (finProdFinEquiv (i,j)).val bits))
  have h := afterEntries_length_le bits (finProdFinEquiv (i,j)).val
  omega

theorem multiplyData_fits {d a b : ℕ} {A B : Data d}
    (hA : matrixFits a A) (hB : matrixFits b B) (m : ℕ) :
    matrixFits (a+b+2+d) (multiplyData A B m) := by
  intro i j
  have ht (k : Fin d) := multiply_fits (hA i k) (hB k j) m
  have hr := BinaryEmpiricalMeanEstimator.sum_fits_of_all
    (List.ofFn (fun k : Fin d => (multiply (A i k) (B k j) m).1)) (fun z hz => by
      obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hz
      exact (ht k).1)
  have hi := BinaryEmpiricalMeanEstimator.sum_fits_of_all
    (List.ofFn (fun k : Fin d => (multiply (A i k) (B k j) m).2)) (fun z hz => by
      obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hz
      exact (ht k).2)
  simp only [List.length_ofFn,List.sum_ofFn] at hr hi
  simpa only [multiplyData,fitsPair,Prod.fst_sum,Prod.snd_sum] using And.intro hr hi

def multiplyIterate {d : ℕ} (B : Data d) (m k : ℕ) (A : Data d) : Data d :=
  (fun C => multiplyData C B m)^[k] A

theorem multiplyIterate_fits {d a b : ℕ} {A B : Data d}
    (hA : matrixFits a A) (hB : matrixFits b B) (m k : ℕ) :
    matrixFits (a+k*(b+d+2)) (multiplyIterate B m k A) := by
  induction k with
  | zero => simpa only [multiplyIterate,Function.iterate_zero_apply,Nat.zero_mul,Nat.add_zero] using hA
  | succ k ih =>
    have hh := multiplyData_fits ih hB m
    have he : a+k*(b+d+2)+b+2+d = a+(k+1)*(b+d+2) := by ring
    rw [he] at hh
    simpa only [multiplyIterate,Function.iterate_succ_apply'] using hh

def powerState (base accumulator clock : Binary) : Binary := pack base (pack accumulator clock)
def powerBase (bits : Binary) : Binary := firstPayload bits
def powerAccumulator (bits : Binary) : Binary := firstPayload (secondPayload bits)
def powerClock (bits : Binary) : Binary := secondPayload (secondPayload bits)

theorem bitPolyTime_powerBase : BitPolyTime powerBase := bitPolyTime_firstPayload
theorem bitPolyTime_powerAccumulator : BitPolyTime powerAccumulator :=
  bitPolyTime_firstPayload.comp bitPolyTime_secondPayload
theorem bitPolyTime_powerClock : BitPolyTime powerClock :=
  bitPolyTime_secondPayload.comp bitPolyTime_secondPayload

@[simp] theorem powerBase_state (B A clock : Binary) : powerBase (powerState B A clock)=B := by
  simp [powerBase,powerState]
@[simp] theorem powerAccumulator_state (B A clock : Binary) : powerAccumulator (powerState B A clock)=A := by
  simp [powerAccumulator,powerState]
@[simp] theorem powerClock_state (B A clock : Binary) : powerClock (powerState B A clock)=clock := by
  simp [powerClock,powerState]

theorem powerState_length (B A clock : Binary) :
    (powerState B A clock).length = 2*B.length+4*A.length+4*clock.length+6 := by
  simp only [powerState,pack,List.length_append,length_block]
  omega

def powerStep (d : ℕ) (bits : Binary) : Binary :=
  powerState (powerBase bits)
    (multiplyOutput d (request (powerClock bits) (powerAccumulator bits) (powerBase bits))) (powerClock bits)

theorem bitPolyTime_powerStep (d : ℕ) : BitPolyTime (powerStep d) := by
  have hi := bitPolyTime_powerClock.pair (bitPolyTime_powerAccumulator.pair bitPolyTime_powerBase)
  have hm : BitPolyTime (fun bits => multiplyOutput d
      (request (powerClock bits) (powerAccumulator bits) (powerBase bits))) := by
    simpa only [request,pack,binaryCodec,Function.comp_def] using (bitPolyTime_multiplyOutput d).comp hi
  unfold powerStep powerState
  simpa only [pack,binaryCodec] using bitPolyTime_powerBase.pair (hm.pair bitPolyTime_powerClock)

theorem powerStep_formula (d : ℕ) (bits : Binary) :
    powerStep d bits = powerState (powerBase bits)
      ((matrixCodec d).put (multiplyData (rawMatrix d (powerAccumulator bits))
        (rawMatrix d (powerBase bits)) (powerClock bits).length)) (powerClock bits) := by
  simp only [powerStep,multiplyOutput_formula,request,clockField,leftField,rightField,
    firstPayload_pack,secondPayload_pack]

theorem powerStep_on_encoded (d : ℕ) (base clock : Binary) (A : Data d) :
    powerStep d (powerState base ((matrixCodec d).put A) clock) =
      powerState base ((matrixCodec d).put (multiplyData A (rawMatrix d base) clock.length)) clock := by
  simp only [powerStep_formula,powerBase_state,powerAccumulator_state,powerClock_state,rawMatrix_put]

theorem powerIterate_on_encoded (d k : ℕ) (base clock : Binary) (A : Data d) :
    (powerStep d)^[k] (powerState base ((matrixCodec d).put A) clock) =
      powerState base ((matrixCodec d).put (multiplyIterate (rawMatrix d base) clock.length k A)) clock := by
  induction k generalizing A with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply,powerStep_on_encoded,ih]
    rfl

theorem powerIterate_raw_succ (d k : ℕ) (bits : Binary) :
    (powerStep d)^[k+1] bits = powerState (powerBase bits)
      ((matrixCodec d).put (multiplyIterate (rawMatrix d (powerBase bits)) (powerClock bits).length (k+1)
        (rawMatrix d (powerAccumulator bits)))) (powerClock bits) := by
  rw [Function.iterate_succ_apply,powerStep_formula,powerIterate_on_encoded]
  rfl

def powerSize (d : ℕ) : Polynomial ℕ :=
  Polynomial.C (4*(d*d)*(4*(d+12)+12)+12)*(Polynomial.X+1)^2

theorem powerIntermediateSize (d : ℕ) : PolynomialIntermediateSize (powerStep d) (powerSize d) := by
  intro bits count stage hs
  let X := bits.length+count+1
  have hX : 1 ≤ X := by dsimp [X]; omega
  have hL : bits.length ≤ X := by dsimp [X]; omega
  have hstage : stage ≤ X := by dsimp [X]; omega
  have hX2 : X ≤ X^2 := by nlinarith
  have hXsq : 1 ≤ X^2 := by nlinarith
  have hcoef : 8 ≤ 4*(d*d)*(4*(d+12)+12)+12 := by omega
  simp only [powerSize,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,
    Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one]
  change ((powerStep d)^[stage] bits).length ≤ (4*(d*d)*(4*(d+12)+12)+12)*X^2
  cases stage with
  | zero =>
    simp only [Function.iterate_zero_apply]
    exact hL.trans (hX2.trans (Nat.le_mul_of_pos_left _ (by omega)))
  | succ k =>
    have hB : (powerBase bits).length ≤ bits.length := BinaryNaturalPower.firstPayload_length_le bits
    have hA : (powerAccumulator bits).length ≤ bits.length :=
      (BinaryNaturalPower.firstPayload_length_le _).trans (BinaryNaturalPower.secondPayload_length_le bits)
    have hclock : (powerClock bits).length ≤ bits.length :=
      (BinaryNaturalPower.secondPayload_length_le _).trans (BinaryNaturalPower.secondPayload_length_le bits)
    have hbf : matrixFits (2*bits.length+3) (rawMatrix d (powerBase bits)) :=
      matrixFits_mono (by omega) (rawMatrix_fits d (powerBase bits))
    have haf : matrixFits (2*bits.length+3) (rawMatrix d (powerAccumulator bits)) :=
      matrixFits_mono (by omega) (rawMatrix_fits d (powerAccumulator bits))
    have hfit := multiplyIterate_fits (a := 2*bits.length+3) (b := 2*bits.length+3)
      haf hbf (powerClock bits).length (k+1)
    have hlength := matrixCodec_length_of_fits hfit
    have hsmall : 2*bits.length+3 ≤ 5*X := by omega
    have hdelta : 2*bits.length+3+d+2 ≤ (d+7)*X := by nlinarith
    have hproduct : (k+1)*(2*bits.length+3+d+2) ≤ (d+7)*X^2 := by
      have hh := Nat.mul_le_mul hstage hdelta
      nlinarith
    have hbound : 2*bits.length+3+(k+1)*(2*bits.length+3+d+2) ≤ (d+12)*X^2 := by
      nlinarith
    have hcb : (d*d)*(4*(2*bits.length+3+(k+1)*(2*bits.length+3+d+2))+12) ≤
        (d*d)*(4*(d+12)+12)*X^2 := by
      have hh : 4*(2*bits.length+3+(k+1)*(2*bits.length+3+d+2))+12 ≤
          (4*(d+12)+12)*X^2 := by nlinarith
      simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left (d*d) hh
    have hout := hlength.trans hcb
    rw [powerIterate_raw_succ,powerState_length]
    have hh := Nat.mul_le_mul_left 4 hout
    have hplain : 2*(powerBase bits).length+4*(powerClock bits).length+6 ≤ 12*X^2 := by nlinarith
    nlinarith

theorem bitPolyTime_powerIteration (d : ℕ) : BitPolyTime (unaryIteration (powerStep d)) :=
  (bitPolyTime_powerStep d).unaryIteration (powerSize d) (powerIntermediateSize d)

end
end AdditiveDichotomyRebuild.BinaryFixedComplexMatrix
