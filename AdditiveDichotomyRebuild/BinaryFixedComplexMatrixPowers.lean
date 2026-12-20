import AdditiveDichotomyRebuild.BinaryFixedComplexMatrixPowersSize
import AdditiveDichotomyRebuild.NativeFixedMatrixPowerError

/-! Actual matrix powers from identity, driven only by a physical unary
word. The all-raw intermediate-size theorem is internal, so no cap or
norm certificate is required to obtain a polynomial-time finite machine. -/
namespace AdditiveDichotomyRebuild.BinaryFixedComplexMatrix
open ComputationalBitModel Computability BinaryComplexFixedPrecision
open BinaryIntegerArithmetic BinaryBlockDecoderMachine BinarySecondBlockDecoder
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)
open BinaryNaturalDivision (bitPolyTime_const)
noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

def unitPairOutput (clock : Binary) : Binary :=
  pack [false] (BinaryNaturalPower.powerPayload (pack (encodeNat 2) clock)) ++ integerCodec.put 0

theorem bitPolyTime_unitPairOutput : BitPolyTime unitPairOutput := by
  have hp := BinaryNaturalPower.bitPolyTime_powerPayload.comp
    ((bitPolyTime_const (encodeNat 2)).pair bitPolyTime_id)
  unfold unitPairOutput
  simpa only [pack,binaryCodec,Function.comp_def,id_eq] using
    ((bitPolyTime_const [false]).pair hp).append (bitPolyTime_const (integerCodec.put 0))

theorem unitPairOutput_formula (clock : Binary) :
    unitPairOutput clock = pairCodec.put ((((2^clock.length:ℕ):ℤ),0)) := by
  simp only [unitPairOutput,BinaryNaturalPower.powerPayload_formula,firstPayload_pack,
    secondPayload_pack,decode_encodeNat,pairCodec,Codec.pair,BinaryIntegerArithmetic.integerCodec_put,
    Int.natCast_nonneg,not_lt_of_ge,decide_false,Int.natAbs_natCast]

def identityOutput (d : ℕ) : Binary → Binary :=
  matrixAssemble d (fun i j => if i=j then unitPairOutput else fun _ => pairCodec.put (0,0))

theorem bitPolyTime_identityOutput (d : ℕ) : BitPolyTime (identityOutput d) := by
  apply bitPolyTime_matrixAssemble
  intro i j
  by_cases h : i=j
  · simp only [h,ite_true]
    exact bitPolyTime_unitPairOutput
  · simp only [h,ite_false]
    exact bitPolyTime_const _

theorem identityOutput_formula (d : ℕ) (clock : Binary) :
    identityOutput d clock = (matrixCodec d).put (identityData d clock.length) := by
  apply matrixAssemble_formula
  intro i j
  by_cases h : i=j
  · simp only [h,ite_true,unitPairOutput_formula,identityData]
  · simp only [h,ite_false,identityData]

theorem powerData_eq_multiplyIterate {d : ℕ} (B : Data d) (m k : ℕ) :
    powerData B m k = multiplyIterate B m k (identityData d m) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [powerData,ih]
    simp only [multiplyIterate,Function.iterate_succ_apply']

/-- Request is `pack precisionClock (pack matrixWord exponentClock)`. -/
def powersInput (d : ℕ) (bits : Binary) : Binary :=
  pack (powerState (leftField bits) (identityOutput d (clockField bits)) (clockField bits)) (rightField bits)

theorem bitPolyTime_powersInput (d : ℕ) : BitPolyTime (powersInput d) := by
  have hs := bitPolyTime_leftField.pair
    (((bitPolyTime_identityOutput d).comp bitPolyTime_clockField).pair bitPolyTime_clockField)
  unfold powersInput powerState
  simpa only [pack,binaryCodec,Function.comp_def] using hs.pair bitPolyTime_rightField

def powersOutput (d : ℕ) (bits : Binary) : Binary :=
  powerAccumulator (unaryIteration (powerStep d) (powersInput d bits))

theorem bitPolyTime_powersOutput (d : ℕ) : BitPolyTime (powersOutput d) := by
  unfold powersOutput
  simpa only [Function.comp_def] using bitPolyTime_powerAccumulator.comp
    ((bitPolyTime_powerIteration d).comp (bitPolyTime_powersInput d))

/-- Exact total semantics: the base uses its raw fixed-prefix interpretation;
the exponent is the physical word length, including malformed requests. -/
theorem powersOutput_formula (d : ℕ) (bits : Binary) :
    powersOutput d bits = (matrixCodec d).put
      (powerData (rawMatrix d (leftField bits)) (clockField bits).length (rightField bits).length) := by
  simp only [powersOutput,powersInput,unaryIteration,firstPayload_pack,secondPayload_pack,
    identityOutput_formula,powerIterate_on_encoded,powerAccumulator_state,powerData_eq_multiplyIterate]

theorem powersOutput_on_encoded {d : ℕ} (B : Data d) (precisionClock exponentClock : Binary) :
    powersOutput d (request precisionClock ((matrixCodec d).put B) exponentClock) =
      (matrixCodec d).put (powerData B precisionClock.length exponentClock.length) := by
  simp only [powersOutput_formula,request,clockField,leftField,rightField,firstPayload_pack,
    secondPayload_pack,rawMatrix_put]

theorem powersOutput_decodes {d : ℕ} (B : Data d) (precisionClock exponentClock : Binary) :
    (matrixCodec d).decode
      (powersOutput d (request precisionClock ((matrixCodec d).put B) exponentClock)) =
      some (powerData B precisionClock.length exponentClock.length) := by
  rw [powersOutput_on_encoded]
  exact (matrixCodec d).decode_put _

end
end AdditiveDichotomyRebuild.BinaryFixedComplexMatrix
