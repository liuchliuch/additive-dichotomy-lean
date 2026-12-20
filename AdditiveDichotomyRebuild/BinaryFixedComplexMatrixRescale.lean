import AdditiveDichotomyRebuild.BinaryFixedComplexMatrixLinear

/-! Actual conversion between two shared dyadic matrix precisions. Both
precisions are physical clock words, and every variable division is the
existing signed rational-rounding finite machine. -/
namespace AdditiveDichotomyRebuild.BinaryFixedComplexMatrix
open ComputationalBitModel Computability BinaryComplexFixedPrecision
open BinaryIntegerArithmetic BinaryBlockDecoderMachine BinarySecondBlockDecoder
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)
open BinaryNaturalDivision (bitPolyTime_const)
noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

def rescaleData {d : ℕ} (A : Data d) (inputPrecision outputPrecision : ℕ) : Data d :=
  fun i j => BinaryProductEndpoint.roundPair (A i j) (2^inputPrecision) outputPrecision

def rescaleDenominator (bits : Binary) : Binary :=
  BinaryNaturalPower.powerPayload (pack (encodeNat 2) (leftField bits))

theorem bitPolyTime_rescaleDenominator : BitPolyTime rescaleDenominator := by
  unfold rescaleDenominator
  simpa only [pack,binaryCodec,Function.comp_def] using BinaryNaturalPower.bitPolyTime_powerPayload.comp
    ((bitPolyTime_const (encodeNat 2)).pair bitPolyTime_leftField)

theorem rescaleDenominator_formula (bits : Binary) :
    rescaleDenominator bits = encodeNat (2^(leftField bits).length) := by
  simp only [rescaleDenominator,BinaryNaturalPower.powerPayload_formula,firstPayload_pack,
    secondPayload_pack,decode_encodeNat]

def rescaleEntry (d : ℕ) (i j : Fin d) (bits : Binary) : Binary :=
  BinaryProductEndpoint.roundPairOutput
    (pack (pack (clockField bits) (rescaleDenominator bits)) (entryOutput d i j (rightField bits)))

theorem bitPolyTime_rescaleEntry (d : ℕ) (i j : Fin d) : BitPolyTime (rescaleEntry d i j) := by
  unfold rescaleEntry
  simpa only [Function.comp_def,pack,binaryCodec] using BinaryProductEndpoint.bitPolyTime_roundPairOutput.comp
    ((bitPolyTime_clockField.pair bitPolyTime_rescaleDenominator).pair
      ((bitPolyTime_entryOutput d i j).comp bitPolyTime_rightField))

/-- Request is `pack outputClock (pack inputClock matrixWord)`. -/
def rescaleOutput (d : ℕ) : Binary → Binary := matrixAssemble d (rescaleEntry d)

theorem bitPolyTime_rescaleOutput (d : ℕ) : BitPolyTime (rescaleOutput d) :=
  bitPolyTime_matrixAssemble d _ (fun i j => bitPolyTime_rescaleEntry d i j)

theorem rescaleOutput_formula (d : ℕ) (bits : Binary) :
    rescaleOutput d bits = (matrixCodec d).put
      (rescaleData (rawMatrix d (rightField bits)) (leftField bits).length (clockField bits).length) := by
  apply matrixAssemble_formula
  intro i j
  rw [rescaleEntry,rescaleDenominator_formula,entryOutput_formula]
  exact BinaryProductEndpoint.roundPairOutput_encoded _ _ _ (by positivity)

theorem rescaleOutput_on_encoded {d : ℕ} (A : Data d) (inputClock outputClock : Binary) :
    rescaleOutput d (request outputClock inputClock ((matrixCodec d).put A)) =
      (matrixCodec d).put (rescaleData A inputClock.length outputClock.length) := by
  simp only [rescaleOutput_formula,request,clockField,leftField,rightField,
    firstPayload_pack,secondPayload_pack,rawMatrix_put]

theorem rescaleOutput_decodes {d : ℕ} (A : Data d) (inputClock outputClock : Binary) :
    (matrixCodec d).decode (rescaleOutput d
      (request outputClock inputClock ((matrixCodec d).put A))) =
        some (rescaleData A inputClock.length outputClock.length) := by
  rw [rescaleOutput_on_encoded]
  exact (matrixCodec d).decode_put _

theorem rationalPairValue_dyadic (a : Numerator) (inputPrecision : ℕ) :
    ProductSimulationError.rationalPairValue a (2^inputPrecision) = value a inputPrecision := by
  apply Complex.ext <;>
    simp only [ProductSimulationError.rationalPairValue_re,ProductSimulationError.rationalPairValue_im,
      value_re,value_im,BinaryDyadicFixedPrecision.fixedValue,Nat.cast_pow,Nat.cast_ofNat]

theorem rescaleData_entry_error {d : ℕ} (A : Data d) (inputPrecision outputPrecision : ℕ)
    (i j : Fin d) :
    ‖matrixValue (rescaleData A inputPrecision outputPrecision) outputPrecision i j-
      matrixValue A inputPrecision i j‖ ≤ 2/(2:ℝ)^outputPrecision := by
  have h := ProductSimulationError.roundedPair_error (A i j) (2^inputPrecision) outputPrecision
    (by positivity)
  rw [rationalPairValue_dyadic] at h
  simpa only [matrixValue,rescaleData,BinaryProductEndpoint.roundPair,
    ProductSimulationError.roundedPair] using h

theorem rescaleData_operator_error {d : ℕ} (A : Data d) (inputPrecision outputPrecision : ℕ) :
    NativeLocalMatrixLog.operatorNorm
      (matrixValue (rescaleData A inputPrecision outputPrecision) outputPrecision-
        matrixValue A inputPrecision) ≤ 2*(d:ℝ)^2/(2:ℝ)^outputPrecision := by
  have h := NativeFixedMatrixEntryError.operatorNorm_sub_le_of_fin_entries d
    (matrixValue (rescaleData A inputPrecision outputPrecision) outputPrecision)
    (matrixValue A inputPrecision) (2/(2:ℝ)^outputPrecision)
    (fun i j => rescaleData_entry_error A inputPrecision outputPrecision i j)
  apply h.trans_eq
  ring

end
end AdditiveDichotomyRebuild.BinaryFixedComplexMatrix
