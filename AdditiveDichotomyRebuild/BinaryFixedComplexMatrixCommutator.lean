import AdditiveDichotomyRebuild.BinaryFixedComplexMatrixLinear

/-! The actual shared-precision commutator of two fixed-dimensional integer
matrices. Both rounded products use the same physical clock, and the final
subtraction is exact. -/
namespace AdditiveDichotomyRebuild.BinaryFixedComplexMatrix
open ComputationalBitModel BinaryComplexFixedPrecision
open BinaryBlockDecoderMachine BinarySecondBlockDecoder
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

def commutatorData {d : ℕ} (A B : Data d) (m : ℕ) : Data d :=
  multiplyData A B m-multiplyData B A m

def commutatorReverseRequest (bits : Binary) : Binary :=
  request (clockField bits) (rightField bits) (leftField bits)

theorem bitPolyTime_commutatorReverseRequest : BitPolyTime commutatorReverseRequest := by
  unfold commutatorReverseRequest
  simpa only [request,pack,binaryCodec] using
    bitPolyTime_clockField.pair (bitPolyTime_rightField.pair bitPolyTime_leftField)

def commutatorOutput (d : ℕ) (bits : Binary) : Binary :=
  subtractOutput d (pack (multiplyOutput d bits) (multiplyOutput d (commutatorReverseRequest bits)))

theorem bitPolyTime_commutatorOutput (d : ℕ) : BitPolyTime (commutatorOutput d) := by
  unfold commutatorOutput
  simpa only [pack,binaryCodec,Function.comp_def] using (bitPolyTime_subtractOutput d).comp
    ((bitPolyTime_multiplyOutput d).pair
      ((bitPolyTime_multiplyOutput d).comp bitPolyTime_commutatorReverseRequest))

theorem commutatorOutput_formula (d : ℕ) (bits : Binary) :
    commutatorOutput d bits = (matrixCodec d).put
      (commutatorData (rawMatrix d (leftField bits)) (rawMatrix d (rightField bits)) (clockField bits).length) := by
  simp only [commutatorOutput,subtractOutput_formula,firstPayload_pack,secondPayload_pack,
    multiplyOutput_formula,rawMatrix_put,commutatorReverseRequest,request,
    clockField,leftField,rightField,commutatorData]

theorem commutatorOutput_on_encoded {d : ℕ} (A B : Data d) (clock : Binary) :
    commutatorOutput d (request clock ((matrixCodec d).put A) ((matrixCodec d).put B)) =
      (matrixCodec d).put (commutatorData A B clock.length) := by
  simp only [commutatorOutput_formula,request,clockField,leftField,rightField,
    firstPayload_pack,secondPayload_pack,rawMatrix_put]

theorem commutatorData_operator_error {d : ℕ} (A B : Data d) (m : ℕ) :
    NativeLocalMatrixLog.operatorNorm (matrixValue (commutatorData A B m) m-
      (matrixValue A m*matrixValue B m-matrixValue B m*matrixValue A m)) ≤
        4*(d:ℝ)^3/(2:ℝ)^m := by
  have hab := multiplyData_operator_error A B m
  have hba := multiplyData_operator_error B A m
  change ‖matrixValue (multiplyData A B m) m-matrixValue A m*matrixValue B m‖ ≤ _ at hab
  change ‖matrixValue (multiplyData B A m) m-matrixValue B m*matrixValue A m‖ ≤ _ at hba
  rw [commutatorData,matrixValue_subtract]
  have he : matrixValue (multiplyData A B m) m-matrixValue (multiplyData B A m) m-
      (matrixValue A m*matrixValue B m-matrixValue B m*matrixValue A m) =
      (matrixValue (multiplyData A B m) m-matrixValue A m*matrixValue B m)-
        (matrixValue (multiplyData B A m) m-matrixValue B m*matrixValue A m) := by abel
  rw [he]
  change ‖(matrixValue (multiplyData A B m) m-matrixValue A m*matrixValue B m)-
    (matrixValue (multiplyData B A m) m-matrixValue B m*matrixValue A m)‖ ≤
      4*(d:ℝ)^3/(2:ℝ)^m
  apply (norm_sub_le _ _).trans
  convert add_le_add hab hba using 1
  ring

end
end AdditiveDichotomyRebuild.BinaryFixedComplexMatrix
