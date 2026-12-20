import AdditiveDichotomyRebuild.BinaryFixedComplexMatrixLinear
import AdditiveDichotomyRebuild.BinaryFramedArray

/-! An actual real trace Gram matrix for a fixed finite family of fixed
square matrices. The physical stream is read by the existing array machine;
all row sums, traces and output entry counts are fixed program parameters. -/
namespace AdditiveDichotomyRebuild.BinaryFixedComplexMatrix
open ComputationalBitModel Computability BinaryComplexFixedPrecision
open BinaryIntegerArithmetic BinaryBlockDecoderMachine BinarySecondBlockDecoder
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)
open BinaryNaturalDivision (bitPolyTime_const)
open scoped BigOperators Matrix.Norms.L2Operator
noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

def gramData {d r : ℕ} (E : Fin r → Data d) (m : ℕ) : Data r :=
  fun i j => (∑ k : Fin d, (multiplyData (adjointData (E i)) (E j) m k k).1,0)

def gramTarget {d r : ℕ} (E : Fin r → Data d) (m : ℕ) : Matrix (Fin r) (Fin r) ℂ :=
  fun i j => ((Matrix.trace ((matrixValue (E i) m).conjTranspose*matrixValue (E j) m)).re:ℂ)

def realPairOutput (bits : Binary) : Binary :=
  RationalToDyadic.normalizedNumerator bits ++ integerCodec.put 0

theorem bitPolyTime_realPairOutput : BitPolyTime realPairOutput :=
  RationalToDyadic.bitPolyTime_normalizedNumerator.append (bitPolyTime_const (integerCodec.put 0))

theorem realPairOutput_formula (bits : Binary) :
    realPairOutput bits = pairCodec.put ((rawNumerator bits).1,0) := by
  simp only [realPairOutput,RationalToDyadic.normalizedNumerator_formula,
    rawNumerator,pairCodec,Codec.pair]

/-- Input is `pack precisionClock framedStream`. A fixed family index is
encoded as a fixed literal, while the array scanner uses its physical clock. -/
def gramItem {r : ℕ} (i : Fin r) (bits : Binary) : Binary :=
  BinaryFramedArray.readStream (pack (secondPayload bits) (encodeNat i.val))

theorem bitPolyTime_gramItem {r : ℕ} (i : Fin r) : BitPolyTime (gramItem i) := by
  unfold gramItem
  simpa only [pack,binaryCodec,Function.comp_def] using BinaryFramedArray.bitPolyTime_readStream.comp
    (bitPolyTime_secondPayload.pair (bitPolyTime_const (encodeNat i.val)))

def gramRawFamily (d r : ℕ) (bits : Binary) : Fin r → Data d :=
  fun i => rawMatrix d (gramItem i bits)

def gramProductOutput (d r : ℕ) (i j : Fin r) (bits : Binary) : Binary :=
  multiplyOutput d (request (firstPayload bits) (adjointOutput d (gramItem i bits)) (gramItem j bits))

theorem bitPolyTime_gramProductOutput (d r : ℕ) (i j : Fin r) : BitPolyTime (gramProductOutput d r i j) := by
  unfold gramProductOutput
  simpa only [request,pack,binaryCodec,Function.comp_def] using (bitPolyTime_multiplyOutput d).comp
    (bitPolyTime_firstPayload.pair
      (((bitPolyTime_adjointOutput d).comp (bitPolyTime_gramItem i)).pair (bitPolyTime_gramItem j)))

theorem gramProductOutput_formula (d r : ℕ) (i j : Fin r) (bits : Binary) :
    gramProductOutput d r i j bits = (matrixCodec d).put
      (multiplyData (adjointData (gramRawFamily d r bits i)) (gramRawFamily d r bits j)
        (firstPayload bits).length) := by
  simp only [gramProductOutput,multiplyOutput_formula,request,clockField,leftField,rightField,
    firstPayload_pack,secondPayload_pack,adjointOutput_formula,rawMatrix_put,gramRawFamily]

def gramTraceOutput (d r : ℕ) (i j : Fin r) : Binary → Binary :=
  sumOutputs d (fun k => entryOutput d k k ∘ gramProductOutput d r i j)

theorem bitPolyTime_gramTraceOutput (d r : ℕ) (i j : Fin r) : BitPolyTime (gramTraceOutput d r i j) :=
  bitPolyTime_sumOutputs d _ (fun k => (bitPolyTime_entryOutput d k k).comp
    (bitPolyTime_gramProductOutput d r i j))

theorem gramTraceOutput_formula (d r : ℕ) (i j : Fin r) (bits : Binary) :
    gramTraceOutput d r i j bits = pairCodec.put
      (∑ k : Fin d, multiplyData (adjointData (gramRawFamily d r bits i))
        (gramRawFamily d r bits j) (firstPayload bits).length k k) := by
  apply sumOutputs_formula
  intro k
  simp only [Function.comp_apply,gramProductOutput_formula,entryOutput_formula,rawMatrix_put]

def gramEntryOutput (d r : ℕ) (i j : Fin r) : Binary → Binary :=
  realPairOutput ∘ gramTraceOutput d r i j

theorem bitPolyTime_gramEntryOutput (d r : ℕ) (i j : Fin r) : BitPolyTime (gramEntryOutput d r i j) :=
  bitPolyTime_realPairOutput.comp (bitPolyTime_gramTraceOutput d r i j)

theorem gramEntryOutput_formula (d r : ℕ) (i j : Fin r) (bits : Binary) :
    gramEntryOutput d r i j bits = pairCodec.put (gramData (gramRawFamily d r bits) (firstPayload bits).length i j) := by
  simp only [gramEntryOutput,Function.comp_apply,realPairOutput_formula,gramTraceOutput_formula,
    BinaryComplexFixedPrecisionIteration.rawNumerator_put,Prod.fst_sum,gramData]

def gramOutput (d r : ℕ) : Binary → Binary := matrixAssemble r (gramEntryOutput d r)

theorem bitPolyTime_gramOutput (d r : ℕ) : BitPolyTime (gramOutput d r) :=
  bitPolyTime_matrixAssemble r _ (fun i j => bitPolyTime_gramEntryOutput d r i j)

theorem gramOutput_formula (d r : ℕ) (bits : Binary) :
    gramOutput d r bits = (matrixCodec r).put (gramData (gramRawFamily d r bits) (firstPayload bits).length) :=
  matrixAssemble_formula r _ bits _ (fun i j => gramEntryOutput_formula d r i j bits)

def gramRequest {d r : ℕ} (clock : Binary) (E : Fin r → Data d) : Binary :=
  pack clock (BinaryFramedListFold.stream (List.ofFn (fun i => (matrixCodec d).put (E i))))

theorem gramRawFamily_on_encoded {d r : ℕ} (E : Fin r → Data d) (clock : Binary) :
    gramRawFamily d r (gramRequest clock E) = E := by
  funext i
  simp only [gramRawFamily,gramItem,gramRequest,secondPayload_pack,BinaryFramedArray.readStream_encoded]
  simp only [List.getElem?_ofFn,i.isLt,↓reduceDIte,Option.getD_some]
  exact rawMatrix_put (E i)

theorem gramOutput_on_encoded {d r : ℕ} (E : Fin r → Data d) (clock : Binary) :
    gramOutput d r (gramRequest clock E) = (matrixCodec r).put (gramData E clock.length) := by
  rw [gramOutput_formula,gramRawFamily_on_encoded]
  simp only [gramRequest,firstPayload_pack]

theorem gramOutput_decodes {d r : ℕ} (E : Fin r → Data d) (clock : Binary) :
    (matrixCodec r).decode (gramOutput d r (gramRequest clock E)) = some (gramData E clock.length) := by
  rw [gramOutput_on_encoded]
  exact (matrixCodec r).decode_put _

theorem value_realPair (a : Numerator) (m : ℕ) :
    value (a.1,0) m = ((value a m).re:ℂ) := by
  rw [value_re]
  simp only [value,BinaryDyadicFixedPrecision.fixedValue,Int.cast_zero,zero_div,
    Complex.ofReal_zero,zero_mul,add_zero]

theorem gramData_entry_value {d r : ℕ} (E : Fin r → Data d) (m : ℕ) (i j : Fin r) :
    matrixValue (gramData E m) m i j =
      ((Matrix.trace (matrixValue (multiplyData (adjointData (E i)) (E j) m) m)).re:ℂ) := by
  change value (∑ k : Fin d, (multiplyData (adjointData (E i)) (E j) m k k).1,0) m = _
  rw [← Prod.fst_sum,value_realPair,value_sum]
  rfl

theorem gramData_entry_error {d r : ℕ} (E : Fin r → Data d) (m : ℕ) (i j : Fin r) :
    ‖matrixValue (gramData E m) m i j-gramTarget E m i j‖ ≤ 2*(d:ℝ)^2/(2:ℝ)^m := by
  rw [gramData_entry_value]
  unfold gramTarget
  rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  change |(Matrix.trace (matrixValue (multiplyData (adjointData (E i)) (E j) m) m)-
    Matrix.trace ((matrixValue (E i) m).conjTranspose*matrixValue (E j) m)).re| ≤ _
  apply (Complex.abs_re_le_norm _).trans
  simp only [Matrix.trace]
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ k : Fin d, ‖matrixValue (multiplyData (adjointData (E i)) (E j) m) m k k-
        ((matrixValue (E i) m).conjTranspose*matrixValue (E j) m) k k‖ := norm_sum_le _ _
    _ ≤ ∑ _k : Fin d, (d:ℝ)*(2/(2:ℝ)^m) := by
      apply Finset.sum_le_sum
      intro k _
      simpa only [matrixValue_adjoint] using multiplyData_entry_error (adjointData (E i)) (E j) m k k
    _ = _ := by simp; ring

theorem gramData_operator_error {d r : ℕ} (E : Fin r → Data d) (m : ℕ) :
    NativeLocalMatrixLog.operatorNorm (matrixValue (gramData E m) m-gramTarget E m) ≤
      2*(r:ℝ)^2*(d:ℝ)^2/(2:ℝ)^m := by
  have h := NativeFixedMatrixEntryError.operatorNorm_sub_le_of_fin_entries r
    (matrixValue (gramData E m) m) (gramTarget E m) (2*(d:ℝ)^2/(2:ℝ)^m)
    (gramData_entry_error E m)
  apply h.trans_eq
  ring

end
end AdditiveDichotomyRebuild.BinaryFixedComplexMatrix
