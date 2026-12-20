import AdditiveDichotomyRebuild.BinaryFixedComplexMatrixError
import AdditiveDichotomyRebuild.BinaryProductEndpointRounding
import AdditiveDichotomyRebuild.ProductSimulationErrorRounding
import AdditiveDichotomyRebuild.BinaryConditionalMachineLookup

/-! Actual fixed-matrix linear operations and division by a positive
runtime natural. The shared exponent stays fixed; signed coefficients
are rounded toward zero by the existing rational-division bit program. -/
namespace AdditiveDichotomyRebuild.BinaryFixedComplexMatrix
open ComputationalBitModel Computability BinaryComplexFixedPrecision
open BinaryIntegerArithmetic BinaryBlockDecoderMachine BinarySecondBlockDecoder
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack productPayload_pack)
open BinaryNaturalDivision (bitPolyTime_const)
noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

def negatePairOutput (bits : Binary) : Binary :=
  BinaryComplexRationalArithmetic.negateFunction id bits ++
    BinaryComplexRationalArithmetic.negateFunction afterInteger bits

theorem bitPolyTime_negatePairOutput : BitPolyTime negatePairOutput :=
  (BinaryComplexRationalArithmetic.bitPolyTime_negateFunction bitPolyTime_id).append
    (BinaryComplexRationalArithmetic.bitPolyTime_negateFunction bitPolyTime_afterInteger)

theorem negatePairOutput_formula (bits : Binary) :
    negatePairOutput bits = pairCodec.put (-rawNumerator bits) := by
  simp only [negatePairOutput,BinaryComplexRationalArithmetic.negateFunction_formula,
    id_eq,pairCodec,Codec.pair,rawNumerator,Prod.fst_neg,Prod.snd_neg]

def negateOutput (d : ℕ) : Binary → Binary :=
  matrixAssemble d (fun i j => negatePairOutput ∘ entryOutput d i j)

theorem bitPolyTime_negateOutput (d : ℕ) : BitPolyTime (negateOutput d) :=
  bitPolyTime_matrixAssemble d _ (fun i j => bitPolyTime_negatePairOutput.comp (bitPolyTime_entryOutput d i j))

theorem negateOutput_formula (d : ℕ) (bits : Binary) :
    negateOutput d bits = (matrixCodec d).put (-rawMatrix d bits) := by
  apply matrixAssemble_formula
  intro i j
  simp only [Function.comp_apply,negatePairOutput_formula,entryOutput_formula,
    BinaryComplexFixedPrecisionIteration.rawNumerator_put,Matrix.neg_apply]

def addOutput (d : ℕ) : Binary → Binary :=
  matrixAssemble d (fun i j => addPairFunctions
    (entryOutput d i j ∘ firstPayload) (entryOutput d i j ∘ secondPayload))

theorem bitPolyTime_addOutput (d : ℕ) : BitPolyTime (addOutput d) :=
  bitPolyTime_matrixAssemble d _ (fun i j => bitPolyTime_addPairFunctions
    ((bitPolyTime_entryOutput d i j).comp bitPolyTime_firstPayload)
    ((bitPolyTime_entryOutput d i j).comp bitPolyTime_secondPayload))

theorem addOutput_formula (d : ℕ) (bits : Binary) :
    addOutput d bits = (matrixCodec d).put (rawMatrix d (firstPayload bits)+rawMatrix d (secondPayload bits)) := by
  apply matrixAssemble_formula
  intro i j
  simp only [addPairFunctions_formula,Function.comp_apply,entryOutput_formula,
    BinaryComplexFixedPrecisionIteration.rawNumerator_put,Matrix.add_apply]

theorem addOutput_on_encoded {d : ℕ} (A B : Data d) :
    addOutput d (pack ((matrixCodec d).put A) ((matrixCodec d).put B)) = (matrixCodec d).put (A+B) := by
  simp only [addOutput_formula,firstPayload_pack,secondPayload_pack,rawMatrix_put]

def subtractOutput (d : ℕ) (bits : Binary) : Binary :=
  addOutput d (pack (firstPayload bits) (negateOutput d (secondPayload bits)))

theorem bitPolyTime_subtractOutput (d : ℕ) : BitPolyTime (subtractOutput d) := by
  unfold subtractOutput
  simpa only [Function.comp_def,pack,binaryCodec] using (bitPolyTime_addOutput d).comp
    (bitPolyTime_firstPayload.pair ((bitPolyTime_negateOutput d).comp bitPolyTime_secondPayload))

theorem subtractOutput_formula (d : ℕ) (bits : Binary) :
    subtractOutput d bits = (matrixCodec d).put (rawMatrix d (firstPayload bits)-rawMatrix d (secondPayload bits)) := by
  simp only [subtractOutput,addOutput_formula,firstPayload_pack,secondPayload_pack,
    negateOutput_formula,rawMatrix_put,sub_eq_add_neg]

theorem subtractOutput_on_encoded {d : ℕ} (A B : Data d) :
    subtractOutput d (pack ((matrixCodec d).put A) ((matrixCodec d).put B)) = (matrixCodec d).put (A-B) := by
  simp only [subtractOutput_formula,firstPayload_pack,secondPayload_pack,rawMatrix_put]

theorem matrixValue_negate {d : ℕ} (A : Data d) (m : ℕ) :
    matrixValue (-A) m = -matrixValue A m := by
  ext i j
  change value (-(A i j)) m = -value (A i j) m
  have h := value_add (A i j) (-(A i j)) m
  simp only [add_neg_cancel,value_zero] at h
  exact eq_neg_of_add_eq_zero_right h.symm

theorem matrixValue_add {d : ℕ} (A B : Data d) (m : ℕ) :
    matrixValue (A+B) m = matrixValue A m+matrixValue B m := by
  ext i j
  exact value_add (A i j) (B i j) m

theorem matrixValue_subtract {d : ℕ} (A B : Data d) (m : ℕ) :
    matrixValue (A-B) m = matrixValue A m-matrixValue B m := by
  rw [sub_eq_add_neg,matrixValue_add,matrixValue_negate,sub_eq_add_neg]

def divideData {d : ℕ} (A : Data d) (j m : ℕ) : Data d :=
  if j=0 then 0 else fun a b => BinaryProductEndpoint.roundPair (A a b) (j*2^m) m

def divideDenominator (bits : Binary) : Binary :=
  BinaryNaturalMultiplication.productPayload
    (pack (rightField bits) (BinaryNaturalPower.powerPayload (pack (encodeNat 2) (clockField bits))))

theorem bitPolyTime_divideDenominator : BitPolyTime divideDenominator := by
  unfold divideDenominator
  simpa only [Function.comp_def,pack,binaryCodec] using BinaryNaturalMultiplication.bitPolyTime_productPayload.comp
    (bitPolyTime_rightField.pair (BinaryNaturalPower.bitPolyTime_powerPayload.comp
      ((bitPolyTime_const (encodeNat 2)).pair bitPolyTime_clockField)))

def divideEntry (d : ℕ) (a b : Fin d) (bits : Binary) : Binary :=
  BinaryProductEndpoint.roundPairOutput
    (pack (pack (clockField bits) (divideDenominator bits)) (entryOutput d a b (leftField bits)))

theorem bitPolyTime_divideEntry (d : ℕ) (a b : Fin d) : BitPolyTime (divideEntry d a b) := by
  unfold divideEntry
  simpa only [Function.comp_def,pack,binaryCodec] using BinaryProductEndpoint.bitPolyTime_roundPairOutput.comp
    ((bitPolyTime_clockField.pair bitPolyTime_divideDenominator).pair
      ((bitPolyTime_entryOutput d a b).comp bitPolyTime_leftField))

def divideOutput (d : ℕ) (bits : Binary) : Binary :=
  if decodeNat (rightField bits)=0 then (matrixCodec d).put 0
  else matrixAssemble d (divideEntry d) bits

theorem bitPolyTime_divideOutput (d : ℕ) : BitPolyTime (divideOutput d) := by
  have hz := (BinaryConditionalMachine.bitPolyTime_natPayloadEq_fixed 0).comp bitPolyTime_rightField
  unfold divideOutput
  simpa only [Function.comp_def] using hz.ite (bitPolyTime_const ((matrixCodec d).put 0))
    (bitPolyTime_matrixAssemble d _ (fun a b => bitPolyTime_divideEntry d a b))

theorem divideDenominator_formula (bits : Binary) :
    divideDenominator bits = encodeNat (decodeNat (rightField bits)*2^(clockField bits).length) := by
  simp only [divideDenominator,productPayload_pack,BinaryNaturalPower.powerPayload_formula,
    firstPayload_pack,secondPayload_pack,decode_encodeNat]

theorem divideOutput_formula (d : ℕ) (bits : Binary) :
    divideOutput d bits = (matrixCodec d).put
      (divideData (rawMatrix d (leftField bits)) (decodeNat (rightField bits)) (clockField bits).length) := by
  unfold divideOutput divideData
  split_ifs with hj
  · rfl
  · apply matrixAssemble_formula
    intro a b
    rw [divideEntry,divideDenominator_formula,entryOutput_formula]
    exact BinaryProductEndpoint.roundPairOutput_encoded _ _ _ (Nat.mul_pos (Nat.pos_of_ne_zero hj) (by positivity))

theorem divideOutput_on_encoded {d : ℕ} (A : Data d) (j : ℕ) (clock : Binary) :
    divideOutput d (request clock ((matrixCodec d).put A) (encodeNat j)) =
      (matrixCodec d).put (divideData A j clock.length) := by
  simp only [divideOutput_formula,request,clockField,leftField,rightField,firstPayload_pack,
    secondPayload_pack,decode_encodeNat,rawMatrix_put]

theorem rationalPairValue_divide (a : Numerator) (j m : ℕ) :
    ProductSimulationError.rationalPairValue a (j*2^m) = value a m/(j:ℂ) := by
  change _ = value a m/((j:ℝ):ℂ)
  apply Complex.ext <;>
    simp only [ProductSimulationError.rationalPairValue_re,ProductSimulationError.rationalPairValue_im,
      Complex.div_ofReal_re,Complex.div_ofReal_im,value_re,value_im,
      BinaryDyadicFixedPrecision.fixedValue,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] <;> ring

theorem divideData_entry_error {d : ℕ} (A : Data d) (j m : ℕ) (hj : 0<j) (a b : Fin d) :
    ‖matrixValue (divideData A j m) m a b-matrixValue A m a b/(j:ℂ)‖ ≤ 2/(2:ℝ)^m := by
  have h := ProductSimulationError.roundedPair_error (A a b) (j*2^m) m
    (Nat.mul_pos hj (by positivity))
  rw [rationalPairValue_divide] at h
  simpa only [matrixValue,divideData,ne_of_gt hj,ite_false,BinaryProductEndpoint.roundPair,
    ProductSimulationError.roundedPair] using h

theorem divideData_operator_error {d : ℕ} (A : Data d) (j m : ℕ) (hj : 0<j) :
    NativeLocalMatrixLog.operatorNorm
      (matrixValue (divideData A j m) m-(j:ℂ)⁻¹ • matrixValue A m) ≤
      2*(d:ℝ)^2/(2:ℝ)^m := by
  have h := NativeFixedMatrixEntryError.operatorNorm_sub_le_of_fin_entries d
    (matrixValue (divideData A j m) m) ((j:ℂ)⁻¹ • matrixValue A m)
    (2/(2:ℝ)^m) (fun a b => by
      simpa only [Matrix.smul_apply,smul_eq_mul,div_eq_mul_inv,mul_comm] using divideData_entry_error A j m hj a b)
  apply h.trans_eq
  ring

end
end AdditiveDichotomyRebuild.BinaryFixedComplexMatrix
