import AdditiveDichotomyRebuild.BinaryFixedComplexMatrixInverseMachine
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Exact accepted and raw-input semantics for the actual fixed-matrix
inverse program.  Zero determinants have the total zero output.  Every
other entry is the existing toward-zero rational numerator rounding at
one physically supplied common exponent. -/
namespace AdditiveDichotomyRebuild.BinaryFixedComplexMatrixInverse

open ComputationalBitModel Computability BinaryIntegerArithmetic BinaryIntegerPolynomial
open BinaryBlockDecoderMachine BinarySecondBlockDecoder
open BinaryComplexFixedPrecision (Numerator pairCodec rawNumerator)
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)
noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

def inverseData {d : ℕ} (A : BinaryFixedComplexMatrix.Data d) (m M : ℕ) :
    BinaryFixedComplexMatrix.Data d := fun i j =>
  if inverseDenominator A = 0 then (0,0)
  else BinaryProductEndpoint.roundPair (inverseNumerator A m i j) (inverseDenominator A) M

theorem determinantOutput_formula (d : ℕ) (bits : Binary) :
    determinantOutput d bits = BinaryComplexRationalArithmetic.codec.put
      (detData (BinaryFixedComplexMatrix.rawMatrix d bits)) :=
  expressionOutput_formula _ _

theorem adjugateEntryOutput_formula {d : ℕ} (i j : Fin d) (bits : Binary) :
    adjugateEntryOutput i j bits = BinaryComplexRationalArithmetic.codec.put
      (adjData (BinaryFixedComplexMatrix.rawMatrix d bits) i j) :=
  expressionOutput_formula _ _

theorem adjugateOutput_formula (d : ℕ) (bits : Binary) :
    adjugateOutput d bits = (BinaryFixedComplexMatrix.matrixCodec d).put
      (fun i j => ((adjData (BinaryFixedComplexMatrix.rawMatrix d bits) i j).1,
        (adjData (BinaryFixedComplexMatrix.rawMatrix d bits) i j).2.1)) := by
  apply BinaryFixedComplexMatrix.matrixAssemble_formula
  intro i j
  simp only [Function.comp_apply, BinaryMixtureRatio.pairOutput_formula,
    adjugateEntryOutput_formula, BinaryMixtureRatio.rawNumerator_rationalCodec_put]

theorem determinantField_formula (d : ℕ) (bits : Binary) :
    determinantField d bits = BinaryComplexRationalArithmetic.codec.put
      (detData (BinaryFixedComplexMatrix.rawMatrix d (matrixField bits))) :=
  determinantOutput_formula _ _

theorem adjugateField_formula {d : ℕ} (i j : Fin d) (bits : Binary) :
    adjugateField i j bits = BinaryComplexRationalArithmetic.codec.put
      (adjData (BinaryFixedComplexMatrix.rawMatrix d (matrixField bits)) i j) :=
  adjugateEntryOutput_formula _ _ _

theorem sourceScaleInteger_formula (bits : Binary) :
    sourceScaleInteger bits = integerCodec.put ((2 : ℤ) ^ (sourceClock bits).length) := by
  simp only [sourceScaleInteger, normalizePair_pack, BinaryNaturalPower.powerPayload_formula,
    firstPayload_pack, secondPayload_pack, decode_encodeNat, Nat.cast_pow, Nat.cast_ofNat,
    Int.natCast_zero, sub_zero]

theorem productField_formula {d : ℕ} (i j : Fin d) (bits : Binary) :
    productField i j bits = BinaryComplexRationalArithmetic.codec.put
      (BinaryComplexRationalArithmetic.multiplyData
        (adjData (BinaryFixedComplexMatrix.rawMatrix d (matrixField bits)) i j)
        (BinaryComplexRationalArithmetic.conjugateData
          (detData (BinaryFixedComplexMatrix.rawMatrix d (matrixField bits))))) := by
  apply BinaryMixtureRatio.productFields_exact
  · exact adjugateField_formula _ _ _
  · exact BinaryMixtureRatio.conjugateField_exact _ _ _ (determinantField_formula _ _)

theorem partsValue_rational_put (a : BinaryComplexRationalArithmetic.Data) :
    partsValue (BinaryComplexRationalArithmetic.codec.put a) = a.1 :=
  congrArg Prod.fst (BinaryComplexRationalArithmetic.rawData_codec_put a)

theorem partsValue_afterInteger_rational_put (a : BinaryComplexRationalArithmetic.Data) :
    partsValue (afterInteger (BinaryComplexRationalArithmetic.codec.put a)) = a.2.1 :=
  congrArg (fun q : BinaryComplexRationalArithmetic.Data => q.2.1)
    (BinaryComplexRationalArithmetic.rawData_codec_put a)

theorem numeratorOutput_formula {d : ℕ} (i j : Fin d) (bits : Binary) :
    numeratorOutput i j bits = pairCodec.put
      (inverseNumerator (BinaryFixedComplexMatrix.rawMatrix d (matrixField bits))
        (sourceClock bits).length i j) := by
  simp only [numeratorOutput, multiplyFunctions_formula, productField_formula,
    sourceScaleInteger_formula, partsValue_rational_put, Function.comp_apply,
    partsValue_afterInteger_rational_put, partsValue_integerCodec_put,
    inverseNumerator, pairCodec, Codec.pair]

theorem denominatorOutput_formula (d : ℕ) (bits : Binary) :
    denominatorOutput d bits = encodeNat
      (inverseDenominator (BinaryFixedComplexMatrix.rawMatrix d (matrixField bits))) := by
  simp only [denominatorOutput, Function.comp_apply, determinantField_formula,
    BinaryComplexRationalArithmetic.normSqReal, addFunctions_formula, multiplyFunctions_formula,
    id_eq, partsValue_rational_put, partsValue_afterInteger_rational_put,
    RationalToDyadic.magnitudePayload_formula, partsValue_integerCodec_put,
    inverseDenominator, pow_two]

/-- The entry formula holds on every raw bitstring. -/
theorem inverseEntryOutput_formula {d : ℕ} (i j : Fin d) (bits : Binary) :
    inverseEntryOutput i j bits = pairCodec.put
      (inverseData (BinaryFixedComplexMatrix.rawMatrix d (matrixField bits))
        (sourceClock bits).length (precisionClock bits).length i j) := by
  rw [inverseEntryOutput, denominatorOutput_formula, decode_encodeNat]
  by_cases hd : inverseDenominator (BinaryFixedComplexMatrix.rawMatrix d (matrixField bits)) = 0
  · simp only [hd, ite_true, inverseData]
  · simp only [hd, ite_false, inverseData]
    rw [nonzeroEntryOutput, denominatorOutput_formula, numeratorOutput_formula]
    exact BinaryProductEndpoint.roundPairOutput_encoded _ _ _ (Nat.pos_of_ne_zero hd)

/-- All raw inputs produce a canonical matrix record at the requested
common output precision. -/
theorem output_formula (d : ℕ) (bits : Binary) :
    output d bits = (BinaryFixedComplexMatrix.matrixCodec d).put
      (inverseData (BinaryFixedComplexMatrix.rawMatrix d (matrixField bits))
        (sourceClock bits).length (precisionClock bits).length) := by
  apply BinaryFixedComplexMatrix.matrixAssemble_formula
  intro i j
  exact inverseEntryOutput_formula _ _ _

theorem output_on_encoded {d : ℕ} (A : BinaryFixedComplexMatrix.Data d)
    (inputClock outputClock : Binary) :
    output d (request inputClock outputClock ((BinaryFixedComplexMatrix.matrixCodec d).put A)) =
      (BinaryFixedComplexMatrix.matrixCodec d).put
        (inverseData A inputClock.length outputClock.length) := by
  simp only [output_formula, request, sourceClock, precisionClock, matrixField,
    firstPayload_pack, secondPayload_pack, BinaryFixedComplexMatrix.rawMatrix_put]

theorem output_decodes (d : ℕ) (bits : Binary) :
    (BinaryFixedComplexMatrix.matrixCodec d).decode (output d bits) = some
      (inverseData (BinaryFixedComplexMatrix.rawMatrix d (matrixField bits))
        (sourceClock bits).length (precisionClock bits).length) := by
  rw [output_formula, Codec.decode_put]

theorem inverseData_of_zero {d : ℕ} (A : BinaryFixedComplexMatrix.Data d) (m M : ℕ)
    (h : inverseDenominator A = 0) : inverseData A m M = 0 := by
  funext i j
  simp only [inverseData, h, ite_true, Matrix.zero_apply]
  rfl

/-- The only numerical error of the quotient program is the existing
two-coordinate rational rounding error. -/
theorem inverseData_entry_error {d : ℕ} (A : BinaryFixedComplexMatrix.Data d) (m M : ℕ)
    (hden : 0 < inverseDenominator A) (i j : Fin d) :
    ‖BinaryFixedComplexMatrix.matrixValue (inverseData A m M) M i j -
      (2 : ℂ)^m * Matrix.adjugate (rawMatrixValue A) i j / Matrix.det (rawMatrixValue A)‖ ≤
      2 / (2 : ℝ)^M := by
  have h := ProductSimulationError.roundedPair_error
    (inverseNumerator A m i j) (inverseDenominator A) M hden
  rw [inverseQuotient_value A m i j hden] at h
  simpa only [BinaryFixedComplexMatrix.matrixValue, inverseData,
    ne_of_gt hden, ite_false, BinaryProductEndpoint.roundPair,
    ProductSimulationError.roundedPair] using h

theorem inverseData_entry_error_of_det_ne_zero {d : ℕ}
    (A : BinaryFixedComplexMatrix.Data d) (m M : ℕ)
    (hdet : Matrix.det (rawMatrixValue A) ≠ 0) (i j : Fin d) :
    ‖BinaryFixedComplexMatrix.matrixValue (inverseData A m M) M i j -
      (2 : ℂ)^m * Matrix.adjugate (rawMatrixValue A) i j / Matrix.det (rawMatrixValue A)‖ ≤
      2 / (2 : ℝ)^M := by
  apply inverseData_entry_error A m M _ i j
  exact Nat.pos_of_ne_zero (fun h => hdet ((inverseDenominator_eq_zero_iff A).mp h))

theorem output_zero_on_encoded {d : ℕ} (A : BinaryFixedComplexMatrix.Data d)
    (inputClock outputClock : Binary) (hdet : Matrix.det (rawMatrixValue A) = 0) :
    output d (request inputClock outputClock ((BinaryFixedComplexMatrix.matrixCodec d).put A)) =
      (BinaryFixedComplexMatrix.matrixCodec d).put 0 := by
  rw [output_on_encoded, inverseData_of_zero A inputClock.length outputClock.length
    ((inverseDenominator_eq_zero_iff A).mpr hdet)]

theorem matrixValue_eq_scaledRaw {d : ℕ} (A : BinaryFixedComplexMatrix.Data d) (m : ℕ) :
    BinaryFixedComplexMatrix.matrixValue A m = ((2 : ℂ)^m)⁻¹ • rawMatrixValue A := by
  ext i j
  change BinaryComplexFixedPrecision.value (A i j) m =
    ((2 : ℂ)^m)⁻¹ * BinaryMixtureRatio.rawValue (A i j)
  rw [BinaryMixtureRatio.scaled_value]
  have hs : (((2 : ℝ)^m : ℝ) : ℂ) = (2 : ℂ)^m := by push_cast; rfl
  rw [hs]
  ring

theorem raw_det_ne_zero_of_matrixValue_det_ne_zero {d : ℕ}
    (A : BinaryFixedComplexMatrix.Data d) (m : ℕ)
    (h : Matrix.det (BinaryFixedComplexMatrix.matrixValue A m) ≠ 0) :
    Matrix.det (rawMatrixValue A) ≠ 0 := by
  intro hz
  apply h
  rw [matrixValue_eq_scaledRaw, Matrix.det_smul, hz, mul_zero]

/-- The exact rational target is the usual Mathlib matrix inverse of
the decoded source dyadic matrix. -/
theorem matrixValue_inverse_entry {d : ℕ} (A : BinaryFixedComplexMatrix.Data d) (m : ℕ)
    (hdet : Matrix.det (rawMatrixValue A) ≠ 0) (i j : Fin d) :
    (BinaryFixedComplexMatrix.matrixValue A m)⁻¹ i j =
      (2 : ℂ)^m * Matrix.adjugate (rawMatrixValue A) i j / Matrix.det (rawMatrixValue A) := by
  have hs : ((2 : ℂ)^m)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero m (by norm_num))
  let : Invertible (((2 : ℂ)^m)⁻¹) := invertibleOfNonzero hs
  rw [matrixValue_eq_scaledRaw,
    Matrix.inv_smul (rawMatrixValue A) (((2 : ℂ)^m)⁻¹) (isUnit_iff_ne_zero.mpr hdet)]
  simp only [invOf_eq_inv, inv_inv, Matrix.smul_apply, smul_eq_mul,
    Matrix.inv_def, Ring.inverse_eq_inv]
  ring

theorem inverseData_entry_error_inverse {d : ℕ} (A : BinaryFixedComplexMatrix.Data d)
    (m M : ℕ) (hdet : Matrix.det (BinaryFixedComplexMatrix.matrixValue A m) ≠ 0)
    (i j : Fin d) :
    ‖BinaryFixedComplexMatrix.matrixValue (inverseData A m M) M i j -
      (BinaryFixedComplexMatrix.matrixValue A m)⁻¹ i j‖ ≤ 2 / (2 : ℝ)^M := by
  have hr := raw_det_ne_zero_of_matrixValue_det_ne_zero A m hdet
  rw [matrixValue_inverse_entry A m hr]
  exact inverseData_entry_error_of_det_ne_zero A m M hr i j

theorem inverseData_operator_error {d : ℕ} (A : BinaryFixedComplexMatrix.Data d) (m M : ℕ)
    (hdet : Matrix.det (BinaryFixedComplexMatrix.matrixValue A m) ≠ 0) :
    NativeLocalMatrixLog.operatorNorm
      (BinaryFixedComplexMatrix.matrixValue (inverseData A m M) M -
        (BinaryFixedComplexMatrix.matrixValue A m)⁻¹) ≤ 2*(d : ℝ)^2 / (2 : ℝ)^M := by
  have h := NativeFixedMatrixEntryError.operatorNorm_sub_le_of_fin_entries d
    (BinaryFixedComplexMatrix.matrixValue (inverseData A m M) M)
    (BinaryFixedComplexMatrix.matrixValue A m)⁻¹ (2 / (2 : ℝ)^M)
    (inverseData_entry_error_inverse A m M hdet)
  apply h.trans_eq
  ring

end
end AdditiveDichotomyRebuild.BinaryFixedComplexMatrixInverse
