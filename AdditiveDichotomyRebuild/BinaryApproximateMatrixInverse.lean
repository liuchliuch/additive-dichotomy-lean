import AdditiveDichotomyRebuild.BinaryApproximateMatrixInversePrecision
import AdditiveDichotomyRebuild.BinaryFixedComplexMatrixInverseCorrectness
import AdditiveDichotomyRebuild.BinarySuffixMachine

/-! Actual composition of a verified fixed-matrix approximation program
with the fixed-matrix inverse machine.  The fixed perturbation shift is
selected internally from the actual nonsingular target matrix. -/
namespace AdditiveDichotomyRebuild.BinaryApproximateMatrixInverse

open ComputationalBitModel NativeLocalMatrixLog BinaryFixedComplexMatrix
open BinaryNaturalPower (pack)
open BinaryNaturalDivision (bitPolyTime_const)
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {d : ℕ}

def shiftedInput (A : Matrix (Fin d) (Fin d) ℂ) (hA : A.det ≠ 0) (bits : Binary) : Binary :=
  bits ++ List.replicate (shiftConstant A hA) true

def outputClock (d : ℕ) (bits : Binary) : Binary :=
  bits ++ List.replicate (FixedMatrixLogPrecision.coefficientExponent d + 2) true

@[simp] theorem shiftedInput_length (A : Matrix (Fin d) (Fin d) ℂ) (hA : A.det ≠ 0)
    (bits : Binary) : (shiftedInput A hA bits).length = bits.length + shiftConstant A hA := by
  simp only [shiftedInput, List.length_append, List.length_replicate]

@[simp] theorem outputClock_length (d : ℕ) (bits : Binary) :
    (outputClock d bits).length = bits.length + FixedMatrixLogPrecision.coefficientExponent d + 2 := by
  simp only [outputClock, List.length_append, List.length_replicate, Nat.add_assoc]

theorem bitPolyTime_shiftedInput (A : Matrix (Fin d) (Fin d) ℂ) (hA : A.det ≠ 0) :
    BitPolyTime (shiftedInput A hA) := BinarySuffixMachine.bitPolyTime_append_fixed _

theorem bitPolyTime_outputClock (d : ℕ) : BitPolyTime (outputClock d) :=
  BinarySuffixMachine.bitPolyTime_append_fixed _

def inverseRequest (A : Matrix (Fin d) (Fin d) ℂ) (hA : A.det ≠ 0)
    (approx inClock : Binary → Binary) (bits : Binary) : Binary :=
  BinaryFixedComplexMatrixInverse.request (inClock (shiftedInput A hA bits))
    (outputClock d bits) (approx (shiftedInput A hA bits))

theorem bitPolyTime_inverseRequest (A : Matrix (Fin d) (Fin d) ℂ) (hA : A.det ≠ 0)
    {approx inClock : Binary → Binary} (ha : BitPolyTime approx) (hc : BitPolyTime inClock) :
    BitPolyTime (inverseRequest A hA approx inClock) := by
  unfold inverseRequest
  simpa only [BinaryFixedComplexMatrixInverse.request, pack, binaryCodec, Function.comp_def] using
    (hc.comp (bitPolyTime_shiftedInput A hA)).pair
      ((bitPolyTime_outputClock d).pair (ha.comp (bitPolyTime_shiftedInput A hA)))

def output (A : Matrix (Fin d) (Fin d) ℂ) (hA : A.det ≠ 0)
    (approx inClock : Binary → Binary) : Binary → Binary :=
  BinaryFixedComplexMatrixInverse.output d ∘ inverseRequest A hA approx inClock

/-- One actual polynomial bound holds on all raw input words. -/
theorem bitPolyTime_output (A : Matrix (Fin d) (Fin d) ℂ) (hA : A.det ≠ 0)
    {approx inClock : Binary → Binary} (ha : BitPolyTime approx) (hc : BitPolyTime inClock) :
    BitPolyTime (output A hA approx inClock) :=
  (BinaryFixedComplexMatrixInverse.bitPolyTime_output d).comp
    (bitPolyTime_inverseRequest A hA ha hc)

def data (A : Matrix (Fin d) (Fin d) ℂ) (hA : A.det ≠ 0)
    (approx inClock : Binary → Binary) (bits : Binary) : Data d :=
  BinaryFixedComplexMatrixInverse.inverseData
    (rawMatrix d (approx (shiftedInput A hA bits)))
    (inClock (shiftedInput A hA bits)).length (outputClock d bits).length

theorem output_encoded (A : Matrix (Fin d) (Fin d) ℂ) (hA : A.det ≠ 0)
    (approx inClock : Binary → Binary) (bits : Binary) :
    output A hA approx inClock bits = (matrixCodec d).put (data A hA approx inClock bits) := by
  simp only [output, Function.comp_apply, inverseRequest,
    BinaryFixedComplexMatrixInverse.output_formula, BinaryFixedComplexMatrixInverse.request,
    BinaryFixedComplexMatrixInverse.matrixField, BinaryFixedComplexMatrixInverse.sourceClock,
    BinaryFixedComplexMatrixInverse.precisionClock, BinaryNaturalPower.firstPayload_pack,
    BinaryNaturalPower.secondPayload_pack, data]

/-- The premise is the semantic theorem of the approximation program
being composed.  Radius, Lipschitz and denominator certificates are all
constructed internally from `A`. -/
theorem output_correct (A : Matrix (Fin d) (Fin d) ℂ) (hA : A.det ≠ 0)
    (approx inClock : Binary → Binary)
    (hsem : ∀ bits : Binary, ∃ B : Data d,
      approx bits = (matrixCodec d).put B ∧
      operatorNorm (matrixValue B (inClock bits).length - A) ≤ (2 : ℝ)^(-(bits.length : ℤ)))
    (bits : Binary) :
    ∃ R : Data d, output A hA approx inClock bits = (matrixCodec d).put R ∧
      operatorNorm (matrixValue R
        (bits.length + FixedMatrixLogPrecision.coefficientExponent d + 2) - A⁻¹) ≤
          (2 : ℝ)^(-(bits.length : ℤ)) := by
  obtain ⟨B, hB, he⟩ := hsem (shiftedInput A hA bits)
  have he' : operatorNorm (matrixValue B (inClock (shiftedInput A hA bits)).length - A) ≤
      FixedMatrixLogPrecision.δ (bits.length + shiftConstant A hA) := by
    simpa only [FixedMatrixLogPrecision.δ_eq_zpow, shiftedInput_length] using he
  obtain ⟨hdetB, hinv⟩ := inverse_error_of_shifted_approximation A hA bits.length
    (matrixValue B (inClock (shiftedInput A hA bits)).length) he'
  let R := BinaryFixedComplexMatrixInverse.inverseData B
    (inClock (shiftedInput A hA bits)).length (outputClock d bits).length
  refine ⟨R, ?_, ?_⟩
  · simp only [output, Function.comp_apply, inverseRequest, hB,
      BinaryFixedComplexMatrixInverse.output_on_encoded, R]
  · have hr := BinaryFixedComplexMatrixInverse.inverseData_operator_error B
      (inClock (shiftedInput A hA bits)).length (outputClock d bits).length hdetB
    have hr' : operatorNorm (matrixValue R (outputClock d bits).length -
        (matrixValue B (inClock (shiftedInput A hA bits)).length)⁻¹) ≤
        FixedMatrixLogPrecision.δ bits.length / 4 := by
      exact hr.trans (by simpa only [outputClock_length] using rounding_precision d bits.length)
    have ht := norm_sub_le_norm_sub_add_norm_sub
      (matrixValue R (outputClock d bits).length)
      (matrixValue B (inClock (shiftedInput A hA bits)).length)⁻¹ A⁻¹
    have ht' : operatorNorm (matrixValue R (outputClock d bits).length - A⁻¹) ≤
        FixedMatrixLogPrecision.δ bits.length := by
      simp only [← operatorNorm_eq] at ht
      have hp : 0 ≤ FixedMatrixLogPrecision.δ bits.length := by
        unfold FixedMatrixLogPrecision.δ
        positivity
      linarith
    simpa only [outputClock_length, FixedMatrixLogPrecision.δ_eq_zpow] using ht'

/-- The output uses a known common physical precision and is always a
canonical decodable matrix record. -/
theorem output_decodes (A : Matrix (Fin d) (Fin d) ℂ) (hA : A.det ≠ 0)
    (approx inClock : Binary → Binary) (bits : Binary) :
    (matrixCodec d).decode (output A hA approx inClock bits) =
      some (data A hA approx inClock bits) := by
  rw [output_encoded, Codec.decode_put]

end
end AdditiveDichotomyRebuild.BinaryApproximateMatrixInverse
