import AdditiveDichotomyRebuild.BinaryFixedComplexMatrixRescale

/-! Exact multiplication of a dyadic matrix by a real dyadic numerator.
The exponents add, so this operation has no rounding error. -/
namespace AdditiveDichotomyRebuild.BinaryFixedComplexMatrix
open ComputationalBitModel BinaryIntegerArithmetic BinaryIntegerPolynomial
open BinaryBlockDecoderMachine BinarySecondBlockDecoder BinaryComplexFixedPrecision
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)
open BinaryDyadicFixedPrecision (fixedValue)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

def scalarData {d : ℕ} (z : ℤ) (A : Data d) : Data d :=
  fun i j => (z * (A i j).1,z * (A i j).2)

/-- The request is a pair of an integer word and a matrix word. -/
def scalarOutput (d : ℕ) : Binary → Binary :=
  matrixAssemble d (fun i j bits =>
    let entry := entryOutput d i j ∘ secondPayload
    multiplyFunctions firstPayload entry bits ++
      multiplyFunctions firstPayload (afterInteger ∘ entry) bits)

theorem bitPolyTime_scalarOutput (d : ℕ) : BitPolyTime (scalarOutput d) := by
  apply bitPolyTime_matrixAssemble
  intro i j
  have he := (bitPolyTime_entryOutput d i j).comp bitPolyTime_secondPayload
  exact (bitPolyTime_multiplyFunctions bitPolyTime_firstPayload he).append
    (bitPolyTime_multiplyFunctions bitPolyTime_firstPayload (bitPolyTime_afterInteger.comp he))

theorem scalarOutput_formula (d : ℕ) (bits : Binary) :
    scalarOutput d bits = (matrixCodec d).put
      (scalarData (partsValue (firstPayload bits)) (rawMatrix d (secondPayload bits))) := by
  apply matrixAssemble_formula
  intro i j
  simp only [scalarData,multiplyFunctions_formula,Function.comp_apply,entryOutput_formula]
  let a := rawMatrix d (secondPayload bits) i j
  have h := BinaryComplexFixedPrecisionIteration.rawNumerator_put a
  have h₁ := congrArg (fun u : Numerator => u.1) h
  have h₂ := congrArg (fun u : Numerator => u.2) h
  simp only [rawNumerator] at h₁ h₂
  rw [h₁,h₂]
  rfl

theorem scalarOutput_encoded {d : ℕ} (z : ℤ) (A : Data d) :
    scalarOutput d (pack (integerCodec.put z) ((matrixCodec d).put A)) =
      (matrixCodec d).put (scalarData z A) := by
  rw [scalarOutput_formula, firstPayload_pack, secondPayload_pack, partsValue_integerCodec_put,
    rawMatrix_put]

theorem matrixValue_scalarData {d : ℕ} (z : ℤ) (A : Data d) (e m : ℕ) :
    matrixValue (scalarData z A) (e+m) = fixedValue z e • matrixValue A m := by
  apply Matrix.ext
  intro i j
  apply Complex.ext <;>
    simp only [Matrix.smul_apply, Complex.real_smul, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      matrixValue, scalarData, value_re, value_im, fixedValue, pow_add, Int.cast_mul] <;>
    ring

end
end AdditiveDichotomyRebuild.BinaryFixedComplexMatrix
