import AdditiveDichotomyRebuild.BinaryAlgebraicComplexApproximation
import AdditiveDichotomyRebuild.BinaryDyadicModulusCoordinates
import AdditiveDichotomyRebuild.BinaryComplexFixedPrecisionCore

/-! Actual conversion of fixed algebraic complex approximations to a pair
of canonical signed integer numerators at one exact common precision. -/
namespace AdditiveDichotomyRebuild.BinaryAlgebraicComplexFixedPrecision

open ComputationalBitModel BinaryIntegerArithmetic
open BinaryAlgebraicComplexApproximation
open BinaryComplexFixedPrecision (Numerator pairCodec value)
open BinaryDyadicModulus (afterDyadic bitPolyTime_afterDyadic afterDyadic_accepted)
noncomputable section

def signedNumerator (d : ComputationalBitModel.Dyadic) : ℤ := signedValue d.1 d.2.1

def extractPair (bits : Binary) : Binary :=
  RationalToDyadic.normalizedNumerator bits ++ RationalToDyadic.normalizedNumerator (afterDyadic bits)

theorem bitPolyTime_extractPair : BitPolyTime extractPair := by
  unfold extractPair
  simpa only [Function.comp_def] using RationalToDyadic.bitPolyTime_normalizedNumerator.append
    (RationalToDyadic.bitPolyTime_normalizedNumerator.comp bitPolyTime_afterDyadic)

theorem normalizedNumerator_dyadic_accepted (bits tail : Binary) (d : ComputationalBitModel.Dyadic)
    (hd : dyadicCodec.get bits = some (d, tail)) :
    RationalToDyadic.normalizedNumerator bits = integerCodec.put (signedNumerator d) := by
  obtain ⟨rest, final, hs, hn, _⟩ := BinaryDyadicArithmetic.dyadicCodec_get_parts bits tail d hd
  have hsign := (signCodec_get_iff bits rest d.1).mpr hs
  have h := (partsValue_signMagnitude bits rest final d.1 d.2.1 hsign hn).1
  rw [RationalToDyadic.normalizedNumerator_formula, h]
  rfl

theorem extractPair_on_encoded (d : DyadicComplex) :
    extractPair (complexCodec.put d) = pairCodec.put (signedNumerator d.1, signedNumerator d.2) := by
  have ha := dyadicCodec.get_put d.1 (dyadicCodec.put d.2)
  have hb : dyadicCodec.get (dyadicCodec.put d.2) = some (d.2, []) := by
    simpa using dyadicCodec.get_put d.2 []
  change RationalToDyadic.normalizedNumerator (dyadicCodec.put d.1 ++ dyadicCodec.put d.2) ++
    RationalToDyadic.normalizedNumerator (afterDyadic (dyadicCodec.put d.1 ++ dyadicCodec.put d.2)) = _
  rw [normalizedNumerator_dyadic_accepted _ _ d.1 ha, afterDyadic_accepted _ _ d.1 ha,
    normalizedNumerator_dyadic_accepted _ _ d.2 hb]
  rfl

def coordinateDyadics (z : ℂ) (hz : IsAlgebraic ℚ z) (precision : ℕ) : DyadicComplex :=
  (BinaryAlgebraicApproximation.codeApproximation
    (AlgebraicFixedRootCode.fixedRealCode z.re (CollectiveConservation.algebraic_re hz)) (precision + 1),
   BinaryAlgebraicApproximation.codeApproximation
    (AlgebraicFixedRootCode.fixedRealCode z.im (CollectiveConservation.algebraic_im hz)) (precision + 1))

def commonNumerator (z : ℂ) (hz : IsAlgebraic ℚ z) (precision : ℕ) : Numerator :=
  (signedNumerator (coordinateDyadics z hz precision).1, signedNumerator (coordinateDyadics z hz precision).2)

theorem coordinateDyadics_exponents (z : ℂ) (hz : IsAlgebraic ℚ z) (precision : ℕ) :
    (coordinateDyadics z hz precision).1.2.2 = precision + 2 ∧
      (coordinateDyadics z hz precision).2.2.2 = precision + 2 := by
  constructor <;> rfl

theorem complexOutput_formula (z : ℂ) (hz : IsAlgebraic ℚ z) (bits : Binary) :
    complexOutput z hz bits = complexCodec.put (coordinateDyadics z hz bits.length) := by
  change BinaryAlgebraicApproximation.codeOutput
      (AlgebraicFixedRootCode.fixedRealCode z.re (CollectiveConservation.algebraic_re hz)) (bits ++ [true]) ++
    BinaryAlgebraicApproximation.codeOutput
      (AlgebraicFixedRootCode.fixedRealCode z.im (CollectiveConservation.algebraic_im hz)) (bits ++ [true]) = _
  rw [BinaryAlgebraicApproximation.codeOutput_formula, BinaryAlgebraicApproximation.codeOutput_formula]
  simp only [List.length_append, List.length_singleton]
  rfl

theorem signedNumerator_value (d : ComputationalBitModel.Dyadic) (precision : ℕ)
    (h : d.2.2 = precision) : BinaryDyadicFixedPrecision.fixedValue (signedNumerator d) precision = d.value := by
  simp only [BinaryDyadicFixedPrecision.fixedValue, signedNumerator,
    BinaryDyadicFixedPrecision.signedValue_real, ComputationalBitModel.Dyadic.value, h]

theorem commonNumerator_value (z : ℂ) (hz : IsAlgebraic ℚ z) (precision : ℕ) :
    value (commonNumerator z hz precision) (precision + 2) = complexValue (coordinateDyadics z hz precision) := by
  apply Complex.ext
  · simp only [BinaryComplexFixedPrecision.value_re, complexValue_re, commonNumerator]
    exact signedNumerator_value _ _ (coordinateDyadics_exponents z hz precision).1
  · simp only [BinaryComplexFixedPrecision.value_im, complexValue_im, commonNumerator]
    exact signedNumerator_value _ _ (coordinateDyadics_exponents z hz precision).2

theorem commonNumerator_error (z : ℂ) (hz : IsAlgebraic ℚ z) (bits : Binary) :
    ‖value (commonNumerator z hz bits.length) (bits.length + 2) - z‖ ≤
      (2 : ℝ) ^ (-(bits.length : ℤ)) := by
  obtain ⟨d, hd, he⟩ := complexOutput_correct_exact z hz bits
  have hd' : d = coordinateDyadics z hz bits.length :=
    complexCodec.put_injective (hd.symm.trans (complexOutput_formula z hz bits))
  rw [hd'] at he
  rw [commonNumerator_value]
  exact he

def pairOutput (z : ℂ) (hz : IsAlgebraic ℚ z) (bits : Binary) : Binary :=
  extractPair (complexOutput z hz bits)

theorem bitPolyTime_pairOutput (z : ℂ) (hz : IsAlgebraic ℚ z) : BitPolyTime (pairOutput z hz) := by
  unfold pairOutput
  simpa only [Function.comp_def] using bitPolyTime_extractPair.comp (bitPolyTime_complexOutput z hz)

theorem pairOutput_formula (z : ℂ) (hz : IsAlgebraic ℚ z) (bits : Binary) :
    pairOutput z hz bits = pairCodec.put (commonNumerator z hz bits.length) := by
  rw [pairOutput, complexOutput_formula, extractPair_on_encoded]
  rfl

theorem pairOutput_correct (z : ℂ) (hz : IsAlgebraic ℚ z) (bits : Binary) :
    ∃ a : Numerator, pairCodec.decode (pairOutput z hz bits) = some a ∧
      ‖value a (bits.length + 2) - z‖ ≤ (2 : ℝ) ^ (-(bits.length : ℤ)) := by
  refine ⟨commonNumerator z hz bits.length, ?_, commonNumerator_error z hz bits⟩
  rw [pairOutput_formula]
  exact pairCodec.decode_put _

end
end AdditiveDichotomyRebuild.BinaryAlgebraicComplexFixedPrecision
