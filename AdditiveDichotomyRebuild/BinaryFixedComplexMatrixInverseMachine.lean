import AdditiveDichotomyRebuild.BinaryFixedComplexMatrixInverseData
import AdditiveDichotomyRebuild.BinaryConditionalMachineLookup

/-! Fixed arithmetic expressions are compiled to the existing signed and
complex-rational machines.  The two clocks are physical input words: one
records the input exponent, and the other the common output exponent.
There is no loop driven by a decoded denominator or matrix entry. -/
namespace AdditiveDichotomyRebuild.BinaryFixedComplexMatrixInverse

open ComputationalBitModel Computability BinaryIntegerArithmetic BinaryIntegerPolynomial
open BinaryBlockDecoderMachine BinarySecondBlockDecoder
open BinaryComplexFixedPrecision (Numerator pairCodec rawNumerator)
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)
open BinaryNaturalDivision (bitPolyTime_const)
noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

def expressionOutput {d : ℕ} : Expr d → Binary → Binary
  | .constant a => fun _ => BinaryComplexRationalArithmetic.codec.put (BinaryMixtureRatio.bareData a)
  | .entry i j => BinaryMixtureRatio.bareOutput ∘ BinaryFixedComplexMatrix.entryOutput d i j
  | .add e f => fun bits => BinaryComplexRationalArithmetic.addOutput
      (expressionOutput e bits ++ expressionOutput f bits)
  | .multiply e f => fun bits => BinaryComplexRationalArithmetic.multiplyOutput
      (expressionOutput e bits ++ expressionOutput f bits)

theorem bitPolyTime_expressionOutput {d : ℕ} (e : Expr d) : BitPolyTime (expressionOutput e) := by
  induction e with
  | constant a => exact bitPolyTime_const _
  | entry i j =>
    exact BinaryMixtureRatio.bitPolyTime_bareOutput.comp
      (BinaryFixedComplexMatrix.bitPolyTime_entryOutput d i j)
  | add e f he hf =>
    simpa only [expressionOutput, Function.comp_def] using
      BinaryComplexRationalArithmetic.bitPolyTime_addOutput.comp (he.append hf)
  | multiply e f he hf =>
    simpa only [expressionOutput, Function.comp_def] using
      BinaryComplexRationalArithmetic.bitPolyTime_multiplyOutput.comp (he.append hf)

theorem expressionOutput_formula {d : ℕ} (e : Expr d) (bits : Binary) :
    expressionOutput e bits = BinaryComplexRationalArithmetic.codec.put
      (evalData (BinaryFixedComplexMatrix.rawMatrix d bits) e) := by
  induction e with
  | constant a => rfl
  | entry i j =>
    simp only [expressionOutput, Function.comp_apply, BinaryFixedComplexMatrix.entryOutput_formula,
      BinaryMixtureRatio.bareOutput_formula, BinaryComplexFixedPrecisionIteration.rawNumerator_put]
    rfl
  | add e f he hf =>
    change BinaryComplexRationalArithmetic.addOutput
      (expressionOutput e bits ++ expressionOutput f bits) = _
    rw [he, hf]
    exact BinaryComplexRationalArithmetic.addOutput_of_get
      (BinaryComplexRationalArithmetic.codec.get_put _ _)
      (by simpa using (BinaryComplexRationalArithmetic.codec.get_put
        (evalData (BinaryFixedComplexMatrix.rawMatrix d bits) f) []))
  | multiply e f he hf =>
    change BinaryComplexRationalArithmetic.multiplyOutput
      (expressionOutput e bits ++ expressionOutput f bits) = _
    rw [he, hf]
    exact BinaryComplexRationalArithmetic.multiplyOutput_of_get
      (BinaryComplexRationalArithmetic.codec.get_put _ _)
      (by simpa using (BinaryComplexRationalArithmetic.codec.get_put
        (evalData (BinaryFixedComplexMatrix.rawMatrix d bits) f) []))

def determinantOutput (d : ℕ) : Binary → Binary := expressionOutput (detExpr d)

def adjugateEntryOutput {d : ℕ} (i j : Fin d) : Binary → Binary := expressionOutput (adjExpr i j)

theorem bitPolyTime_determinantOutput (d : ℕ) : BitPolyTime (determinantOutput d) :=
  bitPolyTime_expressionOutput _

theorem bitPolyTime_adjugateEntryOutput {d : ℕ} (i j : Fin d) :
    BitPolyTime (adjugateEntryOutput i j) := bitPolyTime_expressionOutput _

def adjugateOutput (d : ℕ) : Binary → Binary :=
  BinaryFixedComplexMatrix.matrixAssemble d (fun i j =>
    BinaryMixtureRatio.pairOutput ∘ adjugateEntryOutput i j)

theorem bitPolyTime_adjugateOutput (d : ℕ) : BitPolyTime (adjugateOutput d) :=
  BinaryFixedComplexMatrix.bitPolyTime_matrixAssemble d _ (fun i j =>
    BinaryMixtureRatio.bitPolyTime_pairOutput.comp (bitPolyTime_adjugateEntryOutput i j))

def request (sourceClock precisionClock matrixWord : Binary) : Binary :=
  pack sourceClock (pack precisionClock matrixWord)

def sourceClock (bits : Binary) : Binary := firstPayload bits
def precisionClock (bits : Binary) : Binary := firstPayload (secondPayload bits)
def matrixField (bits : Binary) : Binary := secondPayload (secondPayload bits)

theorem bitPolyTime_sourceClock : BitPolyTime sourceClock := bitPolyTime_firstPayload
theorem bitPolyTime_precisionClock : BitPolyTime precisionClock :=
  bitPolyTime_firstPayload.comp bitPolyTime_secondPayload
theorem bitPolyTime_matrixField : BitPolyTime matrixField :=
  bitPolyTime_secondPayload.comp bitPolyTime_secondPayload

def determinantField (d : ℕ) : Binary → Binary := determinantOutput d ∘ matrixField
def adjugateField {d : ℕ} (i j : Fin d) : Binary → Binary := adjugateEntryOutput i j ∘ matrixField

theorem bitPolyTime_determinantField (d : ℕ) : BitPolyTime (determinantField d) :=
  (bitPolyTime_determinantOutput d).comp bitPolyTime_matrixField
theorem bitPolyTime_adjugateField {d : ℕ} (i j : Fin d) : BitPolyTime (adjugateField i j) :=
  (bitPolyTime_adjugateEntryOutput i j).comp bitPolyTime_matrixField

/-- Build `2^m` with the already verified unary-exponent natural machine. -/
def sourceScaleInteger (bits : Binary) : Binary :=
  normalizePair (pack (BinaryNaturalPower.powerPayload (pack (encodeNat 2) (sourceClock bits)))
    (encodeNat 0))

theorem bitPolyTime_sourceScaleInteger : BitPolyTime sourceScaleInteger := by
  unfold sourceScaleInteger
  simpa only [Function.comp_def, pack, binaryCodec] using bitPolyTime_normalizePair.comp
    ((BinaryNaturalPower.bitPolyTime_powerPayload.comp
      ((bitPolyTime_const (encodeNat 2)).pair bitPolyTime_sourceClock)).pair
      (bitPolyTime_const (encodeNat 0)))

def productField {d : ℕ} (i j : Fin d) : Binary → Binary :=
  BinaryMixtureRatio.productFields (adjugateField i j)
    (BinaryMixtureRatio.conjugateField (determinantField d))

theorem bitPolyTime_productField {d : ℕ} (i j : Fin d) : BitPolyTime (productField i j) :=
  BinaryMixtureRatio.bitPolyTime_productFields (bitPolyTime_adjugateField i j)
    (BinaryMixtureRatio.bitPolyTime_conjugateField (bitPolyTime_determinantField d))

def numeratorOutput {d : ℕ} (i j : Fin d) (bits : Binary) : Binary :=
  multiplyFunctions (productField i j) sourceScaleInteger bits ++
    multiplyFunctions (afterInteger ∘ productField i j) sourceScaleInteger bits

theorem bitPolyTime_numeratorOutput {d : ℕ} (i j : Fin d) :
    BitPolyTime (numeratorOutput i j) :=
  (bitPolyTime_multiplyFunctions (bitPolyTime_productField i j) bitPolyTime_sourceScaleInteger).append
    (bitPolyTime_multiplyFunctions (bitPolyTime_afterInteger.comp (bitPolyTime_productField i j))
      bitPolyTime_sourceScaleInteger)

def denominatorOutput (d : ℕ) : Binary → Binary :=
  RationalToDyadic.magnitudePayload ∘ BinaryComplexRationalArithmetic.normSqReal ∘ determinantField d

theorem bitPolyTime_denominatorOutput (d : ℕ) : BitPolyTime (denominatorOutput d) :=
  RationalToDyadic.bitPolyTime_magnitudePayload.comp
    (BinaryComplexRationalArithmetic.bitPolyTime_normSqReal.comp (bitPolyTime_determinantField d))

def nonzeroEntryOutput {d : ℕ} (i j : Fin d) (bits : Binary) : Binary :=
  BinaryProductEndpoint.roundPairOutput
    (pack (pack (precisionClock bits) (denominatorOutput d bits)) (numeratorOutput i j bits))

theorem bitPolyTime_nonzeroEntryOutput {d : ℕ} (i j : Fin d) :
    BitPolyTime (nonzeroEntryOutput i j) := by
  unfold nonzeroEntryOutput
  simpa only [Function.comp_def, pack, binaryCodec] using
    BinaryProductEndpoint.bitPolyTime_roundPairOutput.comp
      ((bitPolyTime_precisionClock.pair (bitPolyTime_denominatorOutput d)).pair
        (bitPolyTime_numeratorOutput i j))

def inverseEntryOutput {d : ℕ} (i j : Fin d) (bits : Binary) : Binary :=
  if decodeNat (denominatorOutput d bits) = 0 then pairCodec.put (0,0)
  else nonzeroEntryOutput i j bits

theorem bitPolyTime_inverseEntryOutput {d : ℕ} (i j : Fin d) :
    BitPolyTime (inverseEntryOutput i j) := by
  have ht := (BinaryConditionalMachine.bitPolyTime_natPayloadEq_fixed 0).comp
    (bitPolyTime_denominatorOutput d)
  unfold inverseEntryOutput
  simpa only [Function.comp_def] using ht.ite (bitPolyTime_const (pairCodec.put (0,0)))
    (bitPolyTime_nonzeroEntryOutput i j)

def output (d : ℕ) : Binary → Binary :=
  BinaryFixedComplexMatrix.matrixAssemble d (fun i j => inverseEntryOutput i j)

theorem bitPolyTime_output (d : ℕ) : BitPolyTime (output d) :=
  BinaryFixedComplexMatrix.bitPolyTime_matrixAssemble d _ (fun i j => bitPolyTime_inverseEntryOutput i j)

end
end AdditiveDichotomyRebuild.BinaryFixedComplexMatrixInverse
