import AdditiveDichotomyRebuild.BinaryNativeFiniteWordNetMachine
import AdditiveDichotomyRebuild.BinaryUnaryBoundedSearch
import AdditiveDichotomyRebuild.BinaryUnaryPolynomialClock
import AdditiveDichotomyRebuild.BinaryProductStateSizeClock
import AdditiveDichotomyRebuild.BinaryFixedComplexMatrixPowers
import AdditiveDichotomyRebuild.BinaryFiniteAlgebraicMatrixLog
import AdditiveDichotomyRebuild.NativeInversePlacement

/-! Search for a positive power of one original gate. The search measures
the integer L1 distance to the actual computed adjoint, and visits only
the polynomially many candidates enumerated by a physical unary clock. -/
namespace AdditiveDichotomyRebuild.PositiveNativeInverseSearch
open GateSemantics ComputationalBitModel Computability CollectiveConservation
open BinaryFixedComplexMatrix BinaryFiniteAlgebraicMatrixLog BinaryBlockDecoderMachine
open BinarySecondBlockDecoder PositiveNativeInverseApproximation
open BinaryNativeFiniteWordNet (matrixL1Data matrixL1Output bitPolyTime_matrixL1Output
  matrixL1Output_encoded)
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack productPayload_pack)
open BinaryNaturalDivision (bitPolyTime_const compareBlocks_pack)
open BinaryProductStateSize (repeatFixed repeatFixed_length bitPolyTime_repeatFixed)
open FixedMatrixLogPrecision (coefficientExponent)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable (G : GateLibrary) (g : Fin G.size)

abbrev nativeDimension := Fintype.card (Bits (G.arity g))

def target := indexedMatrix (G.matrix g)

theorem target_algebraic : AlgebraicMatrix (target G g) :=
  algebraic_indexedMatrix (G.matrix g) (G.algebraic g)

def scale (d : ℕ) : ℕ := 32 * (d ^ 2 + 1)

def trialPrecision (d r q : ℕ) : ℕ := q + scale d * r + coefficientExponent d

/-- The query has a unary accuracy word and a unary candidate index. -/
def trialClock (d : ℕ) (bits : Binary) : Binary :=
  secondPayload bits ++ repeatFixed (scale d) (firstPayload bits) ++
    List.replicate (coefficientExponent d) true

theorem bitPolyTime_trialClock (d : ℕ) : BitPolyTime (trialClock d) :=
  (bitPolyTime_secondPayload.append ((bitPolyTime_repeatFixed _).comp bitPolyTime_firstPayload)).append
    (bitPolyTime_const _)

@[simp] theorem trialClock_length (d : ℕ) (r q : Binary) :
    (trialClock d (pack r q)).length = trialPrecision d r.length q.length := by
  simp only [trialClock, trialPrecision, firstPayload_pack, secondPayload_pack, List.length_append,
    repeatFixed_length, List.length_replicate]

def workingClock (d : ℕ) (bits : Binary) : Binary := trialClock d bits ++ [true, true]

theorem bitPolyTime_workingClock (d : ℕ) : BitPolyTime (workingClock d) :=
  (bitPolyTime_trialClock d).append (bitPolyTime_const _)

@[simp] theorem workingClock_length (d : ℕ) (r q : Binary) :
    (workingClock d (pack r q)).length = trialPrecision d r.length q.length + 2 := by
  simp [workingClock]

def gateOutput (bits : Binary) : Binary :=
  BinaryFixedAlgebraicMatrix.fixedMatrixOutput (target G g) (target_algebraic G g)
    (trialClock (nativeDimension G g) bits)

theorem bitPolyTime_gateOutput : BitPolyTime (gateOutput G g) :=
  (BinaryFixedAlgebraicMatrix.bitPolyTime_fixedMatrixOutput _ _).comp (bitPolyTime_trialClock _)

def gateData (b : ℕ) : Data (nativeDimension G g) :=
  BinaryFixedAlgebraicMatrix.fixedMatrixData (target G g) (target_algebraic G g) b

@[simp] theorem gateOutput_query (r q : Binary) :
    gateOutput G g (pack r q) = (matrixCodec _).put
      (gateData G g (trialPrecision (nativeDimension G g) r.length q.length)) := by
  simp [gateOutput, BinaryFixedAlgebraicMatrix.fixedMatrixOutput_formula, gateData]

def trialPowerOutput (bits : Binary) : Binary :=
  powersOutput (nativeDimension G g)
    (request (workingClock (nativeDimension G g) bits) (gateOutput G g bits) (secondPayload bits))

theorem bitPolyTime_trialPowerOutput : BitPolyTime (trialPowerOutput G g) := by
  unfold trialPowerOutput
  simpa only [Function.comp_def, request, pack, binaryCodec] using
    (bitPolyTime_powersOutput (nativeDimension G g)).comp
      ((bitPolyTime_workingClock _).pair ((bitPolyTime_gateOutput G g).pair bitPolyTime_secondPayload))

def trialAdjointOutput (bits : Binary) : Binary :=
  adjointOutput (nativeDimension G g) (gateOutput G g bits)

theorem bitPolyTime_trialAdjointOutput : BitPolyTime (trialAdjointOutput G g) :=
  (bitPolyTime_adjointOutput _).comp (bitPolyTime_gateOutput G g)

def trialScoreOutput (bits : Binary) : Binary :=
  matrixL1Output (nativeDimension G g) (pack (trialPowerOutput G g bits) (trialAdjointOutput G g bits))

theorem bitPolyTime_trialScoreOutput : BitPolyTime (trialScoreOutput G g) := by
  unfold trialScoreOutput
  simpa only [Function.comp_def, pack, binaryCodec] using
    (bitPolyTime_matrixL1Output _).comp ((bitPolyTime_trialPowerOutput G g).pair (bitPolyTime_trialAdjointOutput G g))

def trialScore (r q : ℕ) : ℕ :=
  let b := trialPrecision (nativeDimension G g) r q
  matrixL1Data (powerData (gateData G g b) (b+2) q) (adjointData (gateData G g b))

@[simp] theorem trialScoreOutput_query (r q : Binary) :
    trialScoreOutput G g (pack r q) = encodeNat (trialScore G g r.length q.length) := by
  simp only [trialScoreOutput, trialPowerOutput, trialAdjointOutput, gateOutput_query,
    powersOutput_on_encoded, workingClock_length, secondPayload_pack, trialScore,
    adjointOutput_formula, rawMatrix_put, matrixL1Output_encoded]

def scaledScoreOutput (bits : Binary) : Binary :=
  BinaryNaturalMultiplication.productPayload
    (pack (RationalToDyadic.lengthPayload (repeatFixed 4 (firstPayload bits))) (trialScoreOutput G g bits))

theorem bitPolyTime_scaledScoreOutput : BitPolyTime (scaledScoreOutput G g) := by
  unfold scaledScoreOutput
  simpa only [Function.comp_def, pack, binaryCodec] using
    BinaryNaturalMultiplication.bitPolyTime_productPayload.comp
      ((RationalToDyadic.bitPolyTime_lengthPayload.comp
        ((bitPolyTime_repeatFixed 4).comp bitPolyTime_firstPayload)).pair (bitPolyTime_trialScoreOutput G g))

def scaleOutput (d : ℕ) (bits : Binary) : Binary :=
  BinaryNaturalPower.powerPayload (pack (encodeNat 2) (workingClock d bits))

theorem bitPolyTime_scaleOutput (d : ℕ) : BitPolyTime (scaleOutput d) := by
  unfold scaleOutput
  simpa only [Function.comp_def, pack, binaryCodec] using
    BinaryNaturalPower.bitPolyTime_powerPayload.comp ((bitPolyTime_const _).pair (bitPolyTime_workingClock d))

def accept (bits : Binary) : Bool :=
  BinaryNaturalComparison.compareBit
    (pack (scaledScoreOutput G g bits) (scaleOutput (nativeDimension G g) bits))

theorem bitPolyTime_accept : BitPolyTime (fun bits => [accept G g bits]) := by
  unfold accept
  simpa only [Function.comp_def, pack, binaryCodec, BinaryNaturalComparison.compareBlocks] using
    BinaryNaturalComparison.bitPolyTime_compareBlocks.comp
      ((bitPolyTime_scaledScoreOutput G g).pair (bitPolyTime_scaleOutput _))

theorem accept_query (r q : Binary) :
    accept G g (pack r q) = true ↔
      (4 * r.length) * trialScore G g r.length q.length ≤
        2 ^ (trialPrecision (nativeDimension G g) r.length q.length + 2) := by
  have hc := compareBlocks_pack (scaledScoreOutput G g (pack r q))
    (scaleOutput (nativeDimension G g) (pack r q))
  change [accept G g (pack r q)] = _ at hc
  have h := List.cons.inj hc |>.1
  rw [h, decide_eq_true_eq]
  simp [scaledScoreOutput, scaleOutput, productPayload_pack,
    BinaryNaturalPower.powerPayload_formula, RationalToDyadic.lengthPayload_formula, repeatFixed_length]

def boundedClock (coefficient degree d : ℕ) (r : Binary) : Binary :=
  BinaryUnaryPolynomialClock.polynomialClock coefficient degree (repeatFixed (scale d) r)

theorem bitPolyTime_boundedClock (coefficient degree d : ℕ) :
    BitPolyTime (boundedClock coefficient degree d) :=
  (BinaryUnaryPolynomialClock.bitPolyTime_polynomialClock coefficient degree).comp
    (bitPolyTime_repeatFixed (scale d))

def boundClock (r : Binary) : Binary :=
  boundedClock (inversePolynomialConstant (Bits (G.arity g))) (2 * nativeDimension G g ^ 2)
    (nativeDimension G g) r

theorem bitPolyTime_boundClock : BitPolyTime (boundClock G g) := bitPolyTime_boundedClock _ _ _

@[simp] theorem boundClock_length (r : Binary) :
    (boundClock G g r).length = inversePolynomialConstant (Bits (G.arity g)) *
      (scale (nativeDimension G g) * r.length) ^ (2 * nativeDimension G g ^ 2) := by
  simp only [boundClock, boundedClock, BinaryUnaryPolynomialClock.polynomialClock_length, repeatFixed_length]

/-- Output is the unary encoding of the selected positive exponent. -/
def inverseClock (r : Binary) : Binary :=
  BinaryUnaryBoundedSearch.output (accept G g) (pack r (boundClock G g r))

theorem bitPolyTime_inverseClock : BitPolyTime (inverseClock G g) := by
  unfold inverseClock
  simpa only [Function.comp_def, pack, binaryCodec, id_eq] using
    (BinaryUnaryBoundedSearch.bitPolyTime_output _ (bitPolyTime_accept G g)).comp
      (bitPolyTime_id.pair (bitPolyTime_boundClock G g))

end
end AdditiveDichotomyRebuild.PositiveNativeInverseSearch
