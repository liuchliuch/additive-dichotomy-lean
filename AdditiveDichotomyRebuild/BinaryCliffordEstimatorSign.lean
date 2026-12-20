import AdditiveDichotomyRebuild.CliffordEstimatorNumeratorPhase
import AdditiveDichotomyRebuild.BinaryAlgebraicComplexFixedPrecision

/-! Exact signed Pauli phases are printed as common-precision integer
pairs by an actual unary-clock power machine and literal sign framing. -/
namespace AdditiveDichotomyRebuild.BinaryCliffordEstimator
open GateSemantics ComputationalBitModel Computability BinaryIntegerArithmetic
open BinaryBlockDecoderMachine BinarySecondBlockDecoder
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)
open BinaryNaturalDivision (bitPolyTime_const)
open BinaryComplexFixedPrecision (Numerator pairCodec)
open BinaryAlgebraicComplexFixedPrecision (targetClock bitPolyTime_targetClock targetClock_length)
open CliffordEstimatorNumerator (signNumerator signValue phaseNumerator phaseNegative)
noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

/-- Input is `pack clock [negative]`. Malformed signs remain total raw
inputs for the all-input finite-machine runtime theorem. -/
def signOutput (bits : Binary) : Binary :=
  pack (secondPayload bits)
    (BinaryNaturalPower.powerPayload (pack (encodeNat 2) (targetClock (firstPayload bits)))) ++
      integerCodec.put 0

theorem bitPolyTime_signOutput : BitPolyTime signOutput := by
  have hp := BinaryNaturalPower.bitPolyTime_powerPayload.comp
    ((bitPolyTime_const (encodeNat 2)).pair (bitPolyTime_targetClock.comp bitPolyTime_firstPayload))
  unfold signOutput
  simpa only [Function.comp_def,pack,binaryCodec] using
    (bitPolyTime_secondPayload.pair hp).append (bitPolyTime_const (integerCodec.put 0))

theorem signOutput_encoded (clock : Binary) (negative : Bool) :
    signOutput (pack clock [negative]) = pairCodec.put (signNumerator negative (clock.length+4)) := by
  have hp : (0:ℤ) < ((2^(clock.length+4):ℕ):ℤ) := by positivity
  have hn : ¬ ((2:ℤ)^(clock.length+4) < 0) := not_lt_of_ge (by positivity)
  cases negative
  · simp [signOutput,signNumerator,pairCodec,Codec.pair,integerCodec_put,
      BinaryNaturalPower.powerPayload_formula,targetClock_length,hn]
  · simp [signOutput,signNumerator,pairCodec,Codec.pair,integerCodec_put,
      BinaryNaturalPower.powerPayload_formula,targetClock_length]

/-- Only the already proved signed action is needed to identify the
printed finite sign with the exact semantic phase numerator. -/
theorem signNumerator_eq_phaseNumerator (G : GateLibrary) (V : UnaryFrame)
    (h : CliffordCircuitEstimator.LibraryCliffordIn G V) (clock : Binary)
    {n : ℕ} (c : Circuit G n) (p : PauliSamplingCoordinates.Label n) (negative : Bool)
    (hs : signValue negative = CliffordCircuitEstimator.circuitPhase V h c p) :
    signNumerator negative (clock.length+4) = phaseNumerator G V h clock c p := by
  have hinj : Function.Injective signValue := by
    intro a b hab
    cases a <;> cases b
    all_goals first | rfl | norm_num [signValue] at hab
  have he : negative = phaseNegative G V h c p :=
    hinj (hs.trans (CliffordEstimatorNumerator.signValue_phaseNegative G V h c p).symm)
  rw [he]
  rfl

end
end AdditiveDichotomyRebuild.BinaryCliffordEstimator
