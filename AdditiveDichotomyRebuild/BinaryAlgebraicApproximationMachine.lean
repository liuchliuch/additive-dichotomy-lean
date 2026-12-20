import AdditiveDichotomyRebuild.BinaryAlgebraicBisection
import AdditiveDichotomyRebuild.RationalToDyadic

/-! A real finite-machine pipeline for a fixed integer polynomial and
fixed initial bracket. The only varying input is a unary precision word;
its contents need not be all true. Fixed initial data and the extra clock
offset are emitted by actual fixed-word machines. -/
namespace AdditiveDichotomyRebuild.BinaryAlgebraicApproximation

open ComputationalBitModel Computability BinaryIntegerArithmetic
open BinaryAlgebraicBisection (State encodeState)
open BinaryBlockDecoderMachine BinarySecondBlockDecoder
open BinaryNaturalPower (pack secondPayload_pack)
open BinaryNaturalDivision (bitPolyTime_const)
open AdditiveDichotomyReconstruction.AlgebraicBisectionBits

def paddedClock (offset : ℕ) (bits : Binary) : Binary := bits ++ List.replicate offset true

def bisectionRequest (initial : State) (offset : ℕ) (bits : Binary) : Binary :=
  encodeState initial ++ block (paddedClock offset bits)

def bisectedState (coeffs : List ℤ) (initial : State) (offset : ℕ) (bits : Binary) : Binary :=
  BinaryAlgebraicBisection.refineOutput coeffs (bisectionRequest initial offset bits)

def midpointOutput (coeffs : List ℤ) (initial : State) (offset : ℕ) (bits : Binary) : Binary :=
  BinaryAlgebraicBisection.midpointNumerator (bisectedState coeffs initial offset bits)

def denominatorPayload (coeffs : List ℤ) (initial : State) (offset : ℕ) (bits : Binary) : Binary :=
  secondPayload (BinaryAlgebraicBisection.doubledDenominator (bisectedState coeffs initial offset bits))

def roundingClock (bits : Binary) : Binary := bits ++ [true]

def roundingRequest (coeffs : List ℤ) (initial : State) (offset : ℕ) (bits : Binary) : Binary :=
  midpointOutput coeffs initial offset bits ++
    (block (denominatorPayload coeffs initial offset bits) ++ block (roundingClock bits))

def machineOutput (coeffs : List ℤ) (initial : State) (offset : ℕ) (bits : Binary) : Binary :=
  RationalToDyadic.output (roundingRequest coeffs initial offset bits)

theorem bitPolyTime_paddedClock (offset : ℕ) : BitPolyTime (paddedClock offset) :=
  BinarySuffixMachine.bitPolyTime_append_fixed _

theorem bitPolyTime_bisectionRequest (initial : State) (offset : ℕ) :
    BitPolyTime (bisectionRequest initial offset) := by
  unfold bisectionRequest
  simpa only [Function.comp_def] using (bitPolyTime_const (encodeState initial)).append
    (BinaryCodecMachine.bitPolyTime_block.comp (bitPolyTime_paddedClock offset))

theorem bitPolyTime_bisectedState (coeffs : List ℤ) (initial : State) (offset : ℕ) :
    BitPolyTime (bisectedState coeffs initial offset) := by
  unfold bisectedState
  simpa only [Function.comp_def] using (BinaryAlgebraicBisection.bitPolyTime_refineOutput coeffs).comp
    (bitPolyTime_bisectionRequest initial offset)

theorem bitPolyTime_midpointOutput (coeffs : List ℤ) (initial : State) (offset : ℕ) :
    BitPolyTime (midpointOutput coeffs initial offset) := by
  unfold midpointOutput
  simpa only [Function.comp_def] using BinaryAlgebraicBisection.bitPolyTime_midpointNumerator.comp
    (bitPolyTime_bisectedState coeffs initial offset)

theorem bitPolyTime_denominatorPayload (coeffs : List ℤ) (initial : State) (offset : ℕ) :
    BitPolyTime (denominatorPayload coeffs initial offset) := by
  unfold denominatorPayload
  simpa only [Function.comp_def] using bitPolyTime_secondPayload.comp
    (BinaryAlgebraicBisection.bitPolyTime_doubledDenominator.comp
      (bitPolyTime_bisectedState coeffs initial offset))

theorem bitPolyTime_roundingClock : BitPolyTime roundingClock :=
  BinarySuffixMachine.bitPolyTime_append_fixed _

theorem bitPolyTime_roundingRequest (coeffs : List ℤ) (initial : State) (offset : ℕ) :
    BitPolyTime (roundingRequest coeffs initial offset) := by
  unfold roundingRequest
  simpa only [Function.comp_def] using (bitPolyTime_midpointOutput coeffs initial offset).append
    ((BinaryCodecMachine.bitPolyTime_block.comp (bitPolyTime_denominatorPayload coeffs initial offset)).append
      (BinaryCodecMachine.bitPolyTime_block.comp bitPolyTime_roundingClock))

theorem bitPolyTime_machineOutput (coeffs : List ℤ) (initial : State) (offset : ℕ) :
    BitPolyTime (machineOutput coeffs initial offset) := by
  unfold machineOutput
  simpa only [Function.comp_def] using RationalToDyadic.bitPolyTime_output.comp
    (bitPolyTime_roundingRequest coeffs initial offset)

def refinedState (coeffs : List ℤ) (initial : State) (offset precision : ℕ) : State :=
  refineZ (coeffs.map (fun c : ℤ => (c : ℚ))) initial (precision + offset)

def dyadicApproximation (coeffs : List ℤ) (initial : State) (offset precision : ℕ) :
    ComputationalBitModel.Dyadic :=
  let s := refinedState coeffs initial offset precision
  RationalToDyadic.approximation (s.left + s.right) (2 * s.denominator).natAbs (precision + 1)

theorem refinedState_positive (coeffs : List ℤ) (initial : State) (offset precision : ℕ)
    (hd : 0 < initial.denominator) : 0 < (refinedState coeffs initial offset precision).denominator := by
  rw [refinedState, refineZ_denominator]
  positivity

theorem bisectedState_formula (coeffs : List ℤ) (initial : State) (offset : ℕ) (bits : Binary)
    (hd : 0 < initial.denominator) :
    bisectedState coeffs initial offset bits = encodeState (refinedState coeffs initial offset bits.length) := by
  have h := BinaryAlgebraicBisection.refineOutput_accepted_exact coeffs
    (encodeState initial ++ block (paddedClock offset bits))
    (integerCodec.put initial.right ++ (integerCodec.put initial.denominator ++ block (paddedClock offset bits)))
    (integerCodec.put initial.denominator ++ block (paddedClock offset bits))
    (block (paddedClock offset bits)) [] initial (paddedClock offset bits)
    (by simpa only [encodeState, List.append_assoc] using (integerCodec.get_put initial.left
      (integerCodec.put initial.right ++ (integerCodec.put initial.denominator ++ block (paddedClock offset bits)))))
    (integerCodec.get_put initial.right _) (integerCodec.get_put initial.denominator _)
    (by simpa using readBlock_block_append (paddedClock offset bits) []) hd
  simpa only [bisectedState, bisectionRequest, refinedState, paddedClock,
    List.length_append, List.length_replicate] using h

theorem midpointOutput_formula (coeffs : List ℤ) (initial : State) (offset : ℕ) (bits : Binary)
    (hd : 0 < initial.denominator) :
    midpointOutput coeffs initial offset bits = integerCodec.put
      ((refinedState coeffs initial offset bits.length).left +
        (refinedState coeffs initial offset bits.length).right) := by
  rw [midpointOutput, BinaryAlgebraicBisection.midpointNumerator_formula,
    bisectedState_formula coeffs initial offset bits hd, BinaryAlgebraicBisection.decodeState_encodeState]

theorem denominatorPayload_formula (coeffs : List ℤ) (initial : State) (offset : ℕ) (bits : Binary)
    (hd : 0 < initial.denominator) :
    denominatorPayload coeffs initial offset bits =
      encodeNat (2 * (refinedState coeffs initial offset bits.length).denominator).natAbs := by
  rw [denominatorPayload, BinaryAlgebraicBisection.doubledDenominator_formula,
    bisectedState_formula coeffs initial offset bits hd, BinaryAlgebraicBisection.decodeState_encodeState,
    integerCodec_put, secondPayload_pack]

theorem machineOutput_formula (coeffs : List ℤ) (initial : State) (offset : ℕ) (bits : Binary)
    (hd : 0 < initial.denominator) :
    machineOutput coeffs initial offset bits =
      dyadicCodec.put (dyadicApproximation coeffs initial offset bits.length) := by
  let s := refinedState coeffs initial offset bits.length
  have hs : 0 < s.denominator := refinedState_positive coeffs initial offset bits.length hd
  have ha : 0 < (2 * s.denominator).natAbs := Int.natAbs_pos.mpr (by omega)
  rw [machineOutput, roundingRequest, midpointOutput_formula coeffs initial offset bits hd,
    denominatorPayload_formula coeffs initial offset bits hd]
  change RationalToDyadic.output (integerCodec.put (s.left + s.right) ++
    (natCodec.put (2 * s.denominator).natAbs ++ block (roundingClock bits))) = _
  have h := RationalToDyadic.output_accepted_exact
    (integerCodec.put (s.left + s.right) ++ (natCodec.put (2 * s.denominator).natAbs ++ block (roundingClock bits)))
    (natCodec.put (2 * s.denominator).natAbs ++ block (roundingClock bits))
    (block (roundingClock bits)) [] (s.left + s.right) (2 * s.denominator).natAbs (roundingClock bits)
    (integerCodec.get_put _ _) (natCodec.get_put _ _)
    (by simpa using readBlock_block_append (roundingClock bits) []) ha
  simpa only [dyadicApproximation, roundingClock, List.length_append, List.length_singleton, s] using h

theorem dyadicApproximation_midpoint_error (coeffs : List ℤ) (initial : State) (offset precision : ℕ)
    (hd : 0 < initial.denominator) :
    |(dyadicApproximation coeffs initial offset precision).value -
      (AdditiveDichotomyReconstruction.AlgebraicBisection.midpoint
        (interval (refinedState coeffs initial offset precision)) : ℝ)| ≤
      1 / (2 : ℝ) ^ (precision + 1) := by
  let s := refinedState coeffs initial offset precision
  have hs : 0 < s.denominator := refinedState_positive coeffs initial offset precision hd
  have ha : 0 < (2 * s.denominator).natAbs := Int.natAbs_pos.mpr (by omega)
  have hz : ((2 * s.denominator).natAbs : ℤ) = 2 * s.denominator := by
    rw [Int.natCast_natAbs, abs_of_pos (by omega)]
  have hr : ((2 * s.denominator).natAbs : ℝ) = ((2 * s.denominator : ℤ) : ℝ) := by
    simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z : ℝ)) hz
  have hm : (AdditiveDichotomyReconstruction.AlgebraicBisection.midpoint (interval s) : ℝ) =
      ((s.left + s.right : ℤ) : ℝ) / ((2 * s.denominator).natAbs : ℝ) := by
    rw [hr, midpoint_representation]
    norm_cast
  change |(RationalToDyadic.approximation (s.left + s.right) (2 * s.denominator).natAbs
    (precision + 1)).value - _| ≤ _
  rw [hm]
  exact (RationalToDyadic.approximation_error (s.left + s.right) (2 * s.denominator).natAbs
    (precision + 1) ha).le

end AdditiveDichotomyRebuild.BinaryAlgebraicApproximation
