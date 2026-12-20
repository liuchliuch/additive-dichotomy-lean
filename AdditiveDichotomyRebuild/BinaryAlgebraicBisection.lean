import AdditiveDichotomyRebuild.BinaryAlgebraicBisectionSize

/-! Actual polynomial-time shared-denominator bisection with a unary clock.
Input consists of three consecutive signed integer codes and an escaped
clock word. An actual normalization pass handles noncanonical inputs and
zero rounds uniformly. Positive denominator is a correctness premise only;
all bitstrings have the proved polynomial-time finite-machine execution. -/
namespace AdditiveDichotomyRebuild.BinaryAlgebraicBisection

open ComputationalBitModel Computability BinaryIntegerArithmetic
open BinaryBlockDecoderMachine BinarySecondBlockDecoder
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)
open AdditiveDichotomyReconstruction.AlgebraicBisectionBits

def normalizeInteger (bits : Binary) : Binary :=
  normalizePair (pack (positivePayload bits) (negativePayload bits))

def normalizeState (bits : Binary) : Binary :=
  normalizeInteger bits ++
    (normalizeInteger (afterInteger bits) ++ normalizeInteger (denominatorInput bits))

def stateTail (bits : Binary) : Binary := afterInteger (denominatorInput bits)
def clockPayload (bits : Binary) : Binary := firstPayload (stateTail bits)

def iterationInput (bits : Binary) : Binary := pack (normalizeState bits) (clockPayload bits)

def refineOutput (coeffs : List ℤ) (bits : Binary) : Binary :=
  unaryIteration (stepOutput coeffs) (iterationInput bits)

theorem bitPolyTime_normalizeInteger : BitPolyTime normalizeInteger := by
  unfold normalizeInteger
  simpa only [Function.comp_def, pack, binaryCodec] using
    bitPolyTime_normalizePair.comp (bitPolyTime_positivePayload.pair bitPolyTime_negativePayload)

theorem bitPolyTime_normalizeState : BitPolyTime normalizeState := by
  unfold normalizeState
  simpa only [Function.comp_def] using bitPolyTime_normalizeInteger.append
    ((bitPolyTime_normalizeInteger.comp bitPolyTime_afterInteger).append
      (bitPolyTime_normalizeInteger.comp bitPolyTime_denominatorInput))

theorem bitPolyTime_stateTail : BitPolyTime stateTail :=
  bitPolyTime_afterInteger.comp bitPolyTime_denominatorInput

theorem bitPolyTime_clockPayload : BitPolyTime clockPayload :=
  bitPolyTime_firstPayload.comp bitPolyTime_stateTail

theorem bitPolyTime_iterationInput : BitPolyTime iterationInput := by
  unfold iterationInput
  simpa only [pack, binaryCodec] using bitPolyTime_normalizeState.pair bitPolyTime_clockPayload

/-- The actual whole algorithm, without a runtime or size hypothesis. -/
theorem bitPolyTime_refineOutput (coeffs : List ℤ) : BitPolyTime (refineOutput coeffs) := by
  unfold refineOutput
  simpa only [Function.comp_def] using (bitPolyTime_unaryBisection coeffs).comp bitPolyTime_iterationInput

theorem normalizeInteger_formula (bits : Binary) :
    normalizeInteger bits = integerCodec.put (partsValue bits) := normalizePair_pack _ _

theorem normalizeState_formula (bits : Binary) : normalizeState bits = encodeState (decodeState bits) := by
  simp only [normalizeState, normalizeInteger_formula, denominatorInput, encodeState, decodeState]

theorem iterate_stepOutput_encodeState (coeffs : List ℤ) (s : State) (count : ℕ) :
    (stepOutput coeffs)^[count] (encodeState s) = encodeState ((nextState coeffs)^[count] s) := by
  induction count with
  | zero => rfl
  | succ count ih =>
      rw [Function.iterate_succ_apply', ih, stepOutput_encodeState, Function.iterate_succ_apply']

theorem iterate_nextState_refineZ (coeffs : List ℤ) (s : State) (count : ℕ)
    (hd : 0 < s.denominator) :
    (nextState coeffs)^[count] s = refineZ (coeffs.map (fun c : ℤ => (c : ℚ))) s count := by
  induction count with
  | zero => rfl
  | succ count ih =>
      rw [Function.iterate_succ_apply', ih, nextState_eq_stepZ]
      · rfl
      · rw [refineZ_denominator]
        positivity

theorem refineOutput_formula (coeffs : List ℤ) (bits : Binary) :
    refineOutput coeffs bits =
      encodeState ((nextState coeffs)^[(clockPayload bits).length] (decodeState bits)) := by
  simp only [refineOutput, unaryIteration, iterationInput, firstPayload_pack,
    secondPayload_pack, normalizeState_formula, iterate_stepOutput_encodeState]

theorem stepOutput_accepted_exact (coeffs : List ℤ)
    (bits leftTail rightTail suffix : Binary) (s : State)
    (hl : integerCodec.get bits = some (s.left, leftTail))
    (hr : integerCodec.get leftTail = some (s.right, rightTail))
    (hd : integerCodec.get rightTail = some (s.denominator, suffix))
    (hpositive : 0 < s.denominator) :
    stepOutput coeffs bits = encodeState (stepZ (coeffs.map (fun c : ℤ => (c : ℚ))) s) := by
  rw [stepOutput_formula, decodeState_accepted bits leftTail rightTail suffix s hl hr hd,
    nextState_eq_stepZ coeffs s hpositive]

/-- Exact existing `refineZ` semantics for every accepted state and clock.
Canonical input, endpoint ordering, and an empty final suffix are not needed.
The zero-clock case is canonicalized by the actual initial normalization. -/
theorem refineOutput_accepted_exact (coeffs : List ℤ)
    (bits leftTail rightTail denominatorTail suffix : Binary) (s : State) (clock : Binary)
    (hl : integerCodec.get bits = some (s.left, leftTail))
    (hr : integerCodec.get leftTail = some (s.right, rightTail))
    (hd : integerCodec.get rightTail = some (s.denominator, denominatorTail))
    (hc : readBlock denominatorTail = some (clock, suffix))
    (hpositive : 0 < s.denominator) :
    refineOutput coeffs bits =
      encodeState (refineZ (coeffs.map (fun c : ℤ => (c : ℚ))) s clock.length) := by
  have hl' := integerCodec_get_parts bits leftTail s.left hl
  have hr' := integerCodec_get_parts leftTail rightTail s.right hr
  have hd' := integerCodec_get_parts rightTail denominatorTail s.denominator hd
  have hclock : clockPayload bits = clock := by
    simp only [clockPayload, stateTail, denominatorInput, hl'.2, hr'.2, hd'.2,
      firstPayload, hc, Option.map_some, Option.getD_some]
  rw [refineOutput_formula, hclock,
    decodeState_accepted bits leftTail rightTail denominatorTail s hl hr hd,
    iterate_nextState_refineZ coeffs s clock.length hpositive]

theorem refineOutput_on_encoded (coeffs : List ℤ) (s : State) (count : ℕ)
    (hd : 0 < s.denominator) :
    refineOutput coeffs (encodeState s ++ block (List.replicate count true)) =
      encodeState (refineZ (coeffs.map (fun c : ℤ => (c : ℚ))) s count) := by
  have h := refineOutput_accepted_exact coeffs (encodeState s ++ block (List.replicate count true))
    (integerCodec.put s.right ++ (integerCodec.put s.denominator ++ block (List.replicate count true)))
    (integerCodec.put s.denominator ++ block (List.replicate count true))
    (block (List.replicate count true)) [] s (List.replicate count true)
    (by simpa only [encodeState, List.append_assoc] using (integerCodec.get_put s.left
      (integerCodec.put s.right ++ (integerCodec.put s.denominator ++ block (List.replicate count true)))))
    (integerCodec.get_put s.right _) (integerCodec.get_put s.denominator _)
    (by simpa using readBlock_block_append (List.replicate count true) []) hd
  simpa only [List.length_replicate] using h

end AdditiveDichotomyRebuild.BinaryAlgebraicBisection
