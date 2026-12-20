import AdditiveDichotomyRebuild.BinaryUnaryClockMultiplication
import AdditiveDichotomyRebuild.EstimationRequestPadding

/-! A quadratic precision request with exact all-input output length.
This supplies the squared accuracy needed for square-root postprocessing,
while preserving an actual polynomial fair-coin count after preprocessing. -/
namespace AdditiveDichotomyRebuild.EstimationRequestQuadraticPadding

open ComputationalBitModel BinaryUnaryLengthMachine BinaryBlockDecoderMachine
open BinaryNaturalPower (pack)
open BinaryNaturalDivision (bitPolyTime_const)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

def squareClock (bits : Binary) : Binary :=
  BinaryUnaryClockMultiplication.multiplyClocks (pack bits bits)

def squarePlusTwiceClock (bits : Binary) : Binary :=
  squareClock bits ++ lengthClock bits ++ lengthClock bits

def accuracyClock (bits : Binary) : Binary :=
  squarePlusTwiceClock bits ++ squarePlusTwiceClock bits ++
    squarePlusTwiceClock bits ++ squarePlusTwiceClock bits ++ List.replicate 3 true

def paddedRequest (bits : Binary) : Binary :=
  block (firstPayload bits) ++ pack (accuracyClock bits) (EstimationRequestPadding.failureClock bits)

theorem bitPolyTime_squareClock : BitPolyTime squareClock := by
  unfold squareClock
  simpa only [Function.comp_def, id_eq, pack, binaryCodec] using
    BinaryUnaryClockMultiplication.bitPolyTime_multiplyClocks.comp
      (bitPolyTime_id.pair bitPolyTime_id)

theorem bitPolyTime_squarePlusTwiceClock : BitPolyTime squarePlusTwiceClock :=
  (bitPolyTime_squareClock.append bitPolyTime_lengthClock).append bitPolyTime_lengthClock

theorem bitPolyTime_accuracyClock : BitPolyTime accuracyClock :=
  (((bitPolyTime_squarePlusTwiceClock.append bitPolyTime_squarePlusTwiceClock).append
    bitPolyTime_squarePlusTwiceClock).append bitPolyTime_squarePlusTwiceClock).append
      (bitPolyTime_const _)

theorem bitPolyTime_paddedRequest : BitPolyTime paddedRequest := by
  unfold paddedRequest
  simpa only [Function.comp_def, pack, binaryCodec] using
    (BinaryCodecMachine.bitPolyTime_block.comp bitPolyTime_firstPayload).append
      (bitPolyTime_accuracyClock.pair EstimationRequestPadding.bitPolyTime_failureClock)

theorem accuracyClock_eq (bits : Binary) :
    accuracyClock bits = List.replicate (4*bits.length^2 + 8*bits.length + 3) true := by
  simp only [accuracyClock, squarePlusTwiceClock, squareClock,
    BinaryUnaryClockMultiplication.multiplyClocks_pack, lengthClock, ← List.replicate_add]
  congr 1
  ring

theorem paddedRequest_formula (bits : Binary) :
    paddedRequest bits = estimationRequest (firstPayload bits)
      (4*bits.length^2+8*bits.length+3) (bits.length-(firstPayload bits).length) := by
  rw [paddedRequest, accuracyClock_eq, EstimationRequestPadding.failureClock_eq]
  rfl

theorem paddedRequest_length (bits : Binary) :
    (paddedRequest bits).length = 8*bits.length^2 + 18*bits.length + 9 := by
  rw [paddedRequest_formula, length_estimationRequest]
  have h := BinaryUnaryLengthMachine.firstPayload_length_le bits
  omega

def paddingLength : Polynomial ℕ := 8*Polynomial.X^2 + 18*Polynomial.X + 9

theorem paddedRequest_length_polynomial (bits : Binary) :
    (paddedRequest bits).length = paddingLength.eval bits.length := by
  simpa [paddingLength] using paddedRequest_length bits

theorem paddedRequest_estimationRequest (bits : Binary) (a s : ℕ) :
    paddedRequest (estimationRequest bits a s) = estimationRequest bits
      (4*(estimationRequest bits a s).length^2+8*(estimationRequest bits a s).length+3)
      ((estimationRequest bits a s).length-bits.length) := by
  rw [paddedRequest_formula]
  have hfirst : firstPayload (estimationRequest bits a s) = bits := by
    exact firstPayload_block_append _ _
  rw [hfirst]

end
end AdditiveDichotomyRebuild.EstimationRequestQuadraticPadding
