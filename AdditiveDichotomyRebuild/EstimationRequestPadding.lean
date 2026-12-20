import AdditiveDichotomyRebuild.BinaryUnaryLengthMachine
import AdditiveDichotomyRebuild.RationalToDyadicFlatten

/-!
# Padding precision requests to an affine length

Every binary input of length n yields a request of length 10n + 9.
The number of random bits used by a randomized preprocessor can thus
depend only on the original input length.
-/
namespace AdditiveDichotomyRebuild.EstimationRequestPadding

open ComputationalBitModel BinaryUnaryLengthMachine BinaryBlockDecoderMachine
  BinaryNaturalPower BinaryNaturalDivision
noncomputable section
set_option backward.isDefEq.respectTransparency false

def accuracyClock (bits : Binary) : Binary :=
  lengthClock bits ++ lengthClock bits ++ lengthClock bits ++ lengthClock bits ++
    List.replicate 3 true

def failureClock (bits : Binary) : Binary :=
  dropByLength (pack (lengthClock bits) (firstPayload bits))

def paddedRequest (bits : Binary) : Binary :=
  block (firstPayload bits) ++ pack (accuracyClock bits) (failureClock bits)

theorem bitPolyTime_accuracyClock : BitPolyTime accuracyClock := by
  exact (((bitPolyTime_lengthClock.append bitPolyTime_lengthClock).append
    bitPolyTime_lengthClock).append bitPolyTime_lengthClock).append (bitPolyTime_const _)

theorem bitPolyTime_failureClock : BitPolyTime failureClock :=
  bitPolyTime_dropByLength.comp (bitPolyTime_lengthClock.pair bitPolyTime_firstPayload)

theorem bitPolyTime_paddedRequest : BitPolyTime paddedRequest :=
  (BinaryCodecMachine.bitPolyTime_block.comp bitPolyTime_firstPayload).append
    (bitPolyTime_accuracyClock.pair bitPolyTime_failureClock)

theorem accuracyClock_eq (bits : Binary) :
    accuracyClock bits = List.replicate (4 * bits.length + 3) true := by
  simp only [accuracyClock,lengthClock,← List.replicate_add]
  congr 1
  omega

theorem failureClock_eq (bits : Binary) :
    failureClock bits = List.replicate (bits.length - (firstPayload bits).length) true := by
  simp [failureClock,dropByLength_pack,lengthClock,List.drop_replicate]

theorem paddedRequest_formula (bits : Binary) :
    paddedRequest bits = estimationRequest (firstPayload bits)
      (4 * bits.length + 3) (bits.length - (firstPayload bits).length) := by
  rw [paddedRequest,accuracyClock_eq,failureClock_eq]
  rfl

/-- The formula holds on every binary input, including malformed requests. -/
theorem paddedRequest_length (bits : Binary) :
    (paddedRequest bits).length = 10 * bits.length + 9 := by
  rw [paddedRequest_formula,length_estimationRequest]
  have := BinaryUnaryLengthMachine.firstPayload_length_le bits
  omega

def paddingLength : Polynomial ℕ := 10 * Polynomial.X + 9

theorem paddedRequest_length_polynomial (bits : Binary) :
    (paddedRequest bits).length = paddingLength.eval bits.length := by
  simpa [paddingLength] using paddedRequest_length bits

theorem paddedRequest_estimationRequest (bits : Binary) (a s : ℕ) :
    paddedRequest (estimationRequest bits a s) =
      estimationRequest bits
        (4 * (estimationRequest bits a s).length + 3)
        ((estimationRequest bits a s).length - bits.length) := by
  rw [paddedRequest_formula]
  have hfirst : firstPayload (estimationRequest bits a s) = bits := by
    change firstPayload (block bits ++ (block (List.replicate a true) ++ block (List.replicate s true))) = bits
    exact firstPayload_block_append _ _
  rw [hfirst]

theorem request_accuracy_le_length (bits : Binary) (a s : ℕ) :
    a ≤ (estimationRequest bits a s).length := by
  rw [length_estimationRequest]
  omega

theorem request_failure_le_padding (bits : Binary) (a s : ℕ) :
    s ≤ (estimationRequest bits a s).length - bits.length := by
  rw [length_estimationRequest]
  omega

end
end AdditiveDichotomyRebuild.EstimationRequestPadding
