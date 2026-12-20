import AdditiveDichotomyRebuild.BinaryCappedFold
import AdditiveDichotomyRebuild.BinaryProductGateUpdate
import AdditiveDichotomyRebuild.BinaryProductStateInitialization
import AdditiveDichotomyRebuild.BinaryNativeApplicationParserStream
import AdditiveDichotomyRebuild.ProductSimulationErrorPropagation

/-! A whole native-circuit simulation machine, with an explicit physical
state cap. The request is `pack clock (pack cap instanceBits)`. Parsing,
initialization and every rounded native gate are real finite machines. -/
namespace AdditiveDichotomyRebuild.BinaryProductCircuitSimulation

open ComputationalBitModel GateSemantics BinaryBlockDecoderMachine BinarySecondBlockDecoder
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)
open BinaryUnaryFixedPrecisionUpdate (VectorData)
open BinaryProductGateUpdate (arrayCode numeratorStep applicationData)
open BinaryNativeApplicationParser (rawApplicationCodec)
open ProductSimulationError (propagateNumerators)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

def request (clock cap description : Binary) : Binary := pack clock (pack cap description)
def clockField (bits : Binary) : Binary := firstPayload bits
def capField (bits : Binary) : Binary := firstPayload (secondPayload bits)
def instanceField (bits : Binary) : Binary := secondPayload (secondPayload bits)

theorem bitPolyTime_clockField : BitPolyTime clockField := bitPolyTime_firstPayload
theorem bitPolyTime_capField : BitPolyTime capField := bitPolyTime_firstPayload.comp bitPolyTime_secondPayload
theorem bitPolyTime_instanceField : BitPolyTime instanceField := bitPolyTime_secondPayload.comp bitPolyTime_secondPayload

def initialArray (bits : Binary) : Binary :=
  BinaryProductStateInitialization.initializeInstance (pack (clockField bits) (instanceField bits))

def applicationStream (G : GateLibrary) (bits : Binary) : Binary :=
  BinaryNativeApplicationParser.instanceApplicationStream (nativeSignature G) (instanceField bits)

def inputState (G : GateLibrary) (bits : Binary) : Binary :=
  BinaryCappedFold.state (clockField bits) (capField bits) (initialArray bits) (applicationStream G bits)

def output (G : GateLibrary) (hG : SatisfiesProductCondition G) (bits : Binary) : Binary :=
  BinaryCappedFold.foldOutput (BinaryProductGateUpdate.output G hG) (inputState G bits)

theorem bitPolyTime_initialArray : BitPolyTime initialArray := by
  unfold initialArray
  simpa only [Function.comp_def,pack,binaryCodec] using
    BinaryProductStateInitialization.bitPolyTime_initializeInstance.comp
      (bitPolyTime_clockField.pair bitPolyTime_instanceField)

theorem bitPolyTime_applicationStream (G : GateLibrary) : BitPolyTime (applicationStream G) := by
  unfold applicationStream
  simpa only [Function.comp_def] using
    (BinaryNativeApplicationParser.bitPolyTime_instanceApplicationStream (nativeSignature G)).comp
      bitPolyTime_instanceField

theorem bitPolyTime_inputState (G : GateLibrary) : BitPolyTime (inputState G) := by
  unfold inputState
  exact BinaryCappedFold.bitPolyTime_state bitPolyTime_clockField bitPolyTime_capField
    bitPolyTime_initialArray (bitPolyTime_applicationStream G)

/-- The whole circuit loop has an unconditional polynomial runtime on all
raw descriptions. Its source update is capped by an actual prefix copier. -/
theorem bitPolyTime_output (G : GateLibrary) (hG : SatisfiesProductCondition G) :
    BitPolyTime (output G hG) := by
  unfold output
  simpa only [Function.comp_def] using
    (BinaryCappedFold.bitPolyTime_foldOutput (BinaryProductGateUpdate.bitPolyTime_output G hG)).comp
      (bitPolyTime_inputState G)

def encodeApplication {G : GateLibrary} {n : ℕ} (a : GateApplication G n) : Binary :=
  rawApplicationCodec.put (applicationData a)

theorem raw_fold_arrayCode (G : GateLibrary) (hG : SatisfiesProductCondition G) {n : ℕ}
    (clock : Binary) (c : Circuit G n) (v : Fin n → VectorData) :
    (c.map encodeApplication).foldl
      (BinaryCappedFold.rawUpdate (BinaryProductGateUpdate.output G hG) clock) (arrayCode v) =
      arrayCode (propagateNumerators G hG clock.length c v) := by
  induction c generalizing v with
  | nil => rfl
  | cons a c ih =>
    simp only [List.map_cons,List.foldl_cons,BinaryCappedFold.rawUpdate,
      encodeApplication]
    have hstep := BinaryProductGateUpdate.output_on_encoded G hG a clock v
    change BinaryProductGateUpdate.output G hG
      (pack clock (pack (arrayCode v) (rawApplicationCodec.put (applicationData a)))) = _ at hstep
    rw [hstep]
    exact ih (numeratorStep G hG a clock.length v)

theorem capped_circuit_correct (G : GateLibrary) (hG : SatisfiesProductCondition G) {n : ℕ}
    (clock cap : Binary) (c : Circuit G n) (v : Fin n → VectorData)
    (hlen : ∀ k, k ≤ c.length →
      (arrayCode (propagateNumerators G hG clock.length (c.take k) v)).length ≤ cap.length) :
    BinaryCappedFold.foldOutput (BinaryProductGateUpdate.output G hG)
      (BinaryCappedFold.state clock cap (arrayCode v)
        (BinaryFramedListFold.stream (c.map encodeApplication))) =
      arrayCode (propagateNumerators G hG clock.length c v) := by
  rw [BinaryCappedFold.foldOutput_uncapped]
  · exact raw_fold_arrayCode G hG clock c v
  · intro k hk
    rw [← List.map_take,raw_fold_arrayCode]
    exact hlen k (by simpa using hk)

theorem inputState_encoded (G : GateLibrary) (clock cap : Binary)
    (i : Instance (nativeSignature G)) :
    inputState G (request clock cap (encodeInstance i)) =
      BinaryCappedFold.state clock cap
        (BinaryProductStateInitialization.initializeInstance (pack clock (encodeInstance i)))
        (BinaryFramedListFold.stream (i.val.2.2.2.map rawApplicationCodec.put)) := by
  simp only [inputState,request,clockField,capField,instanceField,initialArray,applicationStream,
    firstPayload_pack,secondPayload_pack,
    BinaryNativeApplicationParser.instanceApplicationStream_encoded]

end
end AdditiveDichotomyRebuild.BinaryProductCircuitSimulation
