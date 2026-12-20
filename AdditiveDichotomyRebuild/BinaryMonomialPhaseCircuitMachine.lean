import AdditiveDichotomyRebuild.BinaryMonomialPhaseCircuitGate

/-! One actual forward traversal updates the complete configuration and
the common-precision phase together. A physical cap makes the running time
unconditional on every malformed native description. -/
namespace AdditiveDichotomyRebuild.BinaryMonomialPhaseCircuit

open ComputationalBitModel GateSemantics MonomialCircuitEstimator NativeFrameTowerTransport
open BinaryBlockDecoderMachine BinarySecondBlockDecoder
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)
open BinaryNaturalDivision (bitPolyTime_const)
open BinaryIntegerArithmetic (integerCodec)
open BinaryComplexFixedPrecision (Numerator pairCodec)
open BinaryAlgebraicComplexFixedPrecision (targetClock)
open BinaryFiniteLocalPermutationCircuit (arrayCode tupleCode frameConfiguration flattenConfiguration)
open ProductSimulationError (oneNumerator)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

def onePhaseOutput (clock : Binary) : Binary :=
  pack [false] (BinaryNaturalPower.powerPayload (pack (Computability.encodeNat 2) (targetClock clock))) ++
    integerCodec.put 0

theorem bitPolyTime_onePhaseOutput : BitPolyTime onePhaseOutput := by
  have hp := BinaryNaturalPower.bitPolyTime_powerPayload.comp
    ((bitPolyTime_const (Computability.encodeNat 2)).pair
      BinaryAlgebraicComplexFixedPrecision.bitPolyTime_targetClock)
  unfold onePhaseOutput
  simpa only [pack,binaryCodec,Function.comp_def] using
    ((bitPolyTime_const [false]).pair hp).append (bitPolyTime_const (integerCodec.put 0))

theorem onePhaseOutput_formula (clock : Binary) :
    onePhaseOutput clock = pairCodec.put (oneNumerator (clock.length+4)) := by
  simp only [onePhaseOutput,BinaryNaturalPower.powerPayload_formula,firstPayload_pack,
    secondPayload_pack,Computability.decode_encodeNat,
    BinaryAlgebraicComplexFixedPrecision.targetClock_length,oneNumerator,pairCodec,Codec.pair,
    BinaryIntegerArithmetic.integerCodec_put,Int.natCast_nonneg,not_lt_of_ge,decide_false,
    Int.natAbs_natCast]

def request (clock description configuration : Binary) : Binary := pack clock (pack description configuration)
def clockField (bits : Binary) : Binary := firstPayload bits
def descriptionField (bits : Binary) : Binary := firstPayload (secondPayload bits)
def configurationField (bits : Binary) : Binary := secondPayload (secondPayload bits)

def copies : ℕ → Binary → Binary
  | 0, _ => []
  | k+1, bits => bits ++ copies k bits

theorem bitPolyTime_copies (k : ℕ) : BitPolyTime (copies k) := by
  induction k with
  | zero => exact bitPolyTime_const []
  | succ k ih => exact bitPolyTime_id.append ih

@[simp] theorem copies_length (k : ℕ) (bits : Binary) : (copies k bits).length = k*bits.length := by
  induction k with
  | zero => simp [copies]
  | succ k ih => simp only [copies,List.length_append,ih,Nat.succ_mul]; omega

def capClock (bits : Binary) : Binary :=
  copies 6 (configurationField bits) ++ copies 8 (clockField bits) ++ List.replicate 66 true

theorem bitPolyTime_clockField : BitPolyTime clockField := bitPolyTime_firstPayload
theorem bitPolyTime_descriptionField : BitPolyTime descriptionField :=
  bitPolyTime_firstPayload.comp bitPolyTime_secondPayload
theorem bitPolyTime_configurationField : BitPolyTime configurationField :=
  bitPolyTime_secondPayload.comp bitPolyTime_secondPayload

theorem bitPolyTime_capClock : BitPolyTime capClock :=
  (((bitPolyTime_copies 6).comp bitPolyTime_configurationField).append
    ((bitPolyTime_copies 8).comp bitPolyTime_clockField)).append (bitPolyTime_const (List.replicate 66 true))

theorem capClock_request (clock description configuration : Binary) :
    (capClock (request clock description configuration)).length = 6*configuration.length+8*clock.length+66 := by
  simp only [capClock,request,configurationField,clockField,firstPayload_pack,secondPayload_pack,
    List.length_append,copies_length,List.length_replicate]

def initialData (bits : Binary) : Binary :=
  pack (frameConfiguration (configurationField bits)) (onePhaseOutput (clockField bits))

theorem bitPolyTime_initialData : BitPolyTime initialData := by
  unfold initialData
  simpa only [Function.comp_def,pack,binaryCodec] using
    (BinaryFiniteLocalPermutationCircuit.bitPolyTime_frameConfiguration.comp bitPolyTime_configurationField).pair
      (bitPolyTime_onePhaseOutput.comp bitPolyTime_clockField)

def inputState (G : GateLibrary) (bits : Binary) : Binary :=
  BinaryCappedFold.state (clockField bits) (capClock bits) (initialData bits)
    (BinaryNativeApplicationParser.instanceApplicationStream (nativeSignature G) (descriptionField bits))

theorem bitPolyTime_inputState (G : GateLibrary) : BitPolyTime (inputState G) :=
  BinaryCappedFold.bitPolyTime_state bitPolyTime_clockField bitPolyTime_capClock bitPolyTime_initialData
    ((BinaryNativeApplicationParser.bitPolyTime_instanceApplicationStream (nativeSignature G)).comp
      bitPolyTime_descriptionField)

def output (G : GateLibrary) (V : UnaryFrame) (h : LibraryMonomialIn G V)
    (hV : AlgebraicFrame V) (bits : Binary) : Binary :=
  BinaryCappedFold.foldOutput (stepOutput G V h hV) (inputState G bits)

theorem bitPolyTime_output (G : GateLibrary) (V : UnaryFrame) (h : LibraryMonomialIn G V)
    (hV : AlgebraicFrame V) : BitPolyTime (output G V h hV) := by
  unfold output
  simpa only [Function.comp_def] using
    (BinaryCappedFold.bitPolyTime_foldOutput (bitPolyTime_stepOutput G V h hV)).comp
      (bitPolyTime_inputState G)

/-- Return the ordinary complete configuration and a canonical phase
numerator pair. The external precision argument is a physical word. -/
def bitOutput (G : GateLibrary) (V : UnaryFrame) (h : LibraryMonomialIn G V)
    (hV : AlgebraicFrame V) (bits : Binary) : Binary :=
  pack (flattenConfiguration (firstPayload (output G V h hV bits)))
    (secondPayload (output G V h hV bits))

theorem bitPolyTime_bitOutput (G : GateLibrary) (V : UnaryFrame) (h : LibraryMonomialIn G V)
    (hV : AlgebraicFrame V) : BitPolyTime (bitOutput G V h hV) := by
  have ho := bitPolyTime_output G V h hV
  unfold bitOutput
  simpa only [Function.comp_def,pack,binaryCodec] using
    (BinaryFiniteLocalPermutationCircuit.bitPolyTime_flattenConfiguration.comp
      (bitPolyTime_firstPayload.comp ho)).pair (bitPolyTime_secondPayload.comp ho)

/-- Internal precision scheduling: the full physical input length supplies
the unary precision clock, while only its two framed payloads are parsed. -/
def nativeOutput (G : GateLibrary) (V : UnaryFrame) (h : LibraryMonomialIn G V)
    (hV : AlgebraicFrame V) (bits : Binary) : Binary :=
  bitOutput G V h hV (request (BinaryUnaryLengthMachine.lengthClock bits)
    (firstPayload bits) (secondPayload bits))

theorem bitPolyTime_nativeOutput (G : GateLibrary) (V : UnaryFrame) (h : LibraryMonomialIn G V)
    (hV : AlgebraicFrame V) : BitPolyTime (nativeOutput G V h hV) := by
  unfold nativeOutput request
  simpa only [Function.comp_def,pack,binaryCodec] using (bitPolyTime_bitOutput G V h hV).comp
    (BinaryUnaryLengthMachine.bitPolyTime_lengthClock.pair
      (bitPolyTime_firstPayload.pair bitPolyTime_secondPayload))

end
end AdditiveDichotomyRebuild.BinaryMonomialPhaseCircuit
