import AdditiveDichotomyRebuild.BinaryPauliEndpointAmplitudeZip
import AdditiveDichotomyRebuild.BinaryFramedEndpointAmplitudeMachine
import AdditiveDichotomyRebuild.BinaryFiniteLocalPauliCircuitGate

/-! Actual eight-entry coefficient approximation and physical Pauli-label
scanning, followed by the existing disk-contracting rounded multiplier. -/
namespace AdditiveDichotomyRebuild.BinaryPauliEndpointAmplitude
open GateSemantics ComputationalBitModel CommonUnaryFrame NativeFrameTowerTransport
open PauliSamplingCoordinates
open BinaryBlockDecoderMachine BinarySecondBlockDecoder
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)
open BinaryNaturalDivision (bitPolyTime_const)
open BinaryComplexFixedPrecision (Numerator value pairCodec)
open BinaryComplexFixedPrecisionIteration (encodeFactors streamProductOutput)
open BinaryAlgebraicComplexFixedPrecision (diskPairOutput targetClock)
open BinaryAlgebraicBasisSampling (bitIndex bitIndex_symbol)
open BinaryFramedEndpointAmplitude (fourWords)
noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

theorem tupleCode_eq_circuit {n : ℕ} (p : Label n) :
    tupleCode p = BinaryFiniteLocalPauliCircuit.tupleCode p := rfl

def fourTableOutput (V : UnaryFrame) (hV : AlgebraicFrame V) (x : Bit) (clock : Binary) : Binary :=
  fourWords
    (diskPairOutput (entry V x 0) (entry_algebraic V hV x 0) clock)
    (diskPairOutput (entry V x 1) (entry_algebraic V hV x 1) clock)
    (diskPairOutput (entry V x 2) (entry_algebraic V hV x 2) clock)
    (diskPairOutput (entry V x 3) (entry_algebraic V hV x 3) clock)

theorem bitPolyTime_fourTableOutput (V : UnaryFrame) (hV : AlgebraicFrame V) (x : Bit) :
    BitPolyTime (fourTableOutput V hV x) := by
  have h0 := BinaryAlgebraicComplexFixedPrecision.bitPolyTime_diskPairOutput
    (entry V x 0) (entry_algebraic V hV x 0)
  have h1 := BinaryAlgebraicComplexFixedPrecision.bitPolyTime_diskPairOutput
    (entry V x 1) (entry_algebraic V hV x 1)
  have h2 := BinaryAlgebraicComplexFixedPrecision.bitPolyTime_diskPairOutput
    (entry V x 2) (entry_algebraic V hV x 2)
  have h3 := BinaryAlgebraicComplexFixedPrecision.bitPolyTime_diskPairOutput
    (entry V x 3) (entry_algebraic V hV x 3)
  unfold fourTableOutput fourWords
  simpa only [pack,binaryCodec] using h0.pair (h1.pair (h2.pair h3))

def tableOutput (V : UnaryFrame) (hV : AlgebraicFrame V) (clock : Binary) : Binary :=
  pack (fourTableOutput V hV 0 clock) (fourTableOutput V hV 1 clock)

theorem bitPolyTime_tableOutput (V : UnaryFrame) (hV : AlgebraicFrame V) :
    BitPolyTime (tableOutput V hV) := by
  unfold tableOutput
  simpa only [pack,binaryCodec] using
    (bitPolyTime_fourTableOutput V hV 0).pair (bitPolyTime_fourTableOutput V hV 1)

theorem tableOutput_select (V : UnaryFrame) (hV : AlgebraicFrame V) (clock : Binary)
    (x : Bool) (j : Fin 4) :
    selectLabel (tableOutput V hV clock) x j =
      pairCodec.put (entryNumerator V hV clock (bitIndex x) j) := by
  fin_cases j <;> cases x <;>
    simp [selectLabel,selectTable,tableOutput,fourTableOutput,
      BinaryFramedEndpointAmplitude.selectWord_fourWords,bitIndex,
      BinaryAlgebraicComplexFixedPrecision.diskPairOutput_formula,entryNumerator]

def request (clock x p : Binary) : Binary := pack clock (pack x p)
def clockField (bits : Binary) : Binary := firstPayload bits
def xField (bits : Binary) : Binary := firstPayload (secondPayload bits)
def pField (bits : Binary) : Binary := secondPayload (secondPayload bits)

theorem bitPolyTime_clockField : BitPolyTime clockField := bitPolyTime_firstPayload
theorem bitPolyTime_xField : BitPolyTime xField := bitPolyTime_firstPayload.comp bitPolyTime_secondPayload
theorem bitPolyTime_pField : BitPolyTime pField := bitPolyTime_secondPayload.comp bitPolyTime_secondPayload

def zipOutput (bits : Binary) : Binary := zipWords (clockField bits) (xField bits) (pField bits)

theorem bitPolyTime_zipOutput : BitPolyTime zipOutput := by
  have hi := (BinaryFramedArray.bitPolyTime_state bitPolyTime_clockField bitPolyTime_pField
    (bitPolyTime_const []) bitPolyTime_xField).pair
      (BinaryUnaryLengthMachine.bitPolyTime_lengthClock.comp bitPolyTime_xField)
  unfold zipOutput zipWords
  simpa only [Function.comp_def,pack,binaryCodec] using
    BinaryFramedArray.bitPolyTime_accumulator.comp (bitPolyTime_zipLoop.comp hi)

def factorsOutput (V : UnaryFrame) (hV : AlgebraicFrame V) (bits : Binary) : Binary :=
  zipOutput (request (tableOutput V hV (clockField bits)) (xField bits) (pField bits))

theorem bitPolyTime_factorsOutput (V : UnaryFrame) (hV : AlgebraicFrame V) :
    BitPolyTime (factorsOutput V hV) := by
  have hi := ((bitPolyTime_tableOutput V hV).comp bitPolyTime_clockField).pair
    (bitPolyTime_xField.pair bitPolyTime_pField)
  unfold factorsOutput request
  simpa only [Function.comp_def,pack,binaryCodec] using bitPolyTime_zipOutput.comp hi

theorem zipWords_tupleCode (table : Binary) {n : ℕ} (x : Bits n) (p : Label n) :
    zipWords table (BinaryFiniteLocalPermutationCircuit.tupleCode x) (tupleCode p) =
      (List.ofFn (fun i => selectLabel table (BinaryFiniteLocalPermutationCircuit.symbol (x i)) (p i))).flatten := by
  have hp : tupleCode p = labelWords (List.ofFn p) := by
    simp only [tupleCode,labelWords,List.map_ofFn,Function.comp_def]
  rw [hp,zipWords_formula _ _ _ (by simp [BinaryFiniteLocalPermutationCircuit.tupleCode])]
  congr 1
  apply List.ext_getElem
  · simp [BinaryFiniteLocalPermutationCircuit.tupleCode]
  · intro i hi hi'
    simp [BinaryFiniteLocalPermutationCircuit.tupleCode,List.getElem_zipWith]

theorem factorsOutput_request (V : UnaryFrame) (hV : AlgebraicFrame V) (clock : Binary)
    {n : ℕ} (x : Bits n) (p : Label n) :
    factorsOutput V hV (request clock (BinaryFiniteLocalPermutationCircuit.tupleCode x) (tupleCode p)) =
      encodeFactors (List.ofFn (fun i => entryNumerator V hV clock (x i) (p i))) := by
  simp only [factorsOutput,zipOutput,request,clockField,xField,pField,firstPayload_pack,secondPayload_pack]
  rw [zipWords_tupleCode]
  simp only [tableOutput_select,bitIndex_symbol]
  rw [show List.ofFn (fun i => pairCodec.put (entryNumerator V hV clock (x i) (p i))) =
    (List.ofFn (fun i => entryNumerator V hV clock (x i) (p i))).map pairCodec.put by
      rw [List.map_ofFn]; rfl]
  exact BinaryFramedEndpointAmplitude.flatten_map_pairCodec _

def output (V : UnaryFrame) (hV : AlgebraicFrame V) (bits : Binary) : Binary :=
  streamProductOutput (pack
    (BinaryDyadicFixedPrecision.frameState (factorsOutput V hV bits)
      (BinaryMonomialPhaseCircuit.onePhaseOutput (clockField bits)) (targetClock (clockField bits)))
    (BinaryUnaryLengthMachine.lengthClock (xField bits)))

theorem bitPolyTime_output (V : UnaryFrame) (hV : AlgebraicFrame V) :
    BitPolyTime (output V hV) := by
  have hs := (bitPolyTime_factorsOutput V hV).pair
    ((BinaryMonomialPhaseCircuit.bitPolyTime_onePhaseOutput.comp bitPolyTime_clockField).pair
      (BinaryAlgebraicComplexFixedPrecision.bitPolyTime_targetClock.comp bitPolyTime_clockField))
  have hi := hs.pair (BinaryUnaryLengthMachine.bitPolyTime_lengthClock.comp bitPolyTime_xField)
  unfold output BinaryDyadicFixedPrecision.frameState
  simpa only [Function.comp_def,pack,binaryCodec] using
    BinaryComplexFixedPrecisionIteration.bitPolyTime_streamProductOutput.comp hi

theorem output_request (V : UnaryFrame) (hV : AlgebraicFrame V) (clock : Binary)
    {n : ℕ} (x : Bits n) (p : Label n) :
    output V hV (request clock (BinaryFiniteLocalPermutationCircuit.tupleCode x) (tupleCode p)) =
      pairCodec.put (endpointNumerator V hV clock x p) := by
  unfold output
  rw [factorsOutput_request]
  simp only [request,clockField,xField,firstPayload_pack,secondPayload_pack]
  rw [BinaryMonomialPhaseCircuit.onePhaseOutput_formula]
  have hc : BinaryUnaryLengthMachine.lengthClock (BinaryFiniteLocalPermutationCircuit.tupleCode x) =
      List.replicate (List.ofFn (fun i => entryNumerator V hV clock (x i) (p i))).length true := by
    simp only [BinaryUnaryLengthMachine.lengthClock,BinaryFiniteLocalPermutationCircuit.tupleCode,List.length_ofFn]
  rw [hc,BinaryComplexFixedPrecisionIteration.streamProductOutput_list]
  simp only [BinaryAlgebraicComplexFixedPrecision.targetClock_length,endpointNumerator,
    ProductSimulationError.roundedProduct]

end
end AdditiveDichotomyRebuild.BinaryPauliEndpointAmplitude
