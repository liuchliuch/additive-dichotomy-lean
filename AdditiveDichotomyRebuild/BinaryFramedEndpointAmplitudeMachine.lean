import AdditiveDichotomyRebuild.BinaryFramedEndpointAmplitudeZip

/-! Actual finite machines for the fixed four-entry algebraic frame table,
physical two-word factor selection, and the existing rounded product. -/
namespace AdditiveDichotomyRebuild.BinaryFramedEndpointAmplitude
open GateSemantics ComputationalBitModel CommonUnaryFrame NativeFrameTowerTransport
open BinaryBlockDecoderMachine BinarySecondBlockDecoder
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)
open BinaryNaturalDivision (bitPolyTime_const)
open BinaryComplexFixedPrecision (Numerator value pairCodec)
open BinaryComplexFixedPrecisionIteration (encodeFactors streamProductOutput)
open BinaryAlgebraicComplexFixedPrecision (diskPairOutput targetClock)
open BinaryFiniteLocalPermutationCircuit (tupleCode symbol)
open BinaryAlgebraicBasisSampling (bitIndex bitIndex_symbol)
noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

def tableOutput (V : UnaryFrame) (hV : AlgebraicFrame V) (clock : Binary) : Binary :=
  fourWords
    (diskPairOutput (entry V 0 0) (entry_algebraic V hV 0 0) clock)
    (diskPairOutput (entry V 0 1) (entry_algebraic V hV 0 1) clock)
    (diskPairOutput (entry V 1 0) (entry_algebraic V hV 1 0) clock)
    (diskPairOutput (entry V 1 1) (entry_algebraic V hV 1 1) clock)

theorem bitPolyTime_tableOutput (V : UnaryFrame) (hV : AlgebraicFrame V) :
    BitPolyTime (tableOutput V hV) := by
  have h00 := BinaryAlgebraicComplexFixedPrecision.bitPolyTime_diskPairOutput
    (entry V 0 0) (entry_algebraic V hV 0 0)
  have h01 := BinaryAlgebraicComplexFixedPrecision.bitPolyTime_diskPairOutput
    (entry V 0 1) (entry_algebraic V hV 0 1)
  have h10 := BinaryAlgebraicComplexFixedPrecision.bitPolyTime_diskPairOutput
    (entry V 1 0) (entry_algebraic V hV 1 0)
  have h11 := BinaryAlgebraicComplexFixedPrecision.bitPolyTime_diskPairOutput
    (entry V 1 1) (entry_algebraic V hV 1 1)
  unfold tableOutput fourWords
  simpa only [pack,binaryCodec] using h00.pair (h01.pair (h10.pair h11))

theorem tableOutput_select (V : UnaryFrame) (hV : AlgebraicFrame V) (clock : Binary)
    (x z : Bool) :
    selectWord (tableOutput V hV clock) x z =
      pairCodec.put (entryNumerator V hV clock (bitIndex x) (bitIndex z)) := by
  cases x <;> cases z <;>
    simp only [tableOutput,selectWord_fourWords,ite_true,Bool.false_eq_true,ite_false,
      BinaryAlgebraicComplexFixedPrecision.diskPairOutput_formula,entryNumerator,bitIndex]

def request (clock x z : Binary) : Binary := pack clock (pack x z)
def clockField (bits : Binary) : Binary := firstPayload bits
def xField (bits : Binary) : Binary := firstPayload (secondPayload bits)
def zField (bits : Binary) : Binary := secondPayload (secondPayload bits)

theorem bitPolyTime_clockField : BitPolyTime clockField := bitPolyTime_firstPayload
theorem bitPolyTime_xField : BitPolyTime xField :=
  bitPolyTime_firstPayload.comp bitPolyTime_secondPayload
theorem bitPolyTime_zField : BitPolyTime zField :=
  bitPolyTime_secondPayload.comp bitPolyTime_secondPayload

def zipOutput (bits : Binary) : Binary :=
  zipWords (clockField bits) (xField bits) (zField bits)

theorem bitPolyTime_zipOutput : BitPolyTime zipOutput := by
  have hi := (BinaryFramedArray.bitPolyTime_state bitPolyTime_clockField bitPolyTime_zField
    (bitPolyTime_const []) bitPolyTime_xField).pair
      (BinaryUnaryLengthMachine.bitPolyTime_lengthClock.comp bitPolyTime_xField)
  unfold zipOutput zipWords
  simpa only [Function.comp_def,pack,binaryCodec] using
    BinaryFramedArray.bitPolyTime_accumulator.comp (bitPolyTime_zipLoop.comp hi)

def factorsOutput (V : UnaryFrame) (hV : AlgebraicFrame V) (bits : Binary) : Binary :=
  zipOutput (request (tableOutput V hV (clockField bits)) (xField bits) (zField bits))

theorem bitPolyTime_factorsOutput (V : UnaryFrame) (hV : AlgebraicFrame V) :
    BitPolyTime (factorsOutput V hV) := by
  have hi := ((bitPolyTime_tableOutput V hV).comp bitPolyTime_clockField).pair
    (bitPolyTime_xField.pair bitPolyTime_zField)
  unfold factorsOutput request
  simpa only [Function.comp_def,pack,binaryCodec] using bitPolyTime_zipOutput.comp hi

theorem zipWords_tupleCode (table : Binary) {n : ℕ} (x z : Bits n) :
    zipWords table (tupleCode x) (tupleCode z) =
      (List.ofFn (fun i => selectWord table (symbol (x i)) (symbol (z i)))).flatten := by
  rw [zipWords_formula _ _ _ (by simp [tupleCode])]
  congr 1
  apply List.ext_getElem
  · simp [tupleCode]
  · intro i hi hi'
    simp [tupleCode,List.getElem_zipWith]

theorem flatten_map_pairCodec (a : List Numerator) :
    (a.map pairCodec.put).flatten = encodeFactors a := by
  induction a with
  | nil => rfl
  | cons a rest ih => simp only [List.map_cons,List.flatten_cons,encodeFactors,List.flatMap_cons] at *; rw [ih]

theorem factorsOutput_request (V : UnaryFrame) (hV : AlgebraicFrame V) (clock : Binary)
    {n : ℕ} (x z : Bits n) :
    factorsOutput V hV (request clock (tupleCode x) (tupleCode z)) =
      encodeFactors (List.ofFn (fun i => entryNumerator V hV clock (x i) (z i))) := by
  simp only [factorsOutput,zipOutput,request,clockField,xField,zField,firstPayload_pack,secondPayload_pack]
  rw [zipWords_tupleCode]
  simp only [tableOutput_select,bitIndex_symbol]
  rw [show List.ofFn (fun i => pairCodec.put (entryNumerator V hV clock (x i) (z i))) =
    (List.ofFn (fun i => entryNumerator V hV clock (x i) (z i))).map pairCodec.put by
      rw [List.map_ofFn]; rfl]
  exact flatten_map_pairCodec _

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
    {n : ℕ} (x z : Bits n) :
    output V hV (request clock (tupleCode x) (tupleCode z)) =
      pairCodec.put (endpointNumerator V hV clock x z) := by
  unfold output
  rw [factorsOutput_request]
  simp only [request,clockField,xField,firstPayload_pack,secondPayload_pack]
  rw [BinaryMonomialPhaseCircuit.onePhaseOutput_formula]
  have hc : BinaryUnaryLengthMachine.lengthClock (tupleCode x) =
      List.replicate (List.ofFn (fun i => entryNumerator V hV clock (x i) (z i))).length true := by
    simp only [BinaryUnaryLengthMachine.lengthClock,tupleCode,List.length_ofFn]
  rw [hc,BinaryComplexFixedPrecisionIteration.streamProductOutput_list]
  simp only [BinaryAlgebraicComplexFixedPrecision.targetClock_length,endpointNumerator,
    ProductSimulationError.roundedProduct]

end
end AdditiveDichotomyRebuild.BinaryFramedEndpointAmplitude
