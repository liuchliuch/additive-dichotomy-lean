import AdditiveDichotomyRebuild.BinaryMonomialPhaseCircuitMachine

/-! Exact native configuration semantics and quantitative phase accuracy
for the actual simultaneous forward machine. -/
namespace AdditiveDichotomyRebuild.BinaryMonomialPhaseCircuit

open ComputationalBitModel GateSemantics MonomialCircuitEstimator NativeFrameTowerTransport
open BinaryBlockDecoderMachine BinarySecondBlockDecoder BinaryFramedListFold
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)
open BinaryComplexFixedPrecision (Numerator pairCodec value)
open BinaryFiniteLocalPermutationCircuit (nativePerms arrayCode tupleCode propagate encodeApplication)
open ProductSimulationError (oneNumerator oneNumerator_value)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

theorem raw_fold_data (G : GateLibrary) (V : UnaryFrame) (h : LibraryMonomialIn G V)
    (hV : AlgebraicFrame V) (clock : Binary) {n : ℕ} (c : Circuit G n) (v : Bits n)
    (initial : Numerator) :
    (c.map encodeApplication).foldl (BinaryCappedFold.rawUpdate (stepOutput G V h hV) clock)
      (pack (arrayCode v) (pairCodec.put initial)) =
      pack (arrayCode (propagate (nativePerms G V h) c v))
        (pairCodec.put (roundPhase G V h hV clock c v initial)) := by
  induction c generalizing v initial with
  | nil => rfl
  | cons a c ih =>
    simp only [List.map_cons,List.foldl_cons,BinaryCappedFold.rawUpdate,stepOutput_on_encoded]
    simpa only [propagate,roundPhase,factorData,List.map_cons,
      BinaryComplexFixedPrecisionIteration.roundList] using ih
      (BinaryFiniteLocalPermutationCircuit.step (nativePerms G V h) a v)
      (BinaryComplexFixedPrecision.multiply
        (phaseNumerator G V h hV clock a.gate (restrict a.placement v)) initial (clock.length+4))

theorem data_length_bound (G : GateLibrary) (V : UnaryFrame) (h : LibraryMonomialIn G V)
    (hV : AlgebraicFrame V) (clock : Binary) {n : ℕ} (c : Circuit G n) (v : Bits n) :
    (pack (arrayCode (propagate (nativePerms G V h) c v))
      (pairCodec.put (roundPhase G V h hV clock c v (oneNumerator (clock.length+4))))).length ≤
        6*n+8*clock.length+66 := by
  have hn : ‖value (roundPhase G V h hV clock c v (oneNumerator (clock.length+4)))
      (clock.length+4)‖ ≤ 1 := by
    simpa only [oneNumerator_value,norm_one] using
      roundPhase_norm_le G V h hV clock c v (oneNumerator (clock.length+4))
  have hp := pairCodec_length_of_disk _ _ hn
  simp only [pack,List.length_append,length_block,BinaryFiniteLocalPermutationCircuit.arrayCode_length]
  omega

/-- The cap is generated from physical configuration and precision words.
Every valid prefix fits, with no accuracy precondition on the precision. -/
theorem output_on_instance (G : GateLibrary) (V : UnaryFrame) (h : LibraryMonomialIn G V)
    (hV : AlgebraicFrame V) (clock : Binary) (i : Instance (nativeSignature G)) (v : Bits i.width) :
    output G V h hV (request clock (encodeInstance i) (tupleCode v)) =
      pack (arrayCode ((circuitTable V h i.circuit).perm v))
        (pairCodec.put (roundPhase G V h hV clock i.circuit v (oneNumerator (clock.length+4)))) := by
  have hcap : (capClock (request clock (encodeInstance i) (tupleCode v))).length =
      6*i.width+8*clock.length+66 := by
    rw [capClock_request]
    simp only [tupleCode,List.length_ofFn]
  unfold output inputState initialData
  simp only [request,clockField,descriptionField,configurationField,firstPayload_pack,
    secondPayload_pack,BinaryFiniteLocalPermutationCircuit.frameConfiguration_tupleCode,
    onePhaseOutput_formula,BinaryNativeApplicationParser.instanceApplicationStream_encoded]
  rw [← BinaryProductCircuitInstanceCoordinates.circuit_encoded_applications]
  rw [BinaryCappedFold.foldOutput_uncapped]
  · change (i.circuit.map encodeApplication).foldl
      (BinaryCappedFold.rawUpdate (stepOutput G V h hV) clock)
      (pack (arrayCode v) (pairCodec.put (oneNumerator (clock.length+4)))) = _
    rw [raw_fold_data,BinaryFiniteLocalPermutationCircuit.propagate_nativePerms]
  · intro k hk
    rw [← List.map_take]
    change (((i.circuit.take k).map encodeApplication).foldl
      (BinaryCappedFold.rawUpdate (stepOutput G V h hV) clock)
      (pack (arrayCode v) (pairCodec.put (oneNumerator (clock.length+4))))).length ≤ _
    rw [raw_fold_data]
    exact (data_length_bound G V h hV clock (i.circuit.take k) v).trans_eq hcap.symm

theorem bitOutput_on_instance (G : GateLibrary) (V : UnaryFrame) (h : LibraryMonomialIn G V)
    (hV : AlgebraicFrame V) (clock : Binary) (i : Instance (nativeSignature G)) (v : Bits i.width) :
    bitOutput G V h hV (request clock (encodeInstance i) (tupleCode v)) =
      pack (tupleCode ((circuitTable V h i.circuit).perm v))
        (pairCodec.put (roundPhase G V h hV clock i.circuit v (oneNumerator (clock.length+4)))) := by
  rw [bitOutput,output_on_instance,firstPayload_pack,secondPayload_pack,
    BinaryFiniteLocalPermutationCircuit.flattenConfiguration_arrayCode]

theorem phase_error_coarse (G : GateLibrary) (V : UnaryFrame) (h : LibraryMonomialIn G V)
    (hV : AlgebraicFrame V) (clock : Binary) {n : ℕ} (c : Circuit G n) (v : Bits n) :
    ‖value (roundPhase G V h hV clock c v (oneNumerator (clock.length+4))) (clock.length+4) -
      (circuitTable V h c).phase v‖ ≤ 2*(c.length:ℝ)*(2:ℝ)^(-(clock.length:ℤ)) := by
  have he := roundPhase_error G V h hV clock c v
  have hp : 2/(2:ℝ)^(clock.length+4) ≤ (2:ℝ)^(-(clock.length:ℤ)) := by
    simp only [zpow_neg,zpow_natCast,pow_add]
    norm_num
    have ht : (0:ℝ) < 2^clock.length := by positivity
    field_simp
    norm_num
  have hk : (0:ℝ) ≤ c.length := Nat.cast_nonneg _
  nlinarith

/-- Concrete original native input / complete configuration correctness.
The output contains the exact final configuration and a canonical signed
phase pair at common exponent `clock.length + 4`. -/
theorem bitOutput_correct (G : GateLibrary) (V : UnaryFrame) (h : LibraryMonomialIn G V)
    (hV : AlgebraicFrame V) (clock : Binary) (i : Instance (nativeSignature G)) (v : Bits i.width) :
    ∃ a : Numerator,
      bitOutput G V h hV (request clock (encodeInstance i) (tupleCode v)) =
        pack (tupleCode ((circuitTable V h i.circuit).perm v)) (pairCodec.put a) ∧
      ‖value a (clock.length+4)‖ ≤ 1 ∧
      ‖value a (clock.length+4)-(circuitTable V h i.circuit).phase v‖ ≤
        2*(i.circuit.length:ℝ)*(2:ℝ)^(-(clock.length:ℤ)) := by
  refine ⟨roundPhase G V h hV clock i.circuit v (oneNumerator (clock.length+4)),
    bitOutput_on_instance G V h hV clock i v,?_,phase_error_coarse G V h hV clock i.circuit v⟩
  simpa only [oneNumerator_value,norm_one] using
    roundPhase_norm_le G V h hV clock i.circuit v (oneNumerator (clock.length+4))

/-- The machine computes its precision from the full raw input length.
No binary width, gate count, or supplied run-time premise sets a budget. -/
theorem nativeOutput_correct (G : GateLibrary) (V : UnaryFrame) (h : LibraryMonomialIn G V)
    (hV : AlgebraicFrame V) (i : Instance (nativeSignature G)) (v : Bits i.width) :
    let raw := pack (encodeInstance i) (tupleCode v)
    ∃ a : Numerator,
      nativeOutput G V h hV raw =
        pack (tupleCode ((circuitTable V h i.circuit).perm v)) (pairCodec.put a) ∧
      ‖value a (raw.length+4)‖ ≤ 1 ∧
      ‖value a (raw.length+4)-(circuitTable V h i.circuit).phase v‖ ≤
        2*(i.circuit.length:ℝ)*(2:ℝ)^(-(raw.length:ℤ)) := by
  dsimp only
  have hc := bitOutput_correct G V h hV
    (BinaryUnaryLengthMachine.lengthClock (pack (encodeInstance i) (tupleCode v))) i v
  simpa only [nativeOutput,firstPayload_pack,secondPayload_pack,
    BinaryUnaryLengthMachine.lengthClock_length] using hc

end
end AdditiveDichotomyRebuild.BinaryMonomialPhaseCircuit
