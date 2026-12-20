import AdditiveDichotomyRebuild.StandardRepeatedTrialsMachine
import AdditiveDichotomyRebuild.StandardRepeatedTrialsLaw
import AdditiveDichotomyRebuild.StandardThresholdCircuitMachine
import AdditiveDichotomyRebuild.StandardThresholdCircuitConcentration
import AdditiveDichotomyRebuild.DyadicSamplingApproximation
import AdditiveDichotomyRebuild.PositiveNativeWordCodecOperations

/-! The actual standard-gate decision circuit prepares disjoint repetitions
of a trial, compares their flags reversibly, and writes to measured wire
zero. Its physical scratch clock and the input trial endpoint charge every
loop of the generator, including on malformed inputs. -/
namespace AdditiveDichotomyRebuild.StandardRepeatedThresholdDecision

open GateSemantics ComputationalBitModel MainDichotomySpecification StandardQuantumGateLibrary
open StandardRepeatedTrials NativeFreshAncillaComposition
open PositiveNativeWordCodec BinaryFramedListFold
open BinaryBlockDecoderMachine BinarySecondBlockDecoder Computability
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack productPayload_pack)
open BinaryNaturalDivision (bitPolyTime_const)
open RationalToDyadic (lengthPayload lengthPayload_formula bitPolyTime_lengthPayload
  increment increment_formula bitPolyTime_increment)
open BinaryUnaryClockMultiplication
open StandardRepeatedTrialsIndex
open StandardThresholdCircuit
open scoped BigOperators Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

abbrev prefixWidth (q : QuantumInstance) (M : ℕ) := 1+M*q.val.width
abbrev scratchWidth (M : ℕ) := (M+1)*(M+1)

private theorem prefixWidth_pos (q : QuantumInstance) (M : ℕ) : 0 < prefixWidth q M := by
  change 0 < 1+M*q.val.width
  omega

private theorem totalWidth_pos (q : QuantumInstance) (M : ℕ) :
    0 < width (prefixWidth q M) M :=
  (prefixWidth_pos q M).trans_le (Nat.le_add_right _ _)

def prefixWire (q : QuantumInstance) (M : ℕ) :
    Placement (prefixWidth q M) (width (prefixWidth q M) M) :=
  Fin.castAddEmb (scratchWidth M)

def thresholdOperation (q : QuantumInstance) (M : ℕ) (cut : Fin (M+1)) :
    Operation (width (prefixWidth q M) M) :=
  threshold (prefixWidth_pos q M) (trialFlag q) cut

def decisionCircuit (q : QuantumInstance) (M : ℕ) (cut : Fin (M+1)) :
    Circuit standardLibrary (width (prefixWidth q M) M) :=
  transportCircuit (prefixWire q M) (repeatedCircuit M q) ++ (thresholdOperation q M cut).circuit

def decisionInstance (q : QuantumInstance) (M : ℕ) (cut : Fin (M+1)) : QuantumInstance :=
  ofCircuit (decisionCircuit q M cut) (totalWidth_pos q M)

def request (clock cutoff trial : Binary) : Binary := pack clock (pack cutoff trial)
def trialClock (bits : Binary) : Binary := firstPayload bits
def rawCutoff (bits : Binary) : Binary := firstPayload (secondPayload bits)
def trialBytes (bits : Binary) : Binary := secondPayload (secondPayload bits)

private theorem bitPolyTime_trialClock : BitPolyTime trialClock := bitPolyTime_firstPayload
private theorem bitPolyTime_rawCutoff : BitPolyTime rawCutoff :=
  bitPolyTime_firstPayload.comp bitPolyTime_secondPayload
private theorem bitPolyTime_trialBytes : BitPolyTime trialBytes :=
  bitPolyTime_secondPayload.comp bitPolyTime_secondPayload

def clampCut (M : ℕ) (rawCut : Binary) : Fin (M+1) :=
  ⟨min (decodeNat rawCut) M, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩

def repeatInput (bits : Binary) : Binary := pack (trialClock bits) (trialBytes bits)

private theorem bitPolyTime_repeatInput : BitPolyTime repeatInput :=
  bitPolyTime_pack bitPolyTime_trialClock bitPolyTime_trialBytes

private def shiftFlag (bits : Binary) : Binary :=
  increment (BinaryNaturalMultiplication.productPayload (pack (secondPayload bits) (firstPayload bits)))

private theorem bitPolyTime_shiftFlag : BitPolyTime shiftFlag := by
  unfold shiftFlag
  simpa only [Function.comp_def] using bitPolyTime_increment.comp
    (BinaryNaturalMultiplication.bitPolyTime_productPayload.comp
      (bitPolyTime_pack bitPolyTime_secondPayload bitPolyTime_firstPayload))

def flagsOutput (bits : Binary) : Binary :=
  BinaryProductEndpoint.ContextMap.output shiftFlag
    (pack (lengthPayload (sourceWidthClock (trialBytes bits))) (indexStream (trialClock bits)))

private theorem bitPolyTime_flagsOutput : BitPolyTime flagsOutput := by
  unfold flagsOutput
  simpa only [Function.comp_def] using
    (BinaryProductEndpoint.ContextMap.bitPolyTime_output bitPolyTime_shiftFlag).comp
      (bitPolyTime_pack (bitPolyTime_lengthPayload.comp
        (bitPolyTime_sourceWidthClock.comp bitPolyTime_trialBytes))
        (bitPolyTime_indexStream.comp bitPolyTime_trialClock))

private theorem range_eq_finRange (m : ℕ) : List.range m = (List.finRange m).map Fin.val := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp

theorem flagsOutput_encoded (clock rawCut : Binary) (q : QuantumInstance) :
    flagsOutput (request clock rawCut (encodeInstance q.val)) =
      flagStream (m := clock.length) (trialFlag q) := by
  simp only [flagsOutput,request,trialClock,trialBytes,firstPayload_pack,secondPayload_pack,
    sourceWidthClock_encoded,lengthPayload_formula,q.val.property.1,indexStream_eq,
    BinaryProductEndpoint.ContextMap.output_pack,shiftFlag,productPayload_pack,increment_formula,
    decode_encodeNat,List.map_map,flagStream,List.ofFn_eq_map,trialFlag_val]
  rw [range_eq_finRange, List.map_map]
  apply congrArg stream
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply,decode_encodeNat]
  change encodeNat (i.val*q.val.width+1) = encodeNat (1+i.val*q.val.width)
  rw [Nat.add_comm]

def thresholdInput (bits : Binary) : Binary :=
  thresholdRequest (trialClock bits) (lengthPayload (repeatedZeros (repeatInput bits)))
    (rawCutoff bits) (flagsOutput bits)

private theorem bitPolyTime_thresholdInput : BitPolyTime thresholdInput := by
  have hp : BitPolyTime (fun bits => lengthPayload (repeatedZeros (repeatInput bits))) := by
    simpa only [Function.comp_def] using
      bitPolyTime_lengthPayload.comp (bitPolyTime_repeatedZeros.comp bitPolyTime_repeatInput)
  exact bitPolyTime_thresholdRequest bitPolyTime_trialClock hp bitPolyTime_rawCutoff bitPolyTime_flagsOutput

theorem thresholdInput_encoded (clock rawCut : Binary) (q : QuantumInstance) :
    thresholdInput (request clock rawCut (encodeInstance q.val)) =
      thresholdRequest clock (encodeNat (prefixWidth q clock.length)) rawCut
        (flagStream (m := clock.length) (trialFlag q)) := by
  rw [thresholdInput,flagsOutput_encoded]
  simp only [request,trialClock,rawCutoff,repeatInput,trialBytes,firstPayload_pack,secondPayload_pack,
    repeatedZeros_encoded,lengthPayload_formula,List.length_replicate]

private def zeroClock (clock : Binary) : Binary :=
  secondPayload (unaryIteration repeatStep (pack (pack [false] []) clock))

private theorem bitPolyTime_zeroClock : BitPolyTime zeroClock := by
  unfold zeroClock
  simpa only [Function.comp_def,id_eq] using bitPolyTime_secondPayload.comp
    ((bitPolyTime_repeatStep.unaryIteration _ repeatStep_intermediateSize).comp
      (bitPolyTime_pack (bitPolyTime_const (pack [false] [])) bitPolyTime_id))

private theorem zeroClock_eq (clock : Binary) : zeroClock clock = List.replicate clock.length false := by
  simp only [zeroClock,unaryIteration,firstPayload_pack,secondPayload_pack]
  generalize clock.length = k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    simp only [repeatStep,firstPayload_pack,secondPayload_pack,firstPayload_iterate,ih,List.replicate_succ']

private def scratchClock (bits : Binary) : Binary := trialClock bits ++ [true]

private theorem bitPolyTime_scratchClock : BitPolyTime scratchClock :=
  bitPolyTime_trialClock.append (bitPolyTime_const [true])

def outputZeros (bits : Binary) : Binary :=
  repeatedZeros (repeatInput bits) ++ zeroClock (multiplyClocks (pack (scratchClock bits) (scratchClock bits)))

private theorem bitPolyTime_outputZeros : BitPolyTime outputZeros := by
  unfold outputZeros
  simpa only [Function.comp_def] using (bitPolyTime_repeatedZeros.comp bitPolyTime_repeatInput).append
      (bitPolyTime_zeroClock.comp (bitPolyTime_multiplyClocks.comp
        (bitPolyTime_pack bitPolyTime_scratchClock bitPolyTime_scratchClock)))

theorem outputZeros_encoded (clock rawCut : Binary) (q : QuantumInstance) :
    outputZeros (request clock rawCut (encodeInstance q.val)) =
      List.replicate (width (prefixWidth q clock.length) clock.length) false := by
  simp only [outputZeros,repeatInput,trialClock,trialBytes,scratchClock,request,firstPayload_pack,
    secondPayload_pack,repeatedZeros_encoded,multiplyClocks_pack,zeroClock_eq,List.length_replicate,
    List.length_append,List.length_singleton,← List.replicate_add]

private theorem encode_prefixTransport {G : GateLibrary} {n s : ℕ} (c : Circuit G n) :
    encodeCircuit (transportCircuit (Fin.castAddEmb s) c) = encodeCircuit c := by
  have h (a : GateApplication G n) :
      applicationPayload (transportApplication (Fin.castAddEmb s) a) = applicationPayload a := by rfl
  simp only [encodeCircuit_eq,transportCircuit,List.length_map,List.map_map,Function.comp_def,h]

def decisionCircuitOutput (bits : Binary) : Binary :=
  concatWordOutput (pack (repeatCircuitOutput (repeatInput bits)) (thresholdOutput (thresholdInput bits)))

private theorem bitPolyTime_decisionCircuitOutput : BitPolyTime decisionCircuitOutput := by
  unfold decisionCircuitOutput
  simpa only [Function.comp_def] using bitPolyTime_concatWordOutput.comp
    (bitPolyTime_pack (bitPolyTime_repeatCircuitOutput.comp bitPolyTime_repeatInput)
      (bitPolyTime_thresholdOutput.comp bitPolyTime_thresholdInput))

theorem decisionCircuitOutput_encoded (clock rawCut : Binary) (q : QuantumInstance) :
    decisionCircuitOutput (request clock rawCut (encodeInstance q.val)) =
      encodeCircuit (decisionCircuit q clock.length (clampCut clock.length rawCut)) := by
  rw [decisionCircuitOutput,thresholdInput_encoded]
  have hrep : repeatInput (request clock rawCut (encodeInstance q.val)) =
      pack clock (encodeInstance q.val) := by
    simp only [repeatInput,request,trialClock,trialBytes,firstPayload_pack,secondPayload_pack]
  rw [hrep,repeatCircuitOutput_encoded,thresholdOutput_raw_cutoff (prefixWidth_pos q clock.length)
    clock rfl]
  rw [← encode_prefixTransport (s := scratchWidth clock.length) (repeatedCircuit clock.length q),
    concatWordOutput_circuit_encoded]
  rfl

/-- Output is the original quantum-instance syntax, with both complete
endpoint fields and a chronological gate list. -/
def output (bits : Binary) : Binary :=
  PositiveNativeWordInstance.instanceOutput (PositiveNativeWordInstance.request
    (lengthPayload (outputZeros bits)) (outputZeros bits) (outputZeros bits) (decisionCircuitOutput bits))

theorem bitPolyTime_output : BitPolyTime output := by
  unfold output PositiveNativeWordInstance.request
  simpa only [Function.comp_def] using PositiveNativeWordInstance.bitPolyTime_instanceOutput.comp
    (bitPolyTime_pack (bitPolyTime_lengthPayload.comp bitPolyTime_outputZeros)
      (bitPolyTime_pack bitPolyTime_outputZeros
        (bitPolyTime_pack bitPolyTime_outputZeros bitPolyTime_decisionCircuitOutput)))

theorem output_encoded (clock rawCut : Binary) (q : QuantumInstance) :
    output (request clock rawCut (encodeInstance q.val)) =
      encodeInstance (decisionInstance q clock.length (clampCut clock.length rawCut)).val := by
  simp only [output,outputZeros_encoded,decisionCircuitOutput_encoded,lengthPayload_formula,
    List.length_replicate,decisionInstance]
  exact (encode_ofCircuit _ _).symm

theorem output_decodes (clock rawCut : Binary) (q : QuantumInstance) :
    decodeInstance standardSignature (output (request clock rawCut (encodeInstance q.val))) =
      some (decisionInstance q clock.length (clampCut clock.length rawCut)).val := by
  rw [output_encoded,decode_encode_instance]

private theorem action_injective {n : ℕ} (O : Operation n) : Function.Injective O.action := by
  intro x y h
  have he (w : Bits n) : evaluate O.circuit w x = evaluate O.circuit w y := by
    rw [O.evaluate_eq,StandardThresholdCircuitGates.basisMap_one_apply,
      StandardThresholdCircuitGates.basisMap_one_apply,h]
  have hs : (evaluate O.circuit)ᴴ * evaluate O.circuit = 1 :=
    (evaluate_isUnitary O.circuit).1
  have hxy : ((evaluate O.circuit)ᴴ * evaluate O.circuit) x x =
      ((evaluate O.circuit)ᴴ * evaluate O.circuit) x y := by
    simp only [Matrix.mul_apply,he]
  rw [hs,Matrix.one_apply_eq] at hxy
  by_contra hne
  rw [Matrix.one_apply_ne hne] at hxy
  exact one_ne_zero hxy

private theorem amplitude_after {n : ℕ} (c : Circuit standardLibrary n) (O : Operation n)
    (x y : Bits n) :
    evaluate (c++O.circuit) (O.action x) y = evaluate c x y := by
  classical
  rw [evaluate_append,O.evaluate_eq,Matrix.mul_apply,Finset.sum_eq_single x]
  · simp [StandardThresholdCircuitGates.basisMap_one_apply]
  · intro a _ ha
    have hn : O.action x ≠ O.action a := fun h => ha ((action_injective O h).symm)
    simp [StandardThresholdCircuitGates.basisMap_one_apply,hn]
  · simp

private theorem agreeOff_prefix {n s : ℕ} (y : Bits n) (a : Bits s) :
    AgreeOff (Fin.castAddEmb s) (Fin.append y a) (fun _ => 0) ↔ a = fun _ => 0 := by
  constructor
  · intro h
    funext j
    have hn : ¬∃ i : Fin n, Fin.castAddEmb s i = Fin.natAdd n j := by
      rintro ⟨i,he⟩
      have hv := congrArg Fin.val he
      simp only [Fin.coe_castAddEmb,Fin.val_castAdd,Fin.val_natAdd] at hv
      omega
    simpa only [Fin.append_right] using h (Fin.natAdd n j) hn
  · intro h i hi
    revert hi
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · intro hn
      exact (hn ⟨j,rfl⟩).elim
    · intro _
      rw [Fin.append_right,h]

private theorem padded_amplitude {n s : ℕ} (c : Circuit standardLibrary n)
    (y : Bits n) (a : Bits s) :
    evaluate (transportCircuit (Fin.castAddEmb s) c) (Fin.append y a) (fun _ => 0) =
      if a = (fun _ => 0) then evaluate c y (fun _ => 0) else 0 := by
  rw [evaluate_transportCircuit,place,agreeOff_prefix]
  have hr : restrict (Fin.castAddEmb s) (Fin.append y a) = y := by
    funext i
    exact Fin.append_left y a i
  have hr0 : restrict (Fin.castAddEmb s) (fun _ => 0) = (fun _ : Fin n => 0) := rfl
  by_cases h : a = (fun _ => 0)
  · simp only [ite_eq_left h,hr,hr0]
  · simp only [ite_eq_right h]

def boolBit (b : Bool) : Bit := if b then 1 else 0

@[simp] theorem boolBit_decide (b : Bit) : boolBit (decide (b = 1)) = b := by
  fin_cases b <;> decide

private theorem outputWire_prefix (q : QuantumInstance) (M : ℕ) :
    outputWire (prefixWidth q M) M (prefixWidth_pos q M) = prefixWire q M 0 := Fin.ext rfl

private theorem threshold_output_append_zero (q : QuantumInstance) (M : ℕ)
    (cut : Fin (M+1)) (y : Bits (prefixWidth q M)) (hy : y 0 = 0) :
    (thresholdOperation q M cut).action (Fin.append y (fun _ : Fin (scratchWidth M) => 0))
        (outputWire (prefixWidth q M) M (prefixWidth_pos q M)) = 1 ↔
      cut.val ≤ estimatedCount boolBit (trialOutcomes q y) := by
  let x := Fin.append y (fun _ : Fin (scratchWidth M) => 0)
  have hs : zeroScratch (n := prefixWidth q M) (m := M) x := by
    intro i j
    exact Fin.append_right y _ (finProdFinEquiv (i,j))
  have hz : x (outputWire (prefixWidth q M) M (prefixWidth_pos q M)) = 0 := by
    rw [outputWire_prefix]
    simpa only [x,prefixWire,Fin.coe_castAddEmb,Fin.append_left] using hy
  have he : (fun i => x (flag (trialFlag q) i)) = fun i => boolBit (trialOutcomes q y i) := by
    funext i
    simp only [x,flag,Fin.append_left,trialOutcomes,boolBit_decide]
  have hc := threshold_correct (prefixWidth_pos q M) (trialFlag q) cut x hs hz
  rw [he] at hc
  exact hc

private theorem acceptance_mass (q : QuantumInstance) (M : ℕ) (cut : Fin (M+1)) :
    acceptance (decisionInstance q M cut) =
      ∑ y : Bits (prefixWidth q M), if cut.val ≤ estimatedCount boolBit (trialOutcomes q y) then
        ‖evaluate (repeatedCircuit M q) y (fun _ => 0)‖^2 else 0 := by
  classical
  let n := prefixWidth q M
  let C := transportCircuit (prefixWire q M) (repeatedCircuit M q)
  let O := thresholdOperation q M cut
  let e := Equiv.ofBijective O.action ⟨action_injective O,Finite.surjective_of_injective (action_injective O)⟩
  let out := outputWire n M (prefixWidth_pos q M)
  let g (y : Bits (width n M)) : ℝ :=
    if y out = 1 then ‖evaluate (C++O.circuit) y (fun _ => 0)‖^2 else 0
  let f (y : Bits (width n M)) : ℝ :=
    if O.action y out = 1 then ‖evaluate C y (fun _ => 0)‖^2 else 0
  have he : (∑ y, g (e y)) = ∑ y, f y := by
    apply Finset.sum_congr rfl
    intro y _
    change (if O.action y out = 1 then ‖evaluate (C++O.circuit) (O.action y) (fun _ => 0)‖^2 else 0) = _
    simp only [amplitude_after,f]
  rw [decisionInstance,acceptance_ofCircuit]
  change (∑ y, g y) = _
  rw [← Equiv.sum_comp e g,he]
  rw [← Equiv.sum_comp (bitsEquiv n (scratchWidth M)).symm f,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.sum_eq_single (fun _ : Fin (scratchWidth M) => (0 : Bit))]
  · simp only [f,bitsEquiv_symm_apply,C,prefixWire,padded_amplitude,ite_true]
    by_cases hy : y 0 = 0
    · simp only [show O.action (Fin.append y (fun _ : Fin (scratchWidth M) => 0)) out = 1 ↔
          cut.val ≤ estimatedCount boolBit (trialOutcomes q y) from
        threshold_output_append_zero q M cut y hy]
    · have hz : evaluate (repeatedCircuit M q) y (fun _ => 0) = 0 := by
        rw [evaluate_repeatedCircuit]
        simp [hy]
      simp [hz]
  · intro a _ ha
    simp [f,C,prefixWire,padded_amplitude,ha]
  · simp

open DyadicSamplingApproximation MeasureTheory ProbabilityTheory

def trialLaw (q : QuantumInstance) : FiniteLaw Bool where
  mass := trialMass q
  nonneg b := by cases b <;> simp [trialMass,acceptance_nonneg,acceptance_le_one]
  total := by simp [trialMass]

def trialPMF (q : QuantumInstance) : PMF Bool := (trialLaw q).toPMF

theorem trialPMF_expectation (q : QuantumInstance) :
    ∫ b, indicator boolBit b ∂(trialPMF q).toMeasure = acceptance q := by
  rw [PMF.integral_eq_sum]
  simp [trialPMF,trialLaw,trialMass,indicator,boolBit]

/-- Exact acceptance in the original quantum model is the comparison
event for the actual iid trial law. -/
theorem acceptance_decisionInstance (q : QuantumInstance) (M : ℕ) (cut : Fin (M+1)) :
    acceptance (decisionInstance q M cut) =
      (MixtureConcentration.iidLaw (trialPMF q) M).real
        {b | cut.val ≤ estimatedCount boolBit b} := by
  rw [acceptance_mass,trialPMF,← FiniteLaw.iid_toMeasure,FiniteLaw.event_toMeasure_real]
  simpa only [decide_eq_true_eq,FiniteLaw.event,FiniteLaw.iid,FiniteLaw.pi,trialLaw] using
    repeated_predicate_mass M q (fun b => decide (cut.val ≤ estimatedCount boolBit b))

end
end AdditiveDichotomyRebuild.StandardRepeatedThresholdDecision
