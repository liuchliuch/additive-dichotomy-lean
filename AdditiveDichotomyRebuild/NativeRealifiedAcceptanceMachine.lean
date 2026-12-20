import AdditiveDichotomyRebuild.NativeRealifiedAcceptanceRails
import AdditiveDichotomyRebuild.AcceptanceAmplitudeCircuitMachine
import AdditiveDichotomyRebuild.BinaryNativeCircuitTransport
import AdditiveDichotomyRebuild.NativeCleanCircuitCompilerError

/-! Actual bit generation of the full shared-rebit, dual-rail acceptance
request consumed by the fixed-width clean-gate compiler. No matrix is
formed on the growing register by this bit machine. -/
namespace AdditiveDichotomyRebuild.NativeRealifiedAcceptance
open GateSemantics ComputationalBitModel MainDichotomySpecification Computability
open NativeEncodedCleanComposition NativeFreshAncillaComposition StandardQuantumGateLibrary
open NativeCleanBlockPlacement WeakCompressionBounds
open PositiveNativeWordCodec BinaryNativeCircuitTransport
open BinaryBlockDecoderMachine BinarySecondBlockDecoder BinaryFramedListFold
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)
open BinaryNaturalDivision (bitPolyTime_const sumPayload_pack)
open BinaryBranchingRecursion (bitPolyTime_pack)
open BinaryNativeApplicationParser (skipBlocks bitPolyTime_skipBlocks rawApplicationCodec)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

abbrev Site (n : ℕ) := NativeCleanCircuitCompiler.GateSite realLibrary 6 n

def site {n : ℕ} (a : GateApplication standardLibrary n) :
    Site ((n+1+1)+(n+1+1)) := (a.gate, railPlacement (realPlacement a))

abbrev encodeRealSite {n : ℕ} (s : Site n) : Binary :=
  NativeCleanCircuitCompiler.encodeSite s

def realSchedule (q : QuantumInstance) : List (Site (realWidth q + realWidth q)) :=
  (AcceptanceAmplitudeCircuit.completeWord q.property (asNative q).circuit).map site

private def addCode (x y : Binary) : Binary := BinaryNaturalAddition.sumPayload (pack x y)

private theorem bitPolyTime_addCode {f g : Binary → Binary} (hf : BitPolyTime f) (hg : BitPolyTime g) :
    BitPolyTime (fun bits => addCode (f bits) (g bits)) := by
  simpa only [addCode, Function.comp_def] using BinaryNaturalAddition.bitPolyTime_sumPayload.comp
    (bitPolyTime_pack hf hg)

@[simp] private theorem addCode_encoded (n m : ℕ) :
    addCode (encodeNat n) (encodeNat m) = encodeNat (n+m) := by
  simp only [addCode,sumPayload_pack,decode_encodeNat]

private def gateField (bits : Binary) : Binary := firstPayload (secondPayload bits)
private def firstPortField (bits : Binary) : Binary := firstPayload (skipBlocks 2 (secondPayload bits))
private def secondPortField (bits : Binary) : Binary :=
  if gateField bits = encodeNat 2 then firstPayload (skipBlocks 3 (secondPayload bits)) else firstPayload bits
private def phasePortField (bits : Binary) : Binary := addCode (firstPayload bits) (encodeNat 1)
private def logicalWidthField (bits : Binary) : Binary := addCode (phasePortField bits) (encodeNat 1)

private theorem bitPolyTime_gateField : BitPolyTime gateField :=
  bitPolyTime_firstPayload.comp bitPolyTime_secondPayload
private theorem bitPolyTime_firstPortField : BitPolyTime firstPortField :=
  bitPolyTime_firstPayload.comp ((bitPolyTime_skipBlocks 2).comp bitPolyTime_secondPayload)
private theorem bitPolyTime_secondPortField : BitPolyTime secondPortField := by
  have hp := (BinaryConditionalMachine.bitPolyTime_eq_fixed (encodeNat 2)).comp bitPolyTime_gateField
  have hs := bitPolyTime_firstPayload.comp ((bitPolyTime_skipBlocks 3).comp bitPolyTime_secondPayload)
  unfold secondPortField
  simpa only [Function.comp_def] using hp.ite hs bitPolyTime_firstPayload
private theorem bitPolyTime_phasePortField : BitPolyTime phasePortField :=
  bitPolyTime_addCode bitPolyTime_firstPayload (bitPolyTime_const (encodeNat 1))
private theorem bitPolyTime_logicalWidthField : BitPolyTime logicalWidthField :=
  bitPolyTime_addCode bitPolyTime_phasePortField (bitPolyTime_const (encodeNat 1))

def realSiteOutput (bits : Binary) : Binary :=
  let x := firstPortField bits
  let y := secondPortField bits
  let z := phasePortField bits
  let w := logicalWidthField bits
  pack (gateField bits) (natCodec.put 6 ++ block x ++ block y ++ block z ++
    block (addCode w x) ++ block (addCode w y) ++ block (addCode w z))

theorem bitPolyTime_realSiteOutput : BitPolyTime realSiteOutput := by
  let hb := BinaryCodecMachine.bitPolyTime_block
  have h₀ := hb.comp bitPolyTime_firstPortField
  have h₁ := hb.comp bitPolyTime_secondPortField
  have h₂ := hb.comp bitPolyTime_phasePortField
  have h₃ := hb.comp (bitPolyTime_addCode bitPolyTime_logicalWidthField bitPolyTime_firstPortField)
  have h₄ := hb.comp (bitPolyTime_addCode bitPolyTime_logicalWidthField bitPolyTime_secondPortField)
  have h₅ := hb.comp (bitPolyTime_addCode bitPolyTime_logicalWidthField bitPolyTime_phasePortField)
  unfold realSiteOutput
  simpa only [Function.comp_def, List.append_assoc] using bitPolyTime_pack bitPolyTime_gateField
    ((bitPolyTime_const (natCodec.put 6)).append (h₀.append (h₁.append (h₂.append (h₃.append (h₄.append h₅))))))

theorem encodePlacement_rails {n : ℕ} (p : Placement 3 n) :
    encodePlacement (railPlacement p) =
      natCodec.put 6 ++ block (encodeNat (p 0).val) ++ block (encodeNat (p 1).val) ++ block (encodeNat (p 2).val) ++
        block (encodeNat (n+(p 0).val)) ++ block (encodeNat (n+(p 1).val)) ++ block (encodeNat (n+(p 2).val)) := by
  have h : List.ofFn (fun i => (railPlacement p i).val) =
      [(p 0).val,(p 1).val,(p 2).val,n+(p 0).val,n+(p 1).val,n+(p 2).val] := by
    rw [List.ofFn_add]
    simp only [railPlacement_right, Fin.val_natAdd,
      List.ofFn_succ, List.ofFn_zero, List.cons_append]
    rfl
  rw [encodePlacement, h]
  simp [Codec.list,natCodec,List.append_assoc]

private theorem firstPayload_block (b : Binary) : firstPayload (block b) = b := by
  simpa only [List.append_nil] using firstPayload_block_append b []

set_option maxHeartbeats 2500000 in
theorem realSiteOutput_encoded {n : ℕ} (a : GateApplication standardLibrary n) :
    realSiteOutput (pack (encodeNat n) (applicationPayload a)) = encodeRealSite (site a) := by
  have h₀ : encodeNat 0 ≠ encodeNat 2 := by decide
  have h₁ : encodeNat 1 ≠ encodeNat 2 := by decide
  rcases a with ⟨g,p⟩
  fin_cases g <;>
    simp only [realSiteOutput, encodeRealSite, NativeCleanCircuitCompiler.encodeSite, site, encodePlacement_rails, gateField, firstPortField,
      secondPortField, phasePortField, logicalWidthField, firstPayload_pack, secondPayload_pack, addCode_encoded,
      applicationPayload, rawApplication, rawApplicationCodec, Codec.pair, Codec.list, natCodec,
      List.ofFn_succ, List.ofFn_zero, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.append_nil,
      List.length_cons, List.length_nil, firstPayload_block_append, skipBlocks, afterFirstBlock_block_append,
      firstPayload_block, h₀, h₁, ite_true, ite_false] <;>
    rfl

def realScheduleOutput (bits : Binary) : Binary :=
  BinaryProductEndpoint.ContextMap.output realSiteOutput
    (pack (AcceptanceAmplitudeCircuit.widthOutput bits)
      (afterFirstBlock (AcceptanceAmplitudeCircuit.completeWordOutput bits)))

theorem bitPolyTime_realScheduleOutput : BitPolyTime realScheduleOutput := by
  have hs := bitPolyTime_afterFirstBlock.comp AcceptanceAmplitudeCircuit.bitPolyTime_completeWordOutput
  unfold realScheduleOutput
  simpa only [Function.comp_def] using
    (BinaryProductEndpoint.ContextMap.bitPolyTime_output bitPolyTime_realSiteOutput).comp
      (bitPolyTime_pack AcceptanceAmplitudeCircuit.bitPolyTime_widthOutput hs)

theorem realScheduleOutput_encoded (q : QuantumInstance) :
    realScheduleOutput (encodeInstance q.val) = stream ((realSchedule q).map encodeRealSite) := by
  rw [realScheduleOutput, AcceptanceAmplitudeCircuit.widthOutput_encoded,
    AcceptanceAmplitudeCircuit.completeWordOutput_encoded]
  rw [encodeCircuit_eq]
  simp only [natCodec, afterFirstBlock_block_append]
  unfold realSchedule
  rw [BinaryProductEndpoint.ContextMap.output_pack]
  simp only [List.map_map, Function.comp_def, realSiteOutput_encoded]

theorem realSchedule_length_le (q : QuantumInstance) :
    (realSchedule q).length ≤ (realScheduleOutput (encodeInstance q.val)).length := by
  rw [realScheduleOutput_encoded]
  simpa only [List.length_map] using
    length_le_stream_length ((realSchedule q).map encodeRealSite)

def zeros (bits : Binary) : Binary := AcceptanceAmplitudeCircuit.zeroDataOutput bits
def ones (bits : Binary) : Binary := BinaryUnaryLengthMachine.lengthClock (zeros bits)

def dualInput (bits : Binary) : Binary := zeros bits ++ [false,false,false] ++ ones bits ++ [true,true,true]
def dualOutput (bits : Binary) : Binary := zeros bits ++ [true,false,false] ++ ones bits ++ [false,true,true]

theorem bitPolyTime_dualInput : BitPolyTime dualInput := by
  have h₀ : BitPolyTime zeros := AcceptanceAmplitudeCircuit.bitPolyTime_zeroDataOutput
  have h₁ : BitPolyTime ones := BinaryUnaryLengthMachine.bitPolyTime_lengthClock.comp h₀
  unfold dualInput
  exact ((h₀.append (bitPolyTime_const [false,false,false])).append h₁).append (bitPolyTime_const [true,true,true])

theorem bitPolyTime_dualOutput : BitPolyTime dualOutput := by
  have h₀ : BitPolyTime zeros := AcceptanceAmplitudeCircuit.bitPolyTime_zeroDataOutput
  have h₁ : BitPolyTime ones := BinaryUnaryLengthMachine.bitPolyTime_lengthClock.comp h₀
  unfold dualOutput
  exact ((h₀.append (bitPolyTime_const [true,false,false])).append h₁).append (bitPolyTime_const [false,true,true])

private theorem encodeBits_endpoint {n : ℕ} (b : Binary) (h : b.length = n) :
    encodeBits (PositiveNativeWordInstance.endpoint b h) = b := by
  apply List.ext_getElem
  · simpa using h.symm
  · intro i hi hj
    simp only [encodeBits,List.getElem_ofFn,PositiveNativeWordInstance.endpoint]
    have eval (c : Bool) : decide ((if c then (1 : Bit) else 0) = 1) = c := by cases c <;> rfl
    exact eval b[i]

private theorem encodeBits_railCode {n : ℕ} (x : Bits n) :
    encodeBits (railCode n x) = encodeBits x ++ (encodeBits x).map (!·) := by
  change encodeBits (Fin.append x (flipBit ∘ x)) = _
  rw [encodeBits_append]
  congr 1
  simp only [encodeBits,List.map_ofFn,Function.comp_def]
  congr 1
  funext i
  have eval (b : Bit) : decide (flipBit b = 1) = !decide (b = 1) := by fin_cases b <;> rfl
  exact eval (x i)

theorem dualInput_encoded (q : QuantumInstance) :
    dualInput (encodeInstance q.val) = encodeBits (railCode (realWidth q) (realInput q)) := by
  simp only [dualInput, ones, zeros, AcceptanceAmplitudeCircuit.zeroDataOutput_encoded,
    BinaryUnaryLengthMachine.lengthClock, List.length_replicate, realInput, encodeBits_railCode,
    encodeBits_padEndpoint, encodeBits_endpoint, AcceptanceAmplitudeCircuit.endpointWord, List.map_append,
    List.map_replicate, List.map_cons, List.map_nil, Bool.not_false, List.append_assoc,
    List.cons_append, List.nil_append]

theorem dualOutput_encoded (q : QuantumInstance) :
    dualOutput (encodeInstance q.val) = encodeBits (railCode (realWidth q) (realOutput q)) := by
  simp only [dualOutput, ones, zeros, AcceptanceAmplitudeCircuit.zeroDataOutput_encoded,
    BinaryUnaryLengthMachine.lengthClock, List.length_replicate, realOutput, encodeBits_railCode,
    encodeBits_padEndpoint, encodeBits_endpoint, AcceptanceAmplitudeCircuit.endpointWord, List.map_append,
    List.map_replicate, List.map_cons, List.map_nil, Bool.not_false, Bool.not_true, List.append_assoc,
    List.cons_append, List.nil_append]

/-- Input is `pack accuracy (encodeInstance q.val)`. Output has the exact
clean-gate scheduler protocol with full physical computational endpoints. -/
def realCompileRequest (bits : Binary) : Binary :=
  let data := secondPayload bits
  pack (firstPayload bits) (pack (dualInput data) (pack (dualOutput data) (realScheduleOutput data)))

theorem bitPolyTime_realCompileRequest : BitPolyTime realCompileRequest := by
  unfold realCompileRequest
  simpa only [Function.comp_def] using bitPolyTime_pack bitPolyTime_firstPayload
    (bitPolyTime_pack (bitPolyTime_dualInput.comp bitPolyTime_secondPayload)
      (bitPolyTime_pack (bitPolyTime_dualOutput.comp bitPolyTime_secondPayload)
        (bitPolyTime_realScheduleOutput.comp bitPolyTime_secondPayload)))

theorem realCompileRequest_encoded (q : QuantumInstance) (accuracy : Binary) :
    realCompileRequest (pack accuracy (encodeInstance q.val)) =
      NativeCleanCircuitCompiler.request accuracy (encodeBits (railCode (realWidth q) (realInput q)))
        (encodeBits (railCode (realWidth q) (realOutput q))) (stream ((realSchedule q).map NativeCleanCircuitCompiler.encodeSite)) := by
  simp only [realCompileRequest, firstPayload_pack, secondPayload_pack,
    dualInput_encoded, dualOutput_encoded, realScheduleOutput_encoded, NativeCleanCircuitCompiler.request]

private theorem idealSchedule_fold {n : ℕ} (U : Fin 3 → QubitMatrix 6) (c : Circuit standardLibrary n)
    (V : Operator (Bits ((n+1+1)+(n+1+1)))) :
    (c.map site).foldl (fun A s => operatorPlacement s.2 (Matrix.toEuclideanCLM (𝕜 := ℂ) (U s.1)) * A) V =
      Matrix.toEuclideanCLM (𝕜 := ℂ) (liftedWord U c) * V := by
  induction c generalizing V with
  | nil => simp [liftedWord, Realification.evaluateMatrices]
  | cons a c ih =>
    rw [List.map_cons, List.foldl_cons, ih]
    have he : liftedWord U (a::c) = liftedWord U c * place (railPlacement (realPlacement a)) (U a.gate) := rfl
    rw [operatorPlacement_matrix, he, map_mul, mul_assoc]
    rfl

theorem idealOperator_realSchedule (q : QuantumInstance) (U : Fin 3 → QubitMatrix 6) :
    NativeCleanCircuitCompiler.idealOperator (fun g => Matrix.toEuclideanCLM (𝕜 := ℂ) (U g))
      (realSchedule q) = Matrix.toEuclideanCLM (𝕜 := ℂ) (liftedCompleteMatrix q U) := by
  unfold NativeCleanCircuitCompiler.idealOperator realSchedule liftedCompleteMatrix
  have h := idealSchedule_fold U
    (AcceptanceAmplitudeCircuit.completeWord q.property (asNative q).circuit) 1
  rw [mul_one] at h
  exact h

end
end AdditiveDichotomyRebuild.NativeRealifiedAcceptance
