import AdditiveDichotomyRebuild.BinaryMonomialPhaseCircuitData

/-! Actual fixed local phase selection and simultaneous configuration /
rounded-phase update. All local symbols are read from the old array. -/
namespace AdditiveDichotomyRebuild.BinaryMonomialPhaseCircuit

open ComputationalBitModel GateSemantics MonomialCircuitEstimator NativeFrameTowerTransport
open BinaryBlockDecoderMachine BinarySecondBlockDecoder BinaryConditionalMachine
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)
open BinaryNaturalDivision (bitPolyTime_const)
open BinaryComplexFixedPrecision (Numerator pairCodec value multiply multiplyOutput)
open BinaryAlgebraicComplexFixedPrecision (diskPairOutput targetClock)
open BinaryFiniteLocalPermutationCircuit (nativePerms tupleCode arrayCode localKey)
open BinaryProductGateUpdate (clockField bitPolyTime_clockField clockField_request gatePayload
  bitPolyTime_gatePayload gatePayload_encoded request arrayField)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

def phaseEntries (G : GateLibrary) (V : UnaryFrame) (h : LibraryMonomialIn G V)
    (hV : AlgebraicFrame V) (g : Fin G.size) : List (Binary × (Binary → Binary)) :=
  (Finset.univ : Finset (Bits (G.arity g))).toList.map (fun x =>
    (tupleCode x, fun bits => diskPairOutput ((nativeTable G V h g).phase x)
      (nativePhase_algebraic G V h hV g x) (clockField bits)))

def phaseBranch (G : GateLibrary) (V : UnaryFrame) (h : LibraryMonomialIn G V)
    (hV : AlgebraicFrame V) (g : Fin G.size) : Binary → Binary :=
  dispatchBy (localKey (k := G.arity g)) (fun _ => pairCodec.put (0,0)) (phaseEntries G V h hV g)

theorem bitPolyTime_phaseBranch (G : GateLibrary) (V : UnaryFrame) (h : LibraryMonomialIn G V)
    (hV : AlgebraicFrame V) (g : Fin G.size) : BitPolyTime (phaseBranch G V h hV g) := by
  apply bitPolyTime_dispatchBy (BinaryFiniteLocalPermutationCircuit.bitPolyTime_readPorts _)
    (bitPolyTime_const _)
  intro entry he
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp he
  exact (BinaryAlgebraicComplexFixedPrecision.bitPolyTime_diskPairOutput _ _).comp bitPolyTime_clockField

theorem phaseBranch_on_encoded (G : GateLibrary) (V : UnaryFrame) (h : LibraryMonomialIn G V)
    (hV : AlgebraicFrame V) {n : ℕ} (a : GateApplication G n) (clock : Binary) (v : Bits n) :
    phaseBranch G V h hV a.gate
      (request clock (arrayCode v) (BinaryFiniteLocalPermutationCircuit.encodeApplication a)) =
      pairCodec.put (phaseNumerator G V h hV clock a.gate (restrict a.placement v)) := by
  rw [phaseBranch]
  have he := BinaryFiniteLocalPermutationCircuit.dispatchBy_eq_of_mem
    (localKey (k := G.arity a.gate)) (fun _ => pairCodec.put (0,0))
    (phaseEntries G V h hV a.gate)
    (by
      simp only [phaseEntries,List.map_map,Function.comp_def]
      exact (Finset.nodup_toList _).map (BinaryFiniteLocalPermutationCircuit.tupleCode_injective _))
    (tupleCode (restrict a.placement v))
    (fun bits => diskPairOutput ((nativeTable G V h a.gate).phase (restrict a.placement v))
      (nativePhase_algebraic G V h hV a.gate (restrict a.placement v)) (clockField bits))
    (by exact List.mem_map.mpr ⟨restrict a.placement v,by simp,rfl⟩)
    (request clock (arrayCode v) (BinaryFiniteLocalPermutationCircuit.encodeApplication a))
    (BinaryFiniteLocalPermutationCircuit.localKey_on_encoded a clock v)
  rw [he,clockField_request,BinaryAlgebraicComplexFixedPrecision.diskPairOutput_formula]
  rfl

def phaseBranches (G : GateLibrary) (V : UnaryFrame) (h : LibraryMonomialIn G V)
    (hV : AlgebraicFrame V) : List (ℕ × (Binary → Binary)) :=
  List.ofFn (fun g : Fin G.size => (g.val,phaseBranch G V h hV g))

def phaseOutput (G : GateLibrary) (V : UnaryFrame) (h : LibraryMonomialIn G V)
    (hV : AlgebraicFrame V) : Binary → Binary :=
  dispatchNatural gatePayload (fun _ => pairCodec.put (0,0)) (phaseBranches G V h hV)

theorem bitPolyTime_phaseOutput (G : GateLibrary) (V : UnaryFrame) (h : LibraryMonomialIn G V)
    (hV : AlgebraicFrame V) : BitPolyTime (phaseOutput G V h hV) := by
  apply bitPolyTime_dispatchNatural bitPolyTime_gatePayload (bitPolyTime_const _)
  intro entry he
  obtain ⟨g,rfl⟩ := List.mem_ofFn.mp he
  exact bitPolyTime_phaseBranch G V h hV g

theorem phaseOutput_on_encoded (G : GateLibrary) (V : UnaryFrame) (h : LibraryMonomialIn G V)
    (hV : AlgebraicFrame V) {n : ℕ} (a : GateApplication G n) (clock : Binary) (v : Bits n) :
    phaseOutput G V h hV
      (request clock (arrayCode v) (BinaryFiniteLocalPermutationCircuit.encodeApplication a)) =
      pairCodec.put (phaseNumerator G V h hV clock a.gate (restrict a.placement v)) := by
  have he := BinaryAlgebraicTableLookup.dispatchNatural_eq_of_mem gatePayload
    (fun _ => pairCodec.put (0,0)) (phaseBranches G V h hV)
    (by
      simp only [phaseBranches,List.map_ofFn,Function.comp_def]
      exact List.nodup_ofFn_ofInjective Fin.val_injective)
    a.gate.val (phaseBranch G V h hV a.gate) (List.mem_ofFn.mpr ⟨a.gate,rfl⟩)
    (request clock (arrayCode v) (BinaryFiniteLocalPermutationCircuit.encodeApplication a))
    (gatePayload_encoded a clock (arrayCode v))
  exact he.trans (phaseBranch_on_encoded G V h hV a clock v)

def oldData (bits : Binary) : Binary := firstPayload (secondPayload bits)
def oldAccumulator (bits : Binary) : Binary := secondPayload (oldData bits)
def gateRequest (bits : Binary) : Binary :=
  request (firstPayload bits) (firstPayload (oldData bits)) (secondPayload (secondPayload bits))

theorem bitPolyTime_oldData : BitPolyTime oldData := bitPolyTime_firstPayload.comp bitPolyTime_secondPayload
theorem bitPolyTime_oldAccumulator : BitPolyTime oldAccumulator :=
  bitPolyTime_secondPayload.comp bitPolyTime_oldData
theorem bitPolyTime_gateRequest : BitPolyTime gateRequest := by
  unfold gateRequest request
  simpa only [pack,binaryCodec,Function.comp_def] using bitPolyTime_firstPayload.pair
    ((bitPolyTime_firstPayload.comp bitPolyTime_oldData).pair
      (bitPolyTime_secondPayload.comp bitPolyTime_secondPayload))

def stepOutput (G : GateLibrary) (V : UnaryFrame) (h : LibraryMonomialIn G V)
    (hV : AlgebraicFrame V) (bits : Binary) : Binary :=
  pack (BinaryFiniteLocalPermutationCircuit.gateOutput G (nativePerms G V h) (gateRequest bits))
    (multiplyOutput (phaseOutput G V h hV (gateRequest bits) ++
      (oldAccumulator bits ++ block (targetClock (firstPayload bits)))))

theorem bitPolyTime_stepOutput (G : GateLibrary) (V : UnaryFrame) (h : LibraryMonomialIn G V)
    (hV : AlgebraicFrame V) : BitPolyTime (stepOutput G V h hV) := by
  have hg := (BinaryFiniteLocalPermutationCircuit.bitPolyTime_gateOutput G (nativePerms G V h)).comp bitPolyTime_gateRequest
  have hp := (bitPolyTime_phaseOutput G V h hV).comp bitPolyTime_gateRequest
  have hc := BinaryCodecMachine.bitPolyTime_block.comp
    (BinaryAlgebraicComplexFixedPrecision.bitPolyTime_targetClock.comp bitPolyTime_firstPayload)
  have hm := BinaryComplexFixedPrecision.bitPolyTime_multiplyOutput.comp
    (hp.append (bitPolyTime_oldAccumulator.append hc))
  unfold stepOutput
  simpa only [Function.comp_def,pack,binaryCodec] using hg.pair hm

theorem stepOutput_on_encoded (G : GateLibrary) (V : UnaryFrame) (h : LibraryMonomialIn G V)
    (hV : AlgebraicFrame V) {n : ℕ} (a : GateApplication G n) (clock : Binary) (v : Bits n)
    (initial : Numerator) :
    stepOutput G V h hV (pack clock (pack (pack (arrayCode v) (pairCodec.put initial))
      (BinaryFiniteLocalPermutationCircuit.encodeApplication a))) =
      pack (arrayCode (BinaryFiniteLocalPermutationCircuit.step (nativePerms G V h) a v))
        (pairCodec.put (multiply (phaseNumerator G V h hV clock a.gate (restrict a.placement v))
          initial (clock.length+4))) := by
  simp only [stepOutput,gateRequest,oldAccumulator,oldData,firstPayload_pack,secondPayload_pack]
  have hg := BinaryFiniteLocalPermutationCircuit.gateOutput_on_encoded G (nativePerms G V h) a clock v
  change BinaryFiniteLocalPermutationCircuit.gateOutput G (nativePerms G V h)
    (request clock (arrayCode v) (BinaryFiniteLocalPermutationCircuit.encodeApplication a)) = _ at hg
  rw [hg,phaseOutput_on_encoded,
    BinaryComplexFixedPrecision.multiplyOutput_on_encoded,
    BinaryAlgebraicComplexFixedPrecision.targetClock_length]

end
end AdditiveDichotomyRebuild.BinaryMonomialPhaseCircuit
