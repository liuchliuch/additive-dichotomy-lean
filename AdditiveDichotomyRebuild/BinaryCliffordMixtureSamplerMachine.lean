import AdditiveDichotomyRebuild.BinaryCliffordMixtureSamplerLaw
import AdditiveDichotomyRebuild.BinaryAlgebraicPauliSamplingAlgorithm
import AdditiveDichotomyRebuild.BinaryFiniteLocalPauliCircuitNative
import AdditiveDichotomyRebuild.BinaryConditionalMachine

/-! The actual Pauli-mixture bit program: a physical fair flag selects
one of the two endpoint samplers; the second branch traverses the native
Clifford permutation backwards. Every raw branch is polynomial time. -/
namespace AdditiveDichotomyRebuild.BinaryCliffordMixtureSampler
open GateSemantics ComputationalBitModel CommonUnaryFrame NativeFrameTowerTransport
open PauliSamplingCoordinates CliffordCircuitEstimator BinaryAlgebraicPauliSampling
open BinaryProductBernoulliSampler BinaryFiniteLocalPauliCircuit
open BinaryBlockDecoderMachine BinarySecondBlockDecoder
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)
open BinaryNaturalDivision (bitPolyTime_tail)
open BinaryMonomialMixtureSampler (flagSeedEquiv seedBits_flag)
noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

def branchSampleOutput (V : UnaryFrame) (hV : AlgebraicFrame V) (side : Bool)
    (bits : Binary) : Binary :=
  clockSampleOutput V hV side
    (pack (firstPayload bits) (pack (firstPayload (secondPayload bits))
      (secondPayload (secondPayload bits)).tail))

theorem bitPolyTime_branchSampleOutput (V : UnaryFrame) (hV : AlgebraicFrame V) (side : Bool) :
    BitPolyTime (branchSampleOutput V hV side) := by
  have hr := bitPolyTime_firstPayload.pair
    ((bitPolyTime_firstPayload.comp bitPolyTime_secondPayload).pair
      (bitPolyTime_tail.comp (bitPolyTime_secondPayload.comp bitPolyTime_secondPayload)))
  unfold branchSampleOutput
  simpa only [Function.comp_def,pack,binaryCodec] using
    (bitPolyTime_clockSampleOutput V hV side).comp hr

def reverseSampleOutput (G : GateLibrary) (V : UnaryFrame) (h : LibraryCliffordIn G V)
    (hV : AlgebraicFrame V) (bits : Binary) : Binary :=
  bitOutput G (nativePerms G V h) true
    (pack (firstPayload (secondPayload bits)) (branchSampleOutput V hV true bits))

theorem bitPolyTime_reverseSampleOutput (G : GateLibrary) (V : UnaryFrame)
    (h : LibraryCliffordIn G V) (hV : AlgebraicFrame V) :
    BitPolyTime (reverseSampleOutput G V h hV) := by
  unfold reverseSampleOutput
  simpa only [Function.comp_def,pack,binaryCodec] using
    (bitPolyTime_bitOutput G (nativePerms G V h) true).comp
      ((bitPolyTime_firstPayload.comp bitPolyTime_secondPayload).pair
        (bitPolyTime_branchSampleOutput V hV true))

def mixtureOutput (G : GateLibrary) (V : UnaryFrame) (h : LibraryCliffordIn G V)
    (hV : AlgebraicFrame V) (bits : Binary) : Binary :=
  if decide ((secondPayload (secondPayload bits)).head? = some true) then
    reverseSampleOutput G V h hV bits else branchSampleOutput V hV false bits

theorem bitPolyTime_mixtureOutput (G : GateLibrary) (V : UnaryFrame)
    (h : LibraryCliffordIn G V) (hV : AlgebraicFrame V) :
    BitPolyTime (mixtureOutput G V h hV) := by
  have hg := (BinaryConditionalMachine.bitPolyTime_headEq true).comp
    (bitPolyTime_secondPayload.comp bitPolyTime_secondPayload)
  unfold mixtureOutput
  exact hg.cond (bitPolyTime_reverseSampleOutput G V h hV)
    (bitPolyTime_branchSampleOutput V hV false)

def canonicalPauliConfiguration (V : UnaryFrame) (hV : AlgebraicFrame V)
    {S : Signature} (side : Bool) (i : Instance S) (clock : Binary)
    (seed : Seed ((i.width*3)*(clock.length+1))) : Label i.width :=
  canonicalLabels V hV (if side then i.output else i.input) clock seed

theorem clockSampleOutput_tuple_tail (V : UnaryFrame) (hV : AlgebraicFrame V)
    {S : Signature} (side : Bool) (i : Instance S) (clock tail : Binary)
    (seed : Seed ((i.width*3)*(clock.length+1))) :
    clockSampleOutput V hV side (pack clock (pack (encodeInstance i) (seedBits seed ++ tail))) =
      tupleCode (canonicalPauliConfiguration V hV side i clock seed) :=
  clockSampleOutput_encoded_tail V hV side i clock tail seed

theorem clockSampleOutput_tuple (V : UnaryFrame) (hV : AlgebraicFrame V)
    {S : Signature} (side : Bool) (i : Instance S) (clock : Binary)
    (seed : Seed ((i.width*3)*(clock.length+1))) :
    clockSampleOutput V hV side (pack clock (pack (encodeInstance i) (seedBits seed))) =
      tupleCode (canonicalPauliConfiguration V hV side i clock seed) := by
  simpa only [List.append_nil] using clockSampleOutput_tuple_tail V hV side i clock [] seed

theorem mixtureOutput_encoded_flag_tail (G : GateLibrary) (V : UnaryFrame)
    (h : LibraryCliffordIn G V) (hV : AlgebraicFrame V)
    (i : Instance (nativeSignature G)) (clock tail : Binary) (flag : Bool)
    (seed : Seed ((i.width*3)*(clock.length+1))) :
    mixtureOutput G V h hV (pack clock (pack (encodeInstance i) (flag :: (seedBits seed ++ tail)))) =
      tupleCode (if flag then (circuitPermutation V h i.circuit).symm
        (canonicalPauliConfiguration V hV true i clock seed)
        else canonicalPauliConfiguration V hV false i clock seed) := by
  cases flag
  · simp only [mixtureOutput,firstPayload_pack,secondPayload_pack,List.head?_cons,
      Bool.false_eq_true,ite_false,branchSampleOutput,List.tail_cons]
    exact clockSampleOutput_tuple_tail V hV false i clock tail seed
  · simp only [mixtureOutput,firstPayload_pack,secondPayload_pack,List.head?_cons,
      decide_true,ite_true,reverseSampleOutput,branchSampleOutput,List.tail_cons]
    rw [clockSampleOutput_tuple_tail]
    exact bitOutput_native_reverse G V h i _

theorem mixtureOutput_encoded_flag (G : GateLibrary) (V : UnaryFrame)
    (h : LibraryCliffordIn G V) (hV : AlgebraicFrame V)
    (i : Instance (nativeSignature G)) (clock : Binary) (flag : Bool)
    (seed : Seed ((i.width*3)*(clock.length+1))) :
    mixtureOutput G V h hV (pack clock (pack (encodeInstance i) (flag :: seedBits seed))) =
      tupleCode (if flag then (circuitPermutation V h i.circuit).symm
        (canonicalPauliConfiguration V hV true i clock seed)
        else canonicalPauliConfiguration V hV false i clock seed) := by
  simpa only [List.append_nil] using mixtureOutput_encoded_flag_tail G V h hV i clock [] flag seed

theorem mixtureOutput_encoded_tail (G : GateLibrary) (V : UnaryFrame)
    (h : LibraryCliffordIn G V) (hV : AlgebraicFrame V)
    (i : Instance (nativeSignature G)) (clock tail : Binary)
    (seed : Seed ((i.width*3)*(clock.length+1)+1)) :
    mixtureOutput G V h hV (pack clock (pack (encodeInstance i) (seedBits seed ++ tail))) =
      tupleCode (if (flagSeedEquiv _ seed).1 then (circuitPermutation V h i.circuit).symm
        (canonicalPauliConfiguration V hV true i clock (flagSeedEquiv _ seed).2)
        else canonicalPauliConfiguration V hV false i clock (flagSeedEquiv _ seed).2) := by
  rw [seedBits_flag]
  exact mixtureOutput_encoded_flag_tail G V h hV i clock tail _ _

theorem mixtureOutput_encoded (G : GateLibrary) (V : UnaryFrame)
    (h : LibraryCliffordIn G V) (hV : AlgebraicFrame V)
    (i : Instance (nativeSignature G)) (clock : Binary)
    (seed : Seed ((i.width*3)*(clock.length+1)+1)) :
    mixtureOutput G V h hV (pack clock (pack (encodeInstance i) (seedBits seed))) =
      tupleCode (if (flagSeedEquiv _ seed).1 then (circuitPermutation V h i.circuit).symm
        (canonicalPauliConfiguration V hV true i clock (flagSeedEquiv _ seed).2)
        else canonicalPauliConfiguration V hV false i clock (flagSeedEquiv _ seed).2) := by
  simpa only [List.append_nil] using mixtureOutput_encoded_tail G V h hV i clock [] seed

end
end AdditiveDichotomyRebuild.BinaryCliffordMixtureSampler
