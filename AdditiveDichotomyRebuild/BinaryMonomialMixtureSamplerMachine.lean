import AdditiveDichotomyRebuild.BinaryMonomialMixtureSamplerLaw
import AdditiveDichotomyRebuild.BinaryConditionalMachine

/-! The actual monomial-mixture program consumes the first physical random
bit as a fair branch flag, runs the appropriate endpoint sampler on the
remaining bits, and traverses the original circuit backwards in the second
branch. Every constituent is a proved polynomial-time finite bit machine. -/
namespace AdditiveDichotomyRebuild.BinaryMonomialMixtureSampler
open GateSemantics ComputationalBitModel CommonUnaryFrame NativeFrameTowerTransport
open BinaryAlgebraicBasisSampling BinaryProductBernoulliSampler
open BinaryFiniteLocalPermutationCircuit MonomialCircuitEstimator
open BinaryBlockDecoderMachine BinarySecondBlockDecoder
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)
open BinaryNaturalDivision (bitPolyTime_tail)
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

def reverseSampleOutput (G : GateLibrary) (V : UnaryFrame) (h : LibraryMonomialIn G V)
    (hV : AlgebraicFrame V) (bits : Binary) : Binary :=
  bitOutput G (nativePerms G V h) true
    (pack (firstPayload (secondPayload bits)) (branchSampleOutput V hV true bits))

theorem bitPolyTime_reverseSampleOutput (G : GateLibrary) (V : UnaryFrame)
    (h : LibraryMonomialIn G V) (hV : AlgebraicFrame V) :
    BitPolyTime (reverseSampleOutput G V h hV) := by
  unfold reverseSampleOutput
  simpa only [Function.comp_def,pack,binaryCodec] using
    (bitPolyTime_bitOutput G (nativePerms G V h) true).comp
      ((bitPolyTime_firstPayload.comp bitPolyTime_secondPayload).pair
        (bitPolyTime_branchSampleOutput V hV true))

def mixtureOutput (G : GateLibrary) (V : UnaryFrame) (h : LibraryMonomialIn G V)
    (hV : AlgebraicFrame V) (bits : Binary) : Binary :=
  if decide ((secondPayload (secondPayload bits)).head? = some true) then
    reverseSampleOutput G V h hV bits else branchSampleOutput V hV false bits

theorem bitPolyTime_mixtureOutput (G : GateLibrary) (V : UnaryFrame)
    (h : LibraryMonomialIn G V) (hV : AlgebraicFrame V) :
    BitPolyTime (mixtureOutput G V h hV) := by
  have hg := (BinaryConditionalMachine.bitPolyTime_headEq true).comp
    (bitPolyTime_secondPayload.comp bitPolyTime_secondPayload)
  unfold mixtureOutput
  exact hg.cond (bitPolyTime_reverseSampleOutput G V h hV)
    (bitPolyTime_branchSampleOutput V hV false)

def canonicalBasisConfiguration (V : UnaryFrame) (hV : AlgebraicFrame V)
    {S : Signature} (side : Bool) (i : Instance S) (clock : Binary)
    (seed : Seed (i.width*(clock.length+1))) : Bits i.width :=
  ofBooleanConfiguration (canonicalTableOutput (basisTable V hV) clock i.width
    (basisIndices V hV (if side then i.output else i.input)) seed)

theorem clockSampleOutput_tuple (V : UnaryFrame) (hV : AlgebraicFrame V)
    {S : Signature} (side : Bool) (i : Instance S) (clock : Binary)
    (seed : Seed (i.width*(clock.length+1))) :
    clockSampleOutput V hV side (pack clock (pack (encodeInstance i) (seedBits seed))) =
      tupleCode (canonicalBasisConfiguration V hV side i clock seed) := by
  rw [clockSampleOutput_encoded,canonicalBasisConfiguration,tupleCode_ofBooleanConfiguration]

theorem mixtureOutput_encoded_flag (G : GateLibrary) (V : UnaryFrame)
    (h : LibraryMonomialIn G V) (hV : AlgebraicFrame V)
    (i : Instance (nativeSignature G)) (clock : Binary) (flag : Bool)
    (seed : Seed (i.width*(clock.length+1))) :
    mixtureOutput G V h hV (pack clock (pack (encodeInstance i) (flag :: seedBits seed))) =
      tupleCode (if flag then (circuitTable V h i.circuit).perm.symm
        (canonicalBasisConfiguration V hV true i clock seed)
        else canonicalBasisConfiguration V hV false i clock seed) := by
  cases flag
  · simp only [mixtureOutput,firstPayload_pack,secondPayload_pack,List.head?_cons,
      Bool.false_eq_true,ite_false,branchSampleOutput,List.tail_cons]
    exact clockSampleOutput_tuple V hV false i clock seed
  · simp only [mixtureOutput,firstPayload_pack,secondPayload_pack,List.head?_cons,
      decide_true,ite_true,reverseSampleOutput,branchSampleOutput,List.tail_cons]
    rw [clockSampleOutput_tuple]
    exact bitOutput_native_reverse G V h i _

theorem mixtureOutput_encoded (G : GateLibrary) (V : UnaryFrame)
    (h : LibraryMonomialIn G V) (hV : AlgebraicFrame V)
    (i : Instance (nativeSignature G)) (clock : Binary)
    (seed : Seed (i.width*(clock.length+1)+1)) :
    mixtureOutput G V h hV (pack clock (pack (encodeInstance i) (seedBits seed))) =
      tupleCode (if (flagSeedEquiv _ seed).1 then (circuitTable V h i.circuit).perm.symm
        (canonicalBasisConfiguration V hV true i clock (flagSeedEquiv _ seed).2)
        else canonicalBasisConfiguration V hV false i clock (flagSeedEquiv _ seed).2) := by
  rw [seedBits_flag]
  exact mixtureOutput_encoded_flag G V h hV i clock _ _

end
end AdditiveDichotomyRebuild.BinaryMonomialMixtureSampler
