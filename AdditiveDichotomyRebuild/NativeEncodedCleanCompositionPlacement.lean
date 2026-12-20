import AdditiveDichotomyRebuild.NativeEncodedCleanComposition
import AdditiveDichotomyRebuild.NativeCleanBlockPlacement

/-! Ordered placement of the data wires extends the same injection by
an actual contiguous printout of all physically present auxiliary wires. -/
namespace AdditiveDichotomyRebuild.NativeEncodedCleanComposition

open GateSemantics ComputationalBitModel Computability NativeFreshAncillaComposition
open NativeCleanBlockPlacement BinaryNativeCircuitTransport PositiveNativeWordCodec
open BinaryBlockDecoderMachine BinarySecondBlockDecoder
open BinaryFramedListFold (stream)
open BinaryNaturalPower (pack)
open BinaryNaturalDivision (bitPolyTime_const)
open BinaryBranchingRecursion (bitPolyTime_pack)
noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem encodePlacement_blockWires {k n : ℕ} (p : Placement k n) (a : ℕ) :
    encodePlacement (blockWires p a) =
      block (encodeNat (k+a)) ++
        (afterFirstBlock (encodePlacement p) ++ wireLabels n a) := by
  simp [encodePlacement,Codec.list,natCodec,wireLabels,stream,List.ofFn_add,List.flatMap_append,
    blockWires,flatMap_natLabels,afterFirstBlock_block_append]

def placeWiresOutput {k n : ℕ} (p : Placement k n) (bits : Binary) : Binary :=
  let a := auxIn bits
  block (RationalToDyadic.lengthPayload (dataClock k ++ a)) ++
    (afterFirstBlock (encodePlacement p) ++ wireRangeOutput (pack (dataClock n) a))

theorem bitPolyTime_placeWiresOutput {k n : ℕ} (p : Placement k n) :
    BitPolyTime (placeWiresOutput p) := by
  have hh := BinaryCodecMachine.bitPolyTime_block.comp
    (RationalToDyadic.bitPolyTime_lengthPayload.comp
      ((bitPolyTime_const (dataClock k)).append bitPolyTime_auxIn))
  have hr := bitPolyTime_wireRangeOutput.comp (bitPolyTime_pack
    (bitPolyTime_const (dataClock n)) bitPolyTime_auxIn)
  unfold placeWiresOutput
  simpa only [Function.comp_def] using hh.append
    ((bitPolyTime_const (afterFirstBlock (encodePlacement p))).append hr)

theorem placeWiresOutput_encoded {G : GateLibrary} {k n : ℕ} (p : Placement k n)
    (u : NativeBlock G k) :
    placeWiresOutput p (encodeBlock u) = encodePlacement (blockWires p u.auxiliary) := by
  rw [encodePlacement_blockWires]
  simp only [placeWiresOutput,auxIn_encodeBlock,wireRangeOutput_pack,
    RationalToDyadic.lengthPayload_formula,List.length_append,encodeBits_length,
    dataClock,List.length_replicate]

def placeOutput {k n : ℕ} (p : Placement k n) (bits : Binary) : Binary :=
  blockWord (auxIn bits) (auxOut bits)
    (circuitTransportOutput (pack (placeWiresOutput p bits) (gates bits)))

theorem bitPolyTime_placeOutput {k n : ℕ} (p : Placement k n) : BitPolyTime (placeOutput p) :=
  bitPolyTime_blockWord bitPolyTime_auxIn bitPolyTime_auxOut
    (bitPolyTime_circuitTransportOutput.comp (bitPolyTime_pack (bitPolyTime_placeWiresOutput p) bitPolyTime_gates))

@[simp] theorem placeOutput_encoded {G : GateLibrary} {k n : ℕ} (p : Placement k n)
    (u : NativeBlock G k) :
    placeOutput p (encodeBlock u) = encodeBlock (placeBlock p u) := by
  simp only [placeOutput,auxIn_encodeBlock,auxOut_encodeBlock,gates_encodeBlock,
    placeWiresOutput_encoded,circuitTransportOutput_encoded]
  rfl

end
end AdditiveDichotomyRebuild.NativeEncodedCleanComposition
