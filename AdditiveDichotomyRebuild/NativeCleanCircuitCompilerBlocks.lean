import AdditiveDichotomyRebuild.NativeEncodedCleanCompositionPlacement
import AdditiveDichotomyRebuild.NativeEncodedCleanCompositionRepeat

/-! Ordered placement and fresh concatenation with the ambient width
supplied by a physical input word. The variable-length fold counts
actual blocks, and its capacity follows from their serialized sizes. -/
namespace AdditiveDichotomyRebuild.NativeCleanCircuitCompiler

open GateSemantics ComputationalBitModel Computability
open NativeFreshAncillaComposition NativeCleanBlockPlacement NativeEncodedCleanComposition
open PositiveNativeWordCodec BinaryNativeCircuitTransport
open BinaryBlockDecoderMachine BinarySecondBlockDecoder
open BinaryFramedListFold (stream stream_cons stream_nil)
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)
open BinaryNaturalDivision (bitPolyTime_const)
open BinaryBranchingRecursion (bitPolyTime_pack)
open RationalToDyadic (lengthPayload lengthPayload_formula bitPolyTime_lengthPayload)
open BinaryUnaryPolynomialClock (polynomialClock polynomialClock_length bitPolyTime_polynomialClock)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

def placementRequest (clock ports blk : Binary) : Binary := pack clock (pack ports blk)
def localPorts (b : Binary) : Binary := firstPayload (secondPayload b)
def localBlock (b : Binary) : Binary := secondPayload (secondPayload b)

theorem bitPolyTime_localPorts : BitPolyTime localPorts := bitPolyTime_firstPayload.comp bitPolyTime_secondPayload
theorem bitPolyTime_localBlock : BitPolyTime localBlock := bitPolyTime_secondPayload.comp bitPolyTime_secondPayload

def extendPorts (k : ℕ) (bits : Binary) : Binary :=
  let a := auxIn (localBlock bits)
  block (lengthPayload (dataClock k ++ a)) ++
    (afterFirstBlock (localPorts bits) ++ wireRangeOutput (pack (firstPayload bits) a))

theorem bitPolyTime_extendPorts (k : ℕ) : BitPolyTime (extendPorts k) := by
  have ha := bitPolyTime_auxIn.comp bitPolyTime_localBlock
  have hsize := BinaryCodecMachine.bitPolyTime_block.comp (bitPolyTime_lengthPayload.comp
    ((bitPolyTime_const (dataClock k)).append ha))
  have hnew := bitPolyTime_wireRangeOutput.comp (bitPolyTime_pack bitPolyTime_firstPayload ha)
  unfold extendPorts
  simpa only [Function.comp_def] using hsize.append
    ((bitPolyTime_afterFirstBlock.comp bitPolyTime_localPorts).append hnew)

theorem extendPorts_encoded {G : GateLibrary} {k n : ℕ}
    (clock : Binary) (hw : clock.length = n) (p : Placement k n) (u : NativeBlock G k) :
    extendPorts k (placementRequest clock (encodePlacement p) (encodeBlock u)) =
      encodePlacement (blockWires p u.auxiliary) := by
  rw [encodePlacement_blockWires]
  simp only [extendPorts,localPorts,localBlock,placementRequest,firstPayload_pack,secondPayload_pack,
    auxIn_encodeBlock,wireRangeOutput_pack,lengthPayload_formula,List.length_append,
    dataClock,List.length_replicate,encodeBits_length,hw]

def placeBlockOutput (k : ℕ) (bits : Binary) : Binary :=
  blockWord (auxIn (localBlock bits)) (auxOut (localBlock bits))
    (circuitTransportOutput (pack (extendPorts k bits) (gates (localBlock bits))))

theorem bitPolyTime_placeBlockOutput (k : ℕ) : BitPolyTime (placeBlockOutput k) := by
  unfold placeBlockOutput
  exact bitPolyTime_blockWord (bitPolyTime_auxIn.comp bitPolyTime_localBlock)
    (bitPolyTime_auxOut.comp bitPolyTime_localBlock)
    (bitPolyTime_circuitTransportOutput.comp (bitPolyTime_pack (bitPolyTime_extendPorts k)
      (bitPolyTime_gates.comp bitPolyTime_localBlock)))

@[simp] theorem placeBlockOutput_encoded {G : GateLibrary} {k n : ℕ}
    (clock : Binary) (hw : clock.length = n) (p : Placement k n) (u : NativeBlock G k) :
    placeBlockOutput k (placementRequest clock (encodePlacement p) (encodeBlock u)) =
      encodeBlock (placeBlock p u) := by
  unfold placeBlockOutput
  rw [extendPorts_encoded clock hw]
  simp only [localBlock,placementRequest,secondPayload_pack,auxIn_encodeBlock,auxOut_encodeBlock,
    gates_encodeBlock,circuitTransportOutput_encoded]
  rfl

def accumulated (bits : Binary) : Binary := firstPayload (secondPayload bits)
def following (bits : Binary) : Binary := secondPayload (secondPayload bits)

theorem bitPolyTime_accumulated : BitPolyTime accumulated := bitPolyTime_firstPayload.comp bitPolyTime_secondPayload
theorem bitPolyTime_following : BitPolyTime following := bitPolyTime_secondPayload.comp bitPolyTime_secondPayload

def freshPorts (bits : Binary) : Binary :=
  let clock := firstPayload bits
  let p := auxIn (accumulated bits)
  let q := auxIn (following bits)
  block (lengthPayload (clock ++ q)) ++
    (wireRangeOutput (pack [] clock) ++ wireRangeOutput (pack (clock ++ p) q))

theorem bitPolyTime_freshPorts : BitPolyTime freshPorts := by
  have hp := bitPolyTime_auxIn.comp bitPolyTime_accumulated
  have hq := bitPolyTime_auxIn.comp bitPolyTime_following
  have hclock := bitPolyTime_firstPayload
  have hsize := BinaryCodecMachine.bitPolyTime_block.comp (bitPolyTime_lengthPayload.comp (hclock.append hq))
  have hdata := bitPolyTime_wireRangeOutput.comp (bitPolyTime_pack (bitPolyTime_const []) hclock)
  have htail := bitPolyTime_wireRangeOutput.comp (bitPolyTime_pack (hclock.append hp) hq)
  unfold freshPorts
  simpa only [Function.comp_def] using hsize.append (hdata.append htail)

theorem freshPorts_pack (clock left right : Binary) :
    freshPorts (pack clock (pack left right)) = secondPlacement clock.length (pack left right) := by
  simp only [freshPorts,secondPlacement,firstPayload_pack,secondPayload_pack,accumulated,following,
    lengthPayload_formula,List.length_append,dataClock,List.length_replicate,wireRangeOutput_pack]

def composeStep (bits : Binary) : Binary :=
  blockWord (auxIn (accumulated bits) ++ auxIn (following bits))
    (auxOut (accumulated bits) ++ auxOut (following bits))
    (concatWordOutput (pack (gates (accumulated bits))
      (circuitTransportOutput (pack (freshPorts bits) (gates (following bits))))))

theorem bitPolyTime_composeStep : BitPolyTime composeStep := by
  have hx := (bitPolyTime_auxIn.comp bitPolyTime_accumulated).append (bitPolyTime_auxIn.comp bitPolyTime_following)
  have hy := (bitPolyTime_auxOut.comp bitPolyTime_accumulated).append (bitPolyTime_auxOut.comp bitPolyTime_following)
  have hright := bitPolyTime_circuitTransportOutput.comp
    (bitPolyTime_pack bitPolyTime_freshPorts (bitPolyTime_gates.comp bitPolyTime_following))
  have hg := bitPolyTime_concatWordOutput.comp
    (bitPolyTime_pack (bitPolyTime_gates.comp bitPolyTime_accumulated) hright)
  unfold composeStep
  simpa only [Function.comp_def] using bitPolyTime_blockWord hx hy hg

theorem composeStep_encoded {G : GateLibrary} {n : ℕ} (clock : Binary)
    (hw : clock.length = n) (u v : NativeBlock G n) :
    composeStep (pack clock (pack (encodeBlock u) (encodeBlock v))) = encodeBlock (u.thenFresh v) := by
  unfold composeStep
  rw [freshPorts_pack,hw]
  simp only [accumulated,following,firstPayload_pack,secondPayload_pack]
  simpa only [thenFreshOutput,freshGates,firstPayload_pack,secondPayload_pack] using thenFreshOutput_encoded u v

def foldBlocks {G : GateLibrary} {n : ℕ} (blocks : List (NativeBlock G n)) : NativeBlock G n :=
  blocks.foldl NativeBlock.thenFresh (NativeBlock.identity G n)

private theorem foldl_auxiliary {G : GateLibrary} {n : ℕ} (blocks : List (NativeBlock G n))
    (acc : NativeBlock G n) :
    (blocks.foldl NativeBlock.thenFresh acc).auxiliary = acc.auxiliary+(blocks.map NativeBlock.auxiliary).sum := by
  induction blocks generalizing acc with
  | nil => simp
  | cons u us ih => simp only [List.foldl_cons,ih,NativeBlock.thenFresh_auxiliary,List.map_cons,List.sum_cons,Nat.add_assoc]

private theorem foldl_length {G : GateLibrary} {n : ℕ} (blocks : List (NativeBlock G n))
    (acc : NativeBlock G n) :
    (blocks.foldl NativeBlock.thenFresh acc).length = acc.length+(blocks.map NativeBlock.length).sum := by
  induction blocks generalizing acc with
  | nil => simp
  | cons u us ih => simp only [List.foldl_cons,ih,NativeBlock.thenFresh_length,List.map_cons,List.sum_cons,Nat.add_assoc]

@[simp] theorem foldBlocks_auxiliary {G : GateLibrary} {n : ℕ} (blocks : List (NativeBlock G n)) :
    (foldBlocks blocks).auxiliary = (blocks.map NativeBlock.auxiliary).sum := by
  simp [foldBlocks,foldl_auxiliary,NativeBlock.identity]

@[simp] theorem foldBlocks_length {G : GateLibrary} {n : ℕ} (blocks : List (NativeBlock G n)) :
    (foldBlocks blocks).length = (blocks.map NativeBlock.length).sum := by
  rw [foldBlocks,foldl_length]
  simp only [NativeBlock.identity,NativeBlock.length,List.length_nil,Nat.zero_add]

private theorem prefixMeasure_le {G : GateLibrary} {n : ℕ}
    (f : NativeBlock G n → ℕ) (hf : ∀ u, f u ≤ (encodeBlock u).length)
    (blocks : List (NativeBlock G n)) (j : ℕ) :
    ((blocks.take j).map f).sum ≤ (stream (blocks.map encodeBlock)).length := by
  induction blocks generalizing j with
  | nil => simp
  | cons u us ih =>
    cases j with
    | zero => simp
    | succ j =>
      simp only [List.take_succ_cons,List.map_cons,List.sum_cons,stream_cons,List.length_append,length_block]
      have hu := hf u
      have htail := ih j
      omega

def composeCoefficient (G : GateLibrary) : ℕ := 4*gateSizeCoefficient G+24

theorem foldBlocks_prefix_bound {G : GateLibrary} {n : ℕ}
    (blocks : List (NativeBlock G n)) (j : ℕ) :
    (encodeBlock (foldBlocks (blocks.take j))).length ≤
      composeCoefficient G*(n+(stream (blocks.map encodeBlock)).length+1)^2 := by
  let x := n+(stream (blocks.map encodeBlock)).length+1
  let C := gateSizeCoefficient G
  let v := foldBlocks (blocks.take j)
  have hx : 1 ≤ x := by unfold x; omega
  have ha : v.auxiliary ≤ (stream (blocks.map encodeBlock)).length := by
    rw [show v = foldBlocks (blocks.take j) by rfl,foldBlocks_auxiliary]
    exact prefixMeasure_le NativeBlock.auxiliary auxiliary_le_blockEncoding blocks j
  have hl : v.length ≤ x := by
    rw [show v = foldBlocks (blocks.take j) by rfl,foldBlocks_length]
    exact (prefixMeasure_le NativeBlock.length length_le_blockEncoding blocks j).trans (by unfold x; omega)
  have hw : n+v.auxiliary+1 ≤ x := by unfold x; omega
  have ha' : v.auxiliary ≤ x := ha.trans (by unfold x; omega)
  have hcir := encodeCircuit_size_le v.circuit
  change (encodeCircuit v.circuit).length ≤ (2+C*(n+v.auxiliary+1))*v.length+1 at hcir
  have hcir' : (encodeCircuit v.circuit).length ≤ (2+C*x)*x+1 :=
    hcir.trans (Nat.add_le_add_right (Nat.mul_le_mul
      (Nat.add_le_add_left (Nat.mul_le_mul_left C hw) 2) hl) 1)
  change (encodeBlock v).length ≤ (4*C+24)*x^2
  rw [encodeBlock_length]
  calc
    _ ≤ 6*x+4*((2+C*x)*x+1)+6 := by omega
    _ = 4*C*x^2+14*x+10 := by ring
    _ ≤ _ := by
      have hx2 : x ≤ x^2 := by nlinarith
      nlinarith

def capData (b : Binary) : Binary := firstPayload b ++ secondPayload b ++ [false]

theorem bitPolyTime_capData : BitPolyTime capData :=
  (bitPolyTime_firstPayload.append bitPolyTime_secondPayload).append (bitPolyTime_const [false])

def composeCap (G : GateLibrary) : Binary → Binary :=
  polynomialClock (composeCoefficient G) 2 ∘ capData

theorem bitPolyTime_composeCap (G : GateLibrary) : BitPolyTime (composeCap G) :=
  (bitPolyTime_polynomialClock _ _).comp bitPolyTime_capData

def composeInput (G : GateLibrary) (b : Binary) : Binary :=
  BinaryCappedFold.state (firstPayload b) (composeCap G b) emptyBlockCode (secondPayload b)

theorem bitPolyTime_composeInput (G : GateLibrary) : BitPolyTime (composeInput G) :=
  BinaryCappedFold.bitPolyTime_state bitPolyTime_firstPayload (bitPolyTime_composeCap G)
    (bitPolyTime_const _) bitPolyTime_secondPayload

def composeOutput (G : GateLibrary) : Binary → Binary :=
  BinaryCappedFold.foldOutput composeStep ∘ composeInput G

theorem bitPolyTime_composeOutput (G : GateLibrary) : BitPolyTime (composeOutput G) :=
  (BinaryCappedFold.bitPolyTime_foldOutput bitPolyTime_composeStep).comp (bitPolyTime_composeInput G)

private theorem encodeFoldl {G : GateLibrary} {n : ℕ} (clock : Binary) (hw : clock.length = n)
    (blocks : List (NativeBlock G n)) (u : NativeBlock G n) :
    (blocks.map encodeBlock).foldl (BinaryCappedFold.rawUpdate composeStep clock) (encodeBlock u) =
      encodeBlock (blocks.foldl NativeBlock.thenFresh u) := by
  induction blocks generalizing u with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons,List.foldl_cons,BinaryCappedFold.rawUpdate,composeStep_encoded clock hw]
    exact ih (u.thenFresh p)

theorem composeOutput_encoded {G : GateLibrary} {n : ℕ} (clock : Binary) (hw : clock.length = n)
    (blocks : List (NativeBlock G n)) :
    composeOutput G (pack clock (stream (blocks.map encodeBlock))) = encodeBlock (foldBlocks blocks) := by
  simp only [composeOutput,Function.comp_apply,composeInput,firstPayload_pack,secondPayload_pack]
  rw [BinaryCappedFold.foldOutput_uncapped]
  · rw [emptyBlockCode_eq]
    exact encodeFoldl clock hw blocks _
  · intro j _
    rw [← List.map_take,emptyBlockCode_eq,encodeFoldl clock hw]
    simp only [composeCap,Function.comp_apply,capData,firstPayload_pack,secondPayload_pack,
      polynomialClock_length,List.length_append,List.length_singleton,hw]
    exact foldBlocks_prefix_bound blocks j

end
end AdditiveDichotomyRebuild.NativeCleanCircuitCompiler
