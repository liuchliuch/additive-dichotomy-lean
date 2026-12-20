import AdditiveDichotomyRebuild.StandardThresholdCircuitCells
import AdditiveDichotomyRebuild.BinaryNativeCircuitTransport
import AdditiveDichotomyRebuild.BinaryProductStateSizeClock
import AdditiveDichotomyRebuild.AcceptanceAmplitudeCircuitMachine

/-! Runtime wire labels for the exact fixed-width classical reversible
words. Outputs are escaped application streams, with no binary count
trusted to control a loop. -/
namespace AdditiveDichotomyRebuild.StandardThresholdCircuit
open GateSemantics ComputationalBitModel Computability StandardQuantumGateLibrary
open StandardQuantumToffoli StandardThresholdCircuitGates
open PositiveNativeWordCodec NativeFreshAncillaComposition BinaryNativeCircuitTransport
open BinaryBlockDecoderMachine BinarySecondBlockDecoder BinaryFramedListFold
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)
open BinaryNaturalDivision (bitPolyTime_const)
open BinaryProductStateSize (repeatFixed bitPolyTime_repeatFixed)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

theorem bitPolyTime_pack {f g : Binary → Binary} (hf : BitPolyTime f) (hg : BitPolyTime g) :
    BitPolyTime (fun bits => pack (f bits) (g bits)) := by
  simpa only [pack, binaryCodec] using hf.pair hg

def applicationStream {n : ℕ} (c : Circuit standardLibrary n) : Binary :=
  stream (c.map applicationPayload)

@[simp] theorem applicationStream_append {n : ℕ} (c d : Circuit standardLibrary n) :
    applicationStream (c++d) = applicationStream c ++ applicationStream d := by
  simp only [applicationStream, List.map_append, stream, List.flatMap_append]

theorem applicationStream_encodeCircuit {n : ℕ} (c : Circuit standardLibrary n) :
    afterFirstBlock (encodeCircuit c) = applicationStream c := by
  rw [encodeCircuit_eq]
  exact afterFirstBlock_block_append _ _

def unaryGateStream (g : ℕ) (wire : Binary) : Binary :=
  block (natCodec.put g ++ natCodec.put 1 ++ block wire)

theorem bitPolyTime_unaryGateStream (g : ℕ) : BitPolyTime (unaryGateStream g) := by
  have h := (bitPolyTime_const (natCodec.put g ++ natCodec.put 1)).append
    BinaryCodecMachine.bitPolyTime_block
  unfold unaryGateStream
  simpa only [Function.comp_def, List.append_assoc] using BinaryCodecMachine.bitPolyTime_block.comp h

def xStream (wire : Binary) : Binary :=
  unaryGateStream 0 wire ++ repeatFixed 4 (unaryGateStream 1 wire) ++ unaryGateStream 0 wire

theorem bitPolyTime_xStream : BitPolyTime xStream := by
  unfold xStream
  simpa only [Function.comp_def, List.append_assoc] using
    (bitPolyTime_unaryGateStream 0).append
      (((bitPolyTime_repeatFixed 4).comp (bitPolyTime_unaryGateStream 1)).append (bitPolyTime_unaryGateStream 0))

theorem xStream_encoded {n : ℕ} (i : Fin n) :
    xStream (encodeNat i.val) = applicationStream (Operation.x i).circuit := by
  have hh' : rawApplication (hadamardApplication i) = (0,[i.val]) := rfl
  have ht' : rawApplication (tApplication i) = (1,[i.val]) := rfl
  have hh : block (applicationPayload (hadamardApplication i)) = unaryGateStream 0 (encodeNat i.val) := by
    simp [applicationPayload, hh', unaryGateStream, BinaryNativeApplicationParser.rawApplicationCodec,
      Codec.pair, Codec.list, natCodec, List.append_assoc]
  have ht : block (applicationPayload (tApplication i)) = unaryGateStream 1 (encodeNat i.val) := by
    simp [applicationPayload, ht', unaryGateStream, BinaryNativeApplicationParser.rawApplicationCodec,
      Codec.pair, Codec.list, natCodec, List.append_assoc]
  simp only [xStream, Operation.x, xWord, List.replicate_succ, List.replicate_zero,
    applicationStream, stream, List.cons_append, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
    hh, ht, repeatFixed, List.append_assoc, List.nil_append, List.append_nil]

def cnotStream (bits : Binary) : Binary :=
  block (natCodec.put 2 ++ natCodec.put 2 ++ block (firstPayload bits) ++ block (secondPayload bits))

theorem bitPolyTime_cnotStream : BitPolyTime cnotStream := by
  have h := (bitPolyTime_const (natCodec.put 2 ++ natCodec.put 2)).append
    ((BinaryCodecMachine.bitPolyTime_block.comp bitPolyTime_firstPayload).append
      (BinaryCodecMachine.bitPolyTime_block.comp bitPolyTime_secondPayload))
  unfold cnotStream
  simpa only [Function.comp_def, List.append_assoc] using BinaryCodecMachine.bitPolyTime_block.comp h

theorem cnotStream_encoded {n : ℕ} (i j : Fin n) (h : i ≠ j) :
    cnotStream (pack (encodeNat i.val) (encodeNat j.val)) =
      applicationStream (Operation.cnot i j h).circuit := by
  have ha : rawApplication (cnotApplication i j h) = (2,[i.val,j.val]) := rfl
  simp [cnotStream, firstPayload_pack, secondPayload_pack, applicationStream, Operation.cnot,
    applicationPayload, ha, BinaryNativeApplicationParser.rawApplicationCodec,
    Codec.pair, Codec.list, natCodec, List.append_assoc]

def tripleTransportRequest (bits : Binary) : Binary :=
  pack (natCodec.put 3 ++ block (firstPayload bits) ++ block (firstPayload (secondPayload bits)) ++
      block (secondPayload (secondPayload bits))) toffoliCode

theorem bitPolyTime_tripleTransportRequest : BitPolyTime tripleTransportRequest := by
  have hb := BinaryCodecMachine.bitPolyTime_block
  have hcoords := (bitPolyTime_const (natCodec.put 3)).append
    ((hb.comp bitPolyTime_firstPayload).append
      ((hb.comp (bitPolyTime_firstPayload.comp bitPolyTime_secondPayload)).append
        (hb.comp (bitPolyTime_secondPayload.comp bitPolyTime_secondPayload))))
  unfold tripleTransportRequest
  simpa only [Function.comp_def, List.append_assoc] using bitPolyTime_pack hcoords (bitPolyTime_const toffoliCode)

def toffoliStream (bits : Binary) : Binary :=
  afterFirstBlock (circuitTransportOutput (tripleTransportRequest bits))

theorem bitPolyTime_toffoliStream : BitPolyTime toffoliStream := by
  unfold toffoliStream
  simpa only [Function.comp_def] using bitPolyTime_afterFirstBlock.comp
    (bitPolyTime_circuitTransportOutput.comp bitPolyTime_tripleTransportRequest)

theorem toffoliStream_encoded {n : ℕ} (i j k : Fin n) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    toffoliStream (pack (encodeNat i.val) (pack (encodeNat j.val) (encodeNat k.val))) =
      applicationStream (Operation.toffoli i j k hij hik hjk).circuit := by
  unfold toffoliStream tripleTransportRequest
  simp only [firstPayload_pack, secondPayload_pack]
  have he : encodePlacement (triplePlacement i j k hij hik hjk) =
      natCodec.put 3 ++ block (encodeNat i.val) ++ block (encodeNat j.val) ++ block (encodeNat k.val) := by
    simp [encodePlacement, Codec.list, natCodec, List.append_assoc]
  rw [← he]
  change afterFirstBlock (circuitTransportOutput (pack (encodePlacement (triplePlacement i j k hij hik hjk))
    (encodeCircuit toffoliWord))) = _
  rw [circuitTransportOutput_encoded, applicationStream_encodeCircuit]
  rfl

/-- The compact request is `pack control (pack ifOne (pack ifZero target))`. -/
def muxRequest (control ifOne ifZero target : Binary) : Binary :=
  pack control (pack ifOne (pack ifZero target))

def muxOneRequest (bits : Binary) : Binary :=
  pack (firstPayload bits) (pack (firstPayload (secondPayload bits)) (secondPayload (secondPayload (secondPayload bits))))

def muxZeroRequest (bits : Binary) : Binary :=
  pack (firstPayload bits) (secondPayload (secondPayload bits))

theorem bitPolyTime_muxOneRequest : BitPolyTime muxOneRequest :=
  bitPolyTime_pack bitPolyTime_firstPayload (bitPolyTime_pack
    (bitPolyTime_firstPayload.comp bitPolyTime_secondPayload)
    (bitPolyTime_secondPayload.comp (bitPolyTime_secondPayload.comp bitPolyTime_secondPayload)))

theorem bitPolyTime_muxZeroRequest : BitPolyTime muxZeroRequest :=
  bitPolyTime_pack bitPolyTime_firstPayload (bitPolyTime_secondPayload.comp bitPolyTime_secondPayload)

def muxStream (bits : Binary) : Binary :=
  toffoliStream (muxOneRequest bits) ++ xStream (firstPayload bits) ++
    toffoliStream (muxZeroRequest bits) ++ xStream (firstPayload bits)

theorem bitPolyTime_muxStream : BitPolyTime muxStream := by
  have hx := bitPolyTime_xStream.comp bitPolyTime_firstPayload
  unfold muxStream
  simpa only [Function.comp_def, List.append_assoc] using
    (bitPolyTime_toffoliStream.comp bitPolyTime_muxOneRequest).append
      (hx.append ((bitPolyTime_toffoliStream.comp bitPolyTime_muxZeroRequest).append hx))

theorem muxStream_encoded {n : ℕ} (c u v t : Fin n)
    (hcu : c ≠ u) (hcv : c ≠ v) (hct : c ≠ t) (hut : u ≠ t) (hvt : v ≠ t) :
    muxStream (muxRequest (encodeNat c.val) (encodeNat u.val) (encodeNat v.val) (encodeNat t.val)) =
      applicationStream (mux c u v t hcu hcv hct hut hvt).circuit := by
  simp only [muxStream, muxRequest, muxOneRequest, muxZeroRequest, firstPayload_pack, secondPayload_pack,
    toffoliStream_encoded c u t hcu hct hut, toffoliStream_encoded c v t hcv hct hvt, xStream_encoded,
    mux, Operation.seq_circuit, applicationStream_append, List.append_assoc]

def countedCircuit (bits : Binary) : Binary :=
  block (RationalToDyadic.lengthPayload (AcceptanceAmplitudeCircuit.countStream bits)) ++ bits

theorem bitPolyTime_countedCircuit : BitPolyTime countedCircuit := by
  have h := (BinaryCodecMachine.bitPolyTime_block.comp RationalToDyadic.bitPolyTime_lengthPayload).comp
    AcceptanceAmplitudeCircuit.bitPolyTime_countStream
  unfold countedCircuit
  simpa only [Function.comp_def, id_eq] using h.append bitPolyTime_id

theorem countedCircuit_encoded {n : ℕ} (c : Circuit standardLibrary n) :
    countedCircuit (applicationStream c) = encodeCircuit c := by
  simp only [countedCircuit, applicationStream, RationalToDyadic.lengthPayload_formula,
    AcceptanceAmplitudeCircuit.countStream_length, List.length_map, encodeCircuit_eq, natCodec]

end
end AdditiveDichotomyRebuild.StandardThresholdCircuit
