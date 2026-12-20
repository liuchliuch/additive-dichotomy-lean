import AdditiveDichotomyRebuild.PositiveNativeWordCodec
import AdditiveDichotomyRebuild.SignedWordCommutatorStability

/-! Actual finite-machine operations on the exact signed native word codec.
Only physical escaped streams are traversed. List counts are preserved or
added by the existing binary arithmetic machine and never control a loop. -/
namespace AdditiveDichotomyRebuild.PositiveNativeWordCodec

open GateSemantics PositiveWordSubstitution ComputationalBitModel Computability
open BinaryBlockDecoderMachine BinarySecondBlockDecoder BinaryFramedListFold
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)
open BinaryNaturalDivision (bitPolyTime_const sumPayload_pack)
open SignedWordCommutatorStability (inverseApplication inverseWord commutatorWord)

/-- Compile any fixed signed-letter map to the actual finite dispatch program. -/
noncomputable def mapSignedItem (G : GateLibrary) (n : ℕ)
    (f : SignedApplication G n → SignedApplication G n) : Binary → Binary :=
  signedDispatch G n id (fun _ => []) (fun a _ => signedApplicationPayload (f a))

theorem bitPolyTime_mapSignedItem (G : GateLibrary) (n : ℕ)
    (f : SignedApplication G n → SignedApplication G n) :
    BitPolyTime (mapSignedItem G n f) :=
  bitPolyTime_signedDispatch G n bitPolyTime_id (bitPolyTime_const []) _
    (fun a => bitPolyTime_const (signedApplicationPayload (f a)))

@[simp] theorem mapSignedItem_payload {G : GateLibrary} {n : ℕ}
    (f : SignedApplication G n → SignedApplication G n) (a : SignedApplication G n) :
    mapSignedItem G n f (signedApplicationPayload a) = signedApplicationPayload (f a) :=
  signedDispatch_exact G n _ _ _ _ a rfl

noncomputable def mapSignedWordOutput (G : GateLibrary) (n : ℕ)
    (f : SignedApplication G n → SignedApplication G n) : Binary → Binary :=
  mapListOutput (mapSignedItem G n f)

theorem bitPolyTime_mapSignedWordOutput (G : GateLibrary) (n : ℕ)
    (f : SignedApplication G n → SignedApplication G n) :
    BitPolyTime (mapSignedWordOutput G n f) :=
  bitPolyTime_mapListOutput (bitPolyTime_mapSignedItem G n f)

@[simp] theorem mapSignedWordOutput_encoded {G : GateLibrary} {n : ℕ}
    (f : SignedApplication G n → SignedApplication G n) (w : SignedWord G n) :
    mapSignedWordOutput G n f (encodeSignedWord w) = encodeSignedWord (w.map f) := by
  simp [mapSignedWordOutput, mapListOutput, encodeSignedWord_eq, natCodec,
    firstPayload_block_append, afterFirstBlock_block_append, mapStream_stream, List.map_map,
    Function.comp_def]

/-- Reverse physically present escaped items, preserving the length header. -/
def reverseWordOutput (bits : Binary) : Binary :=
  block (firstPayload bits) ++
    BinaryFiniteLocalPermutationCircuit.reverseStream (afterFirstBlock bits)

theorem bitPolyTime_reverseWordOutput : BitPolyTime reverseWordOutput :=
  (BinaryCodecMachine.bitPolyTime_block.comp bitPolyTime_firstPayload).append
    (BinaryFiniteLocalPermutationCircuit.bitPolyTime_reverseStream.comp bitPolyTime_afterFirstBlock)

@[simp] theorem reverseWordOutput_signed_encoded {G : GateLibrary} {n : ℕ}
    (w : SignedWord G n) :
    reverseWordOutput (encodeSignedWord w) = encodeSignedWord w.reverse := by
  simp [reverseWordOutput, encodeSignedWord_eq, natCodec,
    BinaryFiniteLocalPermutationCircuit.reverseStream_stream, List.map_reverse]

@[simp] theorem reverseWordOutput_circuit_encoded {G : GateLibrary} {n : ℕ}
    (w : Circuit G n) : reverseWordOutput (encodeCircuit w) = encodeCircuit w.reverse := by
  simp [reverseWordOutput, encodeCircuit_eq, natCodec,
    BinaryFiniteLocalPermutationCircuit.reverseStream_stream, List.map_reverse]

noncomputable def inverseWordOutput (G : GateLibrary) (n : ℕ) : Binary → Binary :=
  mapSignedWordOutput G n inverseApplication ∘ reverseWordOutput

theorem bitPolyTime_inverseWordOutput (G : GateLibrary) (n : ℕ) :
    BitPolyTime (inverseWordOutput G n) :=
  (bitPolyTime_mapSignedWordOutput G n inverseApplication).comp bitPolyTime_reverseWordOutput

@[simp] theorem inverseWordOutput_encoded {G : GateLibrary} {n : ℕ} (w : SignedWord G n) :
    inverseWordOutput G n (encodeSignedWord w) = encodeSignedWord (inverseWord w) := by
  change mapSignedWordOutput G n inverseApplication (reverseWordOutput (encodeSignedWord w)) = _
  rw [reverseWordOutput_signed_encoded, mapSignedWordOutput_encoded]
  rfl

/-- Input is `pack (encode u) (encode v)`. Header arithmetic is real binary
addition, while each item stream is copied literally in chronological order. -/
def concatWordOutput (bits : Binary) : Binary :=
  BinaryNaturalAddition.sumBlocks
      (pack (firstPayload (firstPayload bits)) (firstPayload (secondPayload bits))) ++
    afterFirstBlock (firstPayload bits) ++ afterFirstBlock (secondPayload bits)

theorem bitPolyTime_concatWordOutput : BitPolyTime concatWordOutput := by
  have hcount := BinaryNaturalAddition.bitPolyTime_sumBlocks.comp
    ((bitPolyTime_firstPayload.comp bitPolyTime_firstPayload).pair
      (bitPolyTime_firstPayload.comp bitPolyTime_secondPayload))
  exact (hcount.append (bitPolyTime_afterFirstBlock.comp bitPolyTime_firstPayload)).append
    (bitPolyTime_afterFirstBlock.comp bitPolyTime_secondPayload)

private theorem sumBlocks_pack (a b : Binary) :
    BinaryNaturalAddition.sumBlocks (pack a b) =
      natCodec.put (decodeNat a + decodeNat b) := by
  simp [BinaryNaturalAddition.sumBlocks, sumPayload_pack, natCodec]

@[simp] theorem concatWordOutput_signed_encoded {G : GateLibrary} {n : ℕ}
    (u v : SignedWord G n) :
    concatWordOutput (pack (encodeSignedWord u) (encodeSignedWord v)) =
      encodeSignedWord (u ++ v) := by
  simp [concatWordOutput, encodeSignedWord_eq, natCodec, sumBlocks_pack,
    List.map_append, stream, List.flatMap_append, List.append_assoc]

@[simp] theorem concatWordOutput_circuit_encoded {G : GateLibrary} {n : ℕ}
    (u v : Circuit G n) :
    concatWordOutput (pack (encodeCircuit u) (encodeCircuit v)) = encodeCircuit (u ++ v) := by
  simp [concatWordOutput, encodeCircuit_eq, natCodec, sumBlocks_pack,
    List.map_append, stream, List.flatMap_append, List.append_assoc]

/-- `u,v` encode the chronological commutator word already used by the
semantic stability theorem: inverse v, inverse u, v, u. -/
noncomputable def commutatorWordOutput (G : GateLibrary) (n : ℕ) (bits : Binary) : Binary :=
  let left := concatWordOutput (pack
    (inverseWordOutput G n (secondPayload bits)) (inverseWordOutput G n (firstPayload bits)))
  let right := concatWordOutput (pack (secondPayload bits) (firstPayload bits))
  concatWordOutput (pack left right)

theorem bitPolyTime_commutatorWordOutput (G : GateLibrary) (n : ℕ) :
    BitPolyTime (commutatorWordOutput G n) := by
  have hi := bitPolyTime_inverseWordOutput G n
  have hl := bitPolyTime_concatWordOutput.comp
    ((hi.comp bitPolyTime_secondPayload).pair (hi.comp bitPolyTime_firstPayload))
  have hr := bitPolyTime_concatWordOutput.comp
    (bitPolyTime_secondPayload.pair bitPolyTime_firstPayload)
  have h := bitPolyTime_concatWordOutput.comp (hl.pair hr)
  unfold commutatorWordOutput
  simpa only [Function.comp_def, pack, binaryCodec] using h

@[simp] theorem commutatorWordOutput_encoded {G : GateLibrary} {n : ℕ}
    (u v : SignedWord G n) :
    commutatorWordOutput G n (pack (encodeSignedWord u) (encodeSignedWord v)) =
      encodeSignedWord (commutatorWord u v) := by
  unfold commutatorWordOutput
  rw [firstPayload_pack, secondPayload_pack, inverseWordOutput_encoded, inverseWordOutput_encoded,
    concatWordOutput_signed_encoded, concatWordOutput_signed_encoded, concatWordOutput_signed_encoded]
  congr 1
  simp only [commutatorWord, List.append_assoc]

/-- Exact semantic round trips for the three total output programs. -/
theorem inverseWordOutput_decodes {G : GateLibrary} {n : ℕ} (w : SignedWord G n) :
    decodeSignedWord G n (inverseWordOutput G n (encodeSignedWord w)) = some (inverseWord w) := by
  rw [inverseWordOutput_encoded, decode_encode_signedWord]

theorem concatWordOutput_decodes {G : GateLibrary} {n : ℕ} (u v : SignedWord G n) :
    decodeSignedWord G n (concatWordOutput (pack (encodeSignedWord u) (encodeSignedWord v))) =
      some (u ++ v) := by
  rw [concatWordOutput_signed_encoded, decode_encode_signedWord]

theorem commutatorWordOutput_decodes {G : GateLibrary} {n : ℕ} (u v : SignedWord G n) :
    decodeSignedWord G n (commutatorWordOutput G n (pack (encodeSignedWord u) (encodeSignedWord v))) =
      some (commutatorWord u v) := by
  rw [commutatorWordOutput_encoded, decode_encode_signedWord]

end AdditiveDichotomyRebuild.PositiveNativeWordCodec
