import AdditiveDichotomyRebuild.PositiveNativeWordSubstitutionMachineRepeat
import AdditiveDichotomyRebuild.BinaryNaturalSquareRootSize

/-! The actual signed-to-positive native compiler. A physical cap is built
internally by executing the fixed finite family of replacement programs;
no output-size or runtime certificate is supplied by the caller. -/
namespace AdditiveDichotomyRebuild.PositiveNativeWordSubstitutionMachine

open GateSemantics PositiveWordSubstitution PositiveNativeWordCodec ComputationalBitModel
open Computability BinaryBlockDecoderMachine BinarySecondBlockDecoder BinaryFramedListFold
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)
open BinaryNaturalDivision (bitPolyTime_const)
set_option backward.isDefEq.respectTransparency false

/-- Fixed finite fanout runs each compiled branch on the same parameters. -/
def collectOutputs {α : Type} (alphabet : List α) (f : α → Binary → Binary)
    (parameters : Binary) : Binary := alphabet.flatMap (fun a => f a parameters)

theorem bitPolyTime_collectOutputs {α : Type} (alphabet : List α)
    (f : α → Binary → Binary) (hf : ∀ a, BitPolyTime (f a)) :
    BitPolyTime (collectOutputs alphabet f) := by
  induction alphabet with
  | nil => exact bitPolyTime_const []
  | cons a alphabet ih => exact (hf a).append ih

theorem member_length_le_collectOutputs {α : Type} (alphabet : List α)
    (f : α → Binary → Binary) (parameters : Binary) {a : α} (ha : a ∈ alphabet) :
    (f a parameters).length ≤ (collectOutputs alphabet f parameters).length := by
  induction alphabet with
  | nil => simp at ha
  | cons b alphabet ih =>
    rcases List.mem_cons.mp ha with h | ha
    · subst b
      simp only [collectOutputs, List.flatMap_cons, List.length_append]
      omega
    · have h := ih ha
      simp only [collectOutputs, List.flatMap_cons, List.length_append] at *
      omega

/-- This clock includes a real execution of every possible replacement,
including both signs and every actual placement at the fixed width. -/
noncomputable def quotaClock (G : GateLibrary) (n : ℕ)
    (q : Fin G.size → Binary → Binary) (parameters : Binary) : Binary :=
  true :: collectOutputs (signedAlphabet G n)
    (fun a parameters => replacementOutput G n q (pack parameters (signedApplicationPayload a)))
    parameters

theorem bitPolyTime_quotaClock (G : GateLibrary) (n : ℕ)
    (q : Fin G.size → Binary → Binary) (hq : ∀ g, BitPolyTime (q g)) :
    BitPolyTime (quotaClock G n q) := by
  have hf : ∀ a : SignedApplication G n,
      BitPolyTime (fun parameters => replacementOutput G n q
        (pack parameters (signedApplicationPayload a))) := by
    intro a
    simpa only [Function.comp_def, pack, binaryCodec, id_eq] using
      (bitPolyTime_replacementOutput G n q hq).comp
        (bitPolyTime_id.pair (bitPolyTime_const (signedApplicationPayload a)))
  exact (bitPolyTime_const [true]).append (bitPolyTime_collectOutputs _ _ hf)

theorem quotaClock_pos (G : GateLibrary) (n : ℕ)
    (q : Fin G.size → Binary → Binary) (parameters : Binary) :
    1 ≤ (quotaClock G n q parameters).length := by simp [quotaClock]

theorem replacement_length_le_quota {G : GateLibrary} {n : ℕ}
    (q : Fin G.size → Binary → Binary) (parameters : Binary) (a : SignedApplication G n) :
    (encodeCircuit (replacement (fun g => (q g parameters).length) a)).length + 1 ≤
      (quotaClock G n q parameters).length := by
  have h := member_length_le_collectOutputs (signedAlphabet G n)
    (fun a parameters => replacementOutput G n q (pack parameters (signedApplicationPayload a)))
    parameters (mem_signedAlphabet G n a)
  rw [replacementOutput_encoded] at h
  simp only [quotaClock, List.length_cons]
  omega

/-- Concatenating canonical circuits increases framing overhead by at most
one extra symbol beyond the sum of their complete encoded lengths. -/
theorem encodeCircuit_append_length_le {G : GateLibrary} {n : ℕ} (c d : Circuit G n) :
    (encodeCircuit (c ++ d)).length ≤ (encodeCircuit c).length + (encodeCircuit d).length + 1 := by
  have h := BinaryNaturalSquareRoot.encodeNat_add_length c.length d.length
  simp only [encodeCircuit_eq, natCodec, List.length_append, length_block, List.map_append,
    stream, List.flatMap_append] at *
  omega

/-- A capped-fold update receives `pack parameters (pack accumulator item)`. -/
noncomputable def substitutionUpdate (G : GateLibrary) (n : ℕ)
    (q : Fin G.size → Binary → Binary) (bits : Binary) : Binary :=
  concatWordOutput (pack (firstPayload (secondPayload bits))
    (replacementOutput G n q (pack (firstPayload bits) (secondPayload (secondPayload bits)))))

theorem bitPolyTime_substitutionUpdate (G : GateLibrary) (n : ℕ)
    (q : Fin G.size → Binary → Binary) (hq : ∀ g, BitPolyTime (q g)) :
    BitPolyTime (substitutionUpdate G n q) := by
  have hacc := bitPolyTime_firstPayload.comp bitPolyTime_secondPayload
  have hitem := bitPolyTime_secondPayload.comp bitPolyTime_secondPayload
  have hr := (bitPolyTime_replacementOutput G n q hq).comp (bitPolyTime_firstPayload.pair hitem)
  unfold substitutionUpdate
  simpa only [Function.comp_def, pack, binaryCodec] using
    bitPolyTime_concatWordOutput.comp (hacc.pair hr)

@[simp] theorem substitutionUpdate_encoded {G : GateLibrary} {n : ℕ}
    (q : Fin G.size → Binary → Binary) (parameters : Binary)
    (c : Circuit G n) (a : SignedApplication G n) :
    substitutionUpdate G n q (pack parameters (pack (encodeCircuit c) (signedApplicationPayload a))) =
      encodeCircuit (c ++ replacement (fun g => (q g parameters).length) a) := by
  unfold substitutionUpdate
  rw [firstPayload_pack, secondPayload_pack, firstPayload_pack, secondPayload_pack,
    replacementOutput_encoded, concatWordOutput_circuit_encoded]

theorem foldl_substitutionUpdate {G : GateLibrary} {n : ℕ}
    (q : Fin G.size → Binary → Binary) (parameters : Binary)
    (w : SignedWord G n) (c : Circuit G n) :
    (w.map signedApplicationPayload).foldl
      (BinaryCappedFold.rawUpdate (substitutionUpdate G n q) parameters) (encodeCircuit c) =
      encodeCircuit (c ++ substitute (fun g => (q g parameters).length) w) := by
  induction w generalizing c with
  | nil => simp [substitute]
  | cons a w ih =>
    simp only [List.map_cons, List.foldl_cons, BinaryCappedFold.rawUpdate,
      substitutionUpdate_encoded, ih, substitute, List.append_assoc]

theorem foldl_substitutionUpdate_length {G : GateLibrary} {n : ℕ}
    (q : Fin G.size → Binary → Binary) (parameters : Binary)
    (w : SignedWord G n) (c : Circuit G n) :
    ((w.map signedApplicationPayload).foldl
      (BinaryCappedFold.rawUpdate (substitutionUpdate G n q) parameters) (encodeCircuit c)).length ≤
      (encodeCircuit c).length + w.length * (quotaClock G n q parameters).length := by
  induction w generalizing c with
  | nil => simp
  | cons a w ih =>
    simp only [List.map_cons, List.foldl_cons, BinaryCappedFold.rawUpdate,
      substitutionUpdate_encoded, List.length_cons]
    have hi := ih (c ++ replacement (fun g => (q g parameters).length) a)
    have hc := encodeCircuit_append_length_le c (replacement (fun g => (q g parameters).length) a)
    have hr := replacement_length_le_quota q parameters a
    nlinarith

/-- Its length is the physical full input length plus one, multiplied by
the internally computed maximum-total-output clock. -/
noncomputable def capacityClock (G : GateLibrary) (n : ℕ)
    (q : Fin G.size → Binary → Binary) (bits : Binary) : Binary :=
  BinaryUnaryClockMultiplication.multiplyClocks
    (pack (bits ++ [true]) (quotaClock G n q (firstPayload bits)))

theorem bitPolyTime_capacityClock (G : GateLibrary) (n : ℕ)
    (q : Fin G.size → Binary → Binary) (hq : ∀ g, BitPolyTime (q g)) :
    BitPolyTime (capacityClock G n q) := by
  have hbase := bitPolyTime_id.append (bitPolyTime_const [true])
  have hquota := (bitPolyTime_quotaClock G n q hq).comp bitPolyTime_firstPayload
  unfold capacityClock
  simpa only [Function.comp_def, pack, binaryCodec, id_eq] using
    BinaryUnaryClockMultiplication.bitPolyTime_multiplyClocks.comp (hbase.pair hquota)

@[simp] theorem capacityClock_length (G : GateLibrary) (n : ℕ)
    (q : Fin G.size → Binary → Binary) (bits : Binary) :
    (capacityClock G n q bits).length =
      (bits.length + 1) * (quotaClock G n q (firstPayload bits)).length := by
  simp only [capacityClock, BinaryUnaryClockMultiplication.multiplyClocks_pack,
    List.length_replicate, List.length_append, List.length_singleton]

/-- Complete compilation. Invalid raw streams still run under the real
physical cap; valid signed words are proved never to meet it. -/
noncomputable def substituteOutput (G : GateLibrary) (n : ℕ)
    (q : Fin G.size → Binary → Binary) (bits : Binary) : Binary :=
  BinaryCappedFold.foldOutput (substitutionUpdate G n q)
    (BinaryCappedFold.state (firstPayload bits) (capacityClock G n q bits)
      (encodeCircuit ([] : Circuit G n)) (afterFirstBlock (secondPayload bits)))

theorem bitPolyTime_substituteOutput (G : GateLibrary) (n : ℕ)
    (q : Fin G.size → Binary → Binary) (hq : ∀ g, BitPolyTime (q g)) :
    BitPolyTime (substituteOutput G n q) := by
  have hs := BinaryCappedFold.bitPolyTime_state bitPolyTime_firstPayload
    (bitPolyTime_capacityClock G n q hq) (bitPolyTime_const (encodeCircuit ([] : Circuit G n)))
    (bitPolyTime_afterFirstBlock.comp bitPolyTime_secondPayload)
  unfold substituteOutput
  simpa only [Function.comp_def] using
    (BinaryCappedFold.bitPolyTime_foldOutput (bitPolyTime_substitutionUpdate G n q hq)).comp hs

@[simp] theorem substituteOutput_encoded {G : GateLibrary} {n : ℕ}
    (q : Fin G.size → Binary → Binary) (parameters : Binary) (w : SignedWord G n) :
    substituteOutput G n q (pack parameters (encodeSignedWord w)) =
      encodeCircuit (substitute (fun g => (q g parameters).length) w) := by
  have hword := signedWord_length_le_encoding_length w
  have hwhole : w.length ≤ (pack parameters (encodeSignedWord w)).length := by
    simp only [pack, List.length_append, length_block]
    omega
  have hquota := quotaClock_pos G n q parameters
  have hbound : ∀ k, k ≤ (w.map signedApplicationPayload).length →
      (((w.map signedApplicationPayload).take k).foldl
        (BinaryCappedFold.rawUpdate (substitutionUpdate G n q) parameters)
        (encodeCircuit ([] : Circuit G n))).length ≤
        (capacityClock G n q (pack parameters (encodeSignedWord w))).length := by
    intro k hk
    rw [← List.map_take]
    have h := foldl_substitutionUpdate_length q parameters (w.take k) ([] : Circuit G n)
    have htake : (w.take k).length ≤ w.length := by rw [List.length_take]; exact Nat.min_le_right _ _
    have h0 : (encodeCircuit ([] : Circuit G n)).length = 1 := rfl
    rw [h0] at h
    rw [capacityClock_length, firstPayload_pack]
    have hm := Nat.mul_le_mul_right (quotaClock G n q parameters).length (htake.trans hwhole)
    nlinarith
  unfold substituteOutput
  rw [firstPayload_pack, secondPayload_pack]
  have hrest : afterFirstBlock (encodeSignedWord w) = stream (w.map signedApplicationPayload) := by
    rw [encodeSignedWord_eq]
    exact afterFirstBlock_block_append _ _
  rw [hrest, BinaryCappedFold.foldOutput_uncapped _ _ _ _ _ hbound,
    foldl_substitutionUpdate]
  rfl

@[simp] theorem substituteOutput_decodes {G : GateLibrary} {n : ℕ}
    (q : Fin G.size → Binary → Binary) (parameters : Binary) (w : SignedWord G n) :
    decodeCircuit G n (substituteOutput G n q (pack parameters (encodeSignedWord w))) =
      some (substitute (fun g => (q g parameters).length) w) := by
  rw [substituteOutput_encoded, decode_encode_circuit]

end AdditiveDichotomyRebuild.PositiveNativeWordSubstitutionMachine
