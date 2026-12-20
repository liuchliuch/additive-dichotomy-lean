import AdditiveDichotomyRebuild.NativeEncodedCleanComposition
import AdditiveDichotomyRebuild.BinaryCappedFold
import AdditiveDichotomyRebuild.BinaryUnaryPolynomialClock

/-! Repeat a clean block with separate auxiliary wires on every call.
The actual capped fold charges repetitions to a physical unary word.
An explicit polynomial bound shows that valid intermediate encodings
are never clipped. -/
namespace AdditiveDichotomyRebuild.NativeEncodedCleanComposition
open GateSemantics ComputationalBitModel Computability NativeFreshAncillaComposition
open PositiveNativeWordCodec BinaryBlockDecoderMachine BinarySecondBlockDecoder
open BinaryFramedListFold (stream stream_cons stream_nil length_le_stream_length)
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)
open BinaryNaturalDivision (bitPolyTime_const)
open BinaryBranchingRecursion (bitPolyTime_pack)
open BinaryUnaryPolynomialClock
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

private theorem streamLength_le (items : List Binary) (B : ℕ)
    (h : ∀ a ∈ items, (block a).length ≤ B) : (stream items).length ≤ items.length*B := by
  induction items with
  | nil => simp
  | cons a as ih =>
    rw [stream_cons,List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul]
    simpa only [Nat.add_comm] using
      Nat.add_le_add (h a (List.mem_cons_self ..)) (ih (fun b hb => h b (List.mem_cons_of_mem a hb)))

def gateSizeCoefficient (G : GateLibrary) : ℕ := 4*G.size+6*G.maxArity+5

theorem applicationPayload_length_le {G : GateLibrary} {n : ℕ} (a : GateApplication G n) :
    (block (applicationPayload a)).length ≤ gateSizeCoefficient G*(n+1) := by
  let k := G.arity a.gate
  let xs := List.ofFn (fun j : Fin k => encodeNat (a.placement j).val)
  have hk : k ≤ G.maxArity := Finset.le_sup (f := G.arity) (Finset.mem_univ a.gate)
  have hg := (encodeNat_length_le a.gate.val).trans a.gate.isLt.le
  have hcount := (encodeNat_length_le k).trans hk
  have hs : (stream xs).length ≤ k*(2*n+1) := by
    have hu := streamLength_le xs (2*n+1) (fun w hw => by
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hw
      have hj := (encodeNat_length_le (a.placement j).val).trans (a.placement j).isLt.le
      rw [length_block]
      omega)
    simpa only [xs,List.length_ofFn] using hu
  have hxs : (stream xs).length ≤ G.maxArity*(2*n+1) := hs.trans (Nat.mul_le_mul_right _ hk)
  have hp : applicationPayload a = block (encodeNat a.gate.val) ++ (block (encodeNat k) ++ stream xs) := by
    simp only [applicationPayload,rawApplication,BinaryNativeApplicationParser.rawApplicationCodec,
      Codec.pair,Codec.list,natCodec,List.length_ofFn,stream,xs,k,flatMap_natLabels]
  rw [hp,length_block]
  simp only [List.length_append,length_block]
  unfold gateSizeCoefficient
  nlinarith [Nat.zero_le (G.size*n),Nat.zero_le n,Nat.zero_le (G.maxArity*n)]

theorem encodeCircuit_size_le {G : GateLibrary} {n : ℕ} (c : Circuit G n) :
    (encodeCircuit c).length ≤ (2+gateSizeCoefficient G*(n+1))*c.length+1 := by
  have hs := streamLength_le (c.map applicationPayload) (gateSizeCoefficient G*(n+1))
    (fun a ha => by
      obtain ⟨g,_,rfl⟩ := List.mem_map.mp ha
      exact applicationPayload_length_le g)
  have hg := encodeNat_length_le c.length
  simp only [List.length_map] at hs
  rw [encodeCircuit_eq,List.length_append]
  change (block (encodeNat c.length)).length+(stream (c.map applicationPayload)).length ≤ _
  rw [length_block]
  nlinarith

theorem encodeBlock_length {G : GateLibrary} {n : ℕ} (u : NativeBlock G n) :
    (encodeBlock u).length = 6*u.auxiliary+4*(encodeCircuit u.circuit).length+6 := by
  simp only [encodeBlock,blockWord,pack,List.length_append,length_block,encodeBits_length]
  omega

theorem auxiliary_le_blockEncoding {G : GateLibrary} {n : ℕ} (u : NativeBlock G n) :
    u.auxiliary ≤ (encodeBlock u).length := by rw [encodeBlock_length]; omega

theorem length_le_blockEncoding {G : GateLibrary} {n : ℕ} (u : NativeBlock G n) :
    u.length ≤ (encodeBlock u).length := by
  have h := circuit_length_le_encoding_length u.circuit
  rw [encodeBlock_length]
  unfold NativeBlock.length
  omega

def repeatCapCoefficient (G : GateLibrary) : ℕ := 8*gateSizeCoefficient G+24

theorem repeatFresh_encoding_size_le {G : GateLibrary} {n : ℕ}
    (u : NativeBlock G n) (M j : ℕ) (hj : j ≤ M) :
    (encodeBlock (u.repeatFresh j)).length ≤
      repeatCapCoefficient G*(n+M+(encodeBlock u).length+1)^4 := by
  let x := n+M+(encodeBlock u).length+1
  let C := gateSizeCoefficient G
  let v := u.repeatFresh j
  have hxn : n+1 ≤ x := by unfold x; omega
  have hx1 : 1 ≤ x := by unfold x; omega
  have hjx : j ≤ x := by unfold x; omega
  have hux : (encodeBlock u).length ≤ x := by unfold x; omega
  have haux : v.auxiliary ≤ x^2 := by
    dsimp only [v]
    rw [NativeBlock.repeatFresh_auxiliary,pow_two]
    exact Nat.mul_le_mul hjx ((auxiliary_le_blockEncoding u).trans hux)
  have hgate : v.length ≤ x^2 := by
    dsimp only [v]
    rw [NativeBlock.repeatFresh_length,pow_two]
    exact Nat.mul_le_mul hjx ((length_le_blockEncoding u).trans hux)
  have hx2 : x ≤ x^2 := by
    simpa only [pow_two,one_mul] using Nat.mul_le_mul_right x hx1
  have hx4 : x^2 ≤ x^4 := by
    exact pow_le_pow_right₀ hx1 (by decide)
  have hx4pos : 1 ≤ x^4 := one_le_pow₀ hx1
  have hw : n+v.auxiliary+1 ≤ 2*x^2 := by omega
  have hcir := encodeCircuit_size_le v.circuit
  change (encodeCircuit v.circuit).length ≤ (2+C*(n+v.auxiliary+1))*v.length+1 at hcir
  have hC := Nat.mul_le_mul_left C hw
  have hcir' : (encodeCircuit v.circuit).length ≤ (2+C*(2*x^2))*x^2+1 :=
    hcir.trans (Nat.add_le_add_right (Nat.mul_le_mul (Nat.add_le_add_left hC 2) hgate) 1)
  rw [encodeBlock_length]
  change 6*v.auxiliary+4*(encodeCircuit v.circuit).length+6 ≤ (8*C+24)*x^4
  calc
    _ ≤ 6*x^2+4*((2+C*(2*x^2))*x^2+1)+6 := by omega
    _ = 14*x^2+8*C*x^4+10 := by ring
    _ ≤ _ := by nlinarith

def repeatCapInput (n : ℕ) (bits : Binary) : Binary :=
  dataClock n ++ firstPayload bits ++ secondPayload bits ++ [true]

theorem bitPolyTime_repeatCapInput (n : ℕ) : BitPolyTime (repeatCapInput n) := by
  unfold repeatCapInput
  simpa only [List.append_assoc] using
    ((bitPolyTime_const (dataClock n)).append bitPolyTime_firstPayload).append
      (bitPolyTime_secondPayload.append (bitPolyTime_const [true]))

def repeatCap (G : GateLibrary) (n : ℕ) : Binary → Binary :=
  polynomialClock (repeatCapCoefficient G) 4 ∘ repeatCapInput n

theorem bitPolyTime_repeatCap (G : GateLibrary) (n : ℕ) : BitPolyTime (repeatCap G n) :=
  (bitPolyTime_polynomialClock _ _).comp (bitPolyTime_repeatCapInput n)

theorem repeatCap_length (G : GateLibrary) (n : ℕ) (clock block : Binary) :
    (repeatCap G n (pack clock block)).length =
      repeatCapCoefficient G*(n+clock.length+block.length+1)^4 := by
  simp only [repeatCap,Function.comp_apply,polynomialClock_length,repeatCapInput,
    dataClock,firstPayload_pack,secondPayload_pack,List.length_append,List.length_replicate,
    List.length_singleton]

def repeatTokens (clock : Binary) : Binary :=
  BinaryUnaryClockMultiplication.multiplyClocks (pack (block []) clock)

theorem bitPolyTime_repeatTokens : BitPolyTime repeatTokens := by
  unfold repeatTokens
  simpa only [Function.comp_def,id_eq] using
    BinaryUnaryClockMultiplication.bitPolyTime_multiplyClocks.comp
      (bitPolyTime_pack (bitPolyTime_const (block [])) bitPolyTime_id)

theorem repeatTokens_stream (clock : Binary) :
    repeatTokens clock = stream (List.replicate clock.length []) := by
  simp only [repeatTokens,BinaryUnaryClockMultiplication.multiplyClocks_pack,length_block,
    List.length_nil,Nat.mul_zero,Nat.zero_add,Nat.one_mul]
  induction clock.length with
  | zero => rfl
  | succ j ih => simp only [List.replicate_succ,stream_cons,← ih]; rfl

def repeatUpdate (n : ℕ) (bits : Binary) : Binary :=
  thenFreshOutput n (pack (firstPayload (secondPayload bits)) (firstPayload bits))

theorem bitPolyTime_repeatUpdate (n : ℕ) : BitPolyTime (repeatUpdate n) :=
  (bitPolyTime_thenFreshOutput n).comp
    (bitPolyTime_pack (bitPolyTime_firstPayload.comp bitPolyTime_secondPayload) bitPolyTime_firstPayload)

def emptyBlockCode : Binary := zeroAuxOutput (natCodec.put 0)

theorem emptyBlockCode_eq {G : GateLibrary} {n : ℕ} :
    emptyBlockCode = encodeBlock (NativeBlock.identity G n) := by
  simp [emptyBlockCode,zeroAuxOutput,encodeBlock,NativeBlock.identity,encodeBits,encodeCircuit_eq]

def repeatState (G : GateLibrary) (n : ℕ) (bits : Binary) : Binary :=
  BinaryCappedFold.state (secondPayload bits) (repeatCap G n bits)
    emptyBlockCode (repeatTokens (firstPayload bits))

def repeatFreshOutput (G : GateLibrary) (n : ℕ) : Binary → Binary :=
  BinaryCappedFold.foldOutput (repeatUpdate n) ∘ repeatState G n

theorem bitPolyTime_repeatFreshOutput (G : GateLibrary) (n : ℕ) :
    BitPolyTime (repeatFreshOutput G n) :=
  (BinaryCappedFold.bitPolyTime_foldOutput (bitPolyTime_repeatUpdate n)).comp
    (BinaryCappedFold.bitPolyTime_state bitPolyTime_secondPayload (bitPolyTime_repeatCap G n)
      (bitPolyTime_const _) (bitPolyTime_repeatTokens.comp bitPolyTime_firstPayload))

theorem repeatFold_exact {G : GateLibrary} {n : ℕ} (u : NativeBlock G n) (j : ℕ) :
    (List.replicate j ([] : Binary)).foldl
      (BinaryCappedFold.rawUpdate (repeatUpdate n) (encodeBlock u)) emptyBlockCode =
        encodeBlock (u.repeatFresh j) := by
  induction j with
  | zero => exact emptyBlockCode_eq
  | succ j ih =>
    have hs : List.replicate (j+1) ([] : Binary) = List.replicate j [] ++ [[]] := by
      rw [List.replicate_add]
      rfl
    rw [hs,List.foldl_append,ih]
    simp only [List.foldl_cons,List.foldl_nil,BinaryCappedFold.rawUpdate,repeatUpdate,firstPayload_pack,
      secondPayload_pack,thenFreshOutput_encoded,NativeBlock.repeatFresh]

@[simp] theorem repeatFreshOutput_encoded {G : GateLibrary} {n : ℕ} (clock : Binary)
    (u : NativeBlock G n) :
    repeatFreshOutput G n (pack clock (encodeBlock u)) = encodeBlock (u.repeatFresh clock.length) := by
  simp only [repeatFreshOutput,Function.comp_apply,repeatState,firstPayload_pack,secondPayload_pack,
    repeatTokens_stream]
  rw [BinaryCappedFold.foldOutput_uncapped]
  · exact repeatFold_exact u clock.length
  · intro j hj
    rw [List.length_replicate] at hj
    rw [List.take_replicate,Nat.min_eq_left hj,repeatFold_exact,repeatCap_length]
    exact repeatFresh_encoding_size_le u clock.length j hj

end
end AdditiveDichotomyRebuild.NativeEncodedCleanComposition
