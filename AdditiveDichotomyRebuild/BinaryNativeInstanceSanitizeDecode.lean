import AdditiveDichotomyRebuild.BinaryNativeInstanceSanitizeApplication

/-! Streaming semantics at accepted, possibly noncanonical, payloads.
Successful decoders determine the actual escaped fields, which are kept
until the gate sanitizer writes their canonical numeric encodings. -/
namespace AdditiveDichotomyRebuild.BinaryNativeInstanceSanitize

open ComputationalBitModel Computability BinaryNativeApplicationParser BinaryFramedListFold
open BinaryBlockDecoderMachine BinarySecondBlockDecoder
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)

set_option backward.isDefEq.respectTransparency false

private theorem readManyNat_fields (count : ℕ) (bits : Binary) (ports : List ℕ) (tail : Binary)
    (h : readMany natCodec count bits = some (ports, tail)) :
    ∃ fields : List Binary, fields.length = count ∧ fields.map decodeNat = ports ∧
      bits = stream fields ++ tail := by
  induction count generalizing bits ports tail with
  | zero =>
    have he : ([], bits) = (ports, tail) := by simpa only [readMany, Option.some.injEq] using h
    cases he
    exact ⟨[], rfl, rfl, rfl⟩
  | succ count ih =>
    cases hr : readBlock bits with
    | none => simp [readMany, natCodec, hr] at h
    | some p =>
      rcases p with ⟨field, rest⟩
      have hg : natCodec.get bits = some (decodeNat field, rest) := by simp [natCodec, hr]
      cases hm : readMany natCodec count rest with
      | none => simp [readMany, hg, hm] at h
      | some q =>
        rcases q with ⟨ports', tail'⟩
        have he : (decodeNat field :: ports', tail') = (ports, tail) := by
          simpa [readMany, hg, hm] using h
        cases he
        obtain ⟨fields, hn, hp, hre⟩ := ih rest ports' tail hm
        refine ⟨field :: fields, by simp [hn], by simp [hp], ?_⟩
        rw [readBlock_eq_some_input _ _ _ hr, hre, stream_cons, List.append_assoc]

theorem application_get_fields (bits : Binary) (a : RawApplication) (tail : Binary)
    (h : rawApplicationCodec.get bits = some (a, tail)) :
    ∃ gate count : Binary, ∃ ports : List Binary,
      decodeNat gate = a.1 ∧ decodeNat count = a.2.length ∧
      ports.map decodeNat = a.2 ∧ bits = stream (gate :: count :: ports) ++ tail := by
  cases hg : readBlock bits with
  | none => simp [rawApplicationCodec, Codec.pair, natCodec, hg] at h
  | some p =>
    rcases p with ⟨gate, rest⟩
    cases hc : readBlock rest with
    | none => simp [rawApplicationCodec, Codec.pair, Codec.list, natCodec, hg, hc] at h
    | some q =>
      rcases q with ⟨count, portBits⟩
      have hg' : natCodec.get bits = some (decodeNat gate, rest) := by simp [natCodec, hg]
      have hc' : natCodec.get rest = some (decodeNat count, portBits) := by simp [natCodec, hc]
      cases hm : readMany natCodec (decodeNat count) portBits with
      | none => simp [rawApplicationCodec, Codec.pair, Codec.list, hg', hc', hm] at h
      | some p =>
        rcases p with ⟨ps, tail'⟩
        have he : ((decodeNat gate, ps), tail') = (a, tail) := by
          simpa [rawApplicationCodec, Codec.pair, Codec.list, hg', hc', hm] using h
        cases he
        obtain ⟨ports, hlen, hps, hfields⟩ := readManyNat_fields _ _ _ _ hm
        refine ⟨gate, count, ports, rfl, by rw [← hps, List.length_map, hlen], hps, ?_⟩
        rw [readBlock_eq_some_input _ _ _ hg, readBlock_eq_some_input _ _ _ hc,
          hfields, stream_cons, stream_cons, List.append_assoc, List.append_assoc]

private theorem firstPayload_skipBlocks_stream (fields : List Binary) (j : ℕ)
    (hj : j < fields.length) :
    firstPayload (skipBlocks j (stream fields)) = fields[j] := by
  induction fields generalizing j with
  | nil => simp at hj
  | cons field fields ih =>
    cases j with
    | zero => simp [skipBlocks, stream_cons]
    | succ j =>
      have hj' : j < fields.length := by simpa using hj
      simpa only [stream_cons, skipBlocks, afterFirstBlock_block_append, List.getElem_cons_succ]
        using ih j hj'

theorem gateOutput_fields (S : Signature) (width gate count : Binary) (ports : List Binary)
    (a : RawApplication) (ha : a.Valid S (decodeNat width))
    (hg : decodeNat gate = a.1) (hc : decodeNat count = a.2.length)
    (hp : ports.map decodeNat = a.2) :
    gateOutput S (pack width (stream (gate :: count :: ports))) = rawApplicationCodec.put a := by
  let request := pack width (stream (gate :: count :: ports))
  obtain ⟨hglt, hlen, hdup, hbound⟩ := ha
  let g : Fin S.size := ⟨a.1, hglt⟩
  have hindex : decodeNat (indexPayload request) = g.val := by
    simpa only [request, indexPayload, secondPayload_pack, stream_cons, firstPayload_block_append] using hg
  have harity : decodeNat (arityPayload request) = S.arity g := by
    calc
      _ = decodeNat count := by simp [request, arityPayload, stream_cons, skipBlocks]
      _ = a.2.length := hc
      _ = _ := hlen
  have hpLen : ports.length = S.arity g := by
    have he := congrArg List.length hp
    rw [List.length_map] at he
    exact he.trans hlen
  have hports : candidatePorts (S.arity g) request = a.2 := by
    rw [← hp]
    apply List.ext_getElem
    · simp [candidatePorts, hpLen]
    · intro idx h₁ h₂
      have hi : idx < ports.length := by simpa using h₂
      simp only [candidatePorts, List.getElem_ofFn, List.getElem_map]
      congr 1
      simpa only [request, portPayload, secondPayload_pack, stream_cons, skipBlocks,
        afterFirstBlock_block_append] using firstPayload_skipBlocks_stream ports idx hi
  have haccept : gateAccept (S.arity g) request = true := by
    apply (gateAccept_iff _ _).mpr
    rw [hports]
    exact ⟨harity, hdup, by simpa only [request, firstPayload_pack] using hbound⟩
  have hca : candidate S g request = a := Prod.ext rfl hports
  rw [gateOutput_gate S _ g hindex, gateBranch, ite_eq_left haccept, hca]

private theorem application_noncanonical_split (S : Signature) (width : Binary)
    (bits : Binary) (a : RawApplication) (tail : Binary)
    (ha : a.Valid S (decodeNat width)) (h : rawApplicationCodec.get bits = some (a, tail)) :
    ∃ item : Binary, bits = item ++ tail ∧ 2 ≤ item.length ∧
      applicationHead S bits = item ∧ applicationTail S bits = tail ∧
      gateOutput S (pack width item) = rawApplicationCodec.put a := by
  obtain ⟨gate, count, ports, hg, hc, hp, hsplit⟩ := application_get_fields _ _ _ h
  obtain ⟨hglt, hlen, hdup, hbound⟩ := ha
  let fields := gate :: count :: ports
  have hfields : fields.length = S.arity ⟨a.1, hglt⟩ + 2 := by
    have : ports.length = a.2.length := by rw [← hp, List.length_map]
    simp [fields, this, hlen]
  have hindex : decodeNat (firstPayload bits) = a.1 := by
    rw [hsplit]
    simpa only [stream_cons, List.append_assoc, firstPayload_block_append] using hg
  have hsa : splitApplication S bits = pack (stream fields) tail := by
    rw [splitApplication_gate S _ ⟨a.1, hglt⟩ hindex, ← hfields, splitBlocks, hsplit]
    change pack (prefixBlocks fields.length (stream fields ++ tail))
      (skipBlocks fields.length (stream fields ++ tail)) = _
    simp only [stream, prefixBlocks_stream_append, skipBlocks_stream_append]
  refine ⟨stream fields, hsplit, ?_, ?_, ?_, gateOutput_fields S width gate count ports a
    ⟨hglt, hlen, hdup, hbound⟩ hg hc hp⟩
  · exact (by simp [fields] : 2 ≤ fields.length).trans (length_le_stream_length _)
  · simp only [applicationHead, hsa, firstPayload_pack]
  · simp only [applicationTail, hsa, secondPayload_pack]

private theorem readManyApplication_length_le (S : Signature) (width : Binary) (count : ℕ)
    (bits : Binary) (apps : List RawApplication) (tail : Binary)
    (ha : ∀ a ∈ apps, a.Valid S (decodeNat width))
    (h : readMany rawApplicationCodec count bits = some (apps, tail)) :
    count + tail.length ≤ bits.length := by
  induction count generalizing bits apps tail with
  | zero =>
    have he : ([], bits) = (apps, tail) := by simpa only [readMany, Option.some.injEq] using h
    cases he
    simp
  | succ count ih =>
    cases hc : rawApplicationCodec.get bits with
    | none => simp [readMany, hc] at h
    | some p =>
      rcases p with ⟨a, rest⟩
      cases ht : readMany rawApplicationCodec count rest with
      | none => simp [readMany, hc, ht] at h
      | some q =>
        rcases q with ⟨apps', tail'⟩
        have he : (a :: apps', tail') = (apps, tail) := by simpa [readMany, hc, ht] using h
        cases he
        obtain ⟨item, hbits, hlen, _, _, _⟩ :=
          application_noncanonical_split S width bits a rest (ha _ (by simp)) hc
        have hrest := ih rest apps' tail (fun a hm => ha a (by simp [hm])) ht
        rw [hbits, List.length_append]
        omega

private theorem framingIterate_readMany (S : Signature) (width : Binary) (count : ℕ)
    (bits : Binary) (apps : List RawApplication)
    (ha : ∀ a ∈ apps, a.Valid S (decodeNat width))
    (h : readMany rawApplicationCodec count bits = some (apps, []))
    (acc : Binary) (ticks : ℕ) (hticks : count ≤ ticks) :
    ∃ items : List Binary, (framingStep S)^[ticks] (pack acc bits) =
      pack (acc ++ stream items) [] ∧
      items.map (fun item => gateOutput S (pack width item)) = apps.map rawApplicationCodec.put := by
  induction count generalizing bits apps acc ticks with
  | zero =>
    have he : ([], bits) = (apps, []) := by simpa only [readMany, Option.some.injEq] using h
    cases he
    refine ⟨[], ?_, rfl⟩
    simp only [stream_nil, List.append_nil]
    induction ticks with
    | zero => rfl
    | succ ticks ih => rw [Function.iterate_succ_apply', ih (Nat.zero_le _), framingStep_pack_nil]
  | succ count ih =>
    cases hc : rawApplicationCodec.get bits with
    | none => simp [readMany, hc] at h
    | some p =>
      rcases p with ⟨a, rest⟩
      cases ht : readMany rawApplicationCodec count rest with
      | none => simp [readMany, hc, ht] at h
      | some q =>
        rcases q with ⟨apps', tail'⟩
        have he : (a :: apps', tail') = (apps, []) := by simpa [readMany, hc, ht] using h
        cases he
        obtain ⟨item, hbits, hlen, hhead, htail, hgate⟩ :=
          application_noncanonical_split S width bits a rest (ha _ (by simp)) hc
        have hn : bits ≠ [] := by
          intro hz
          have hl := congrArg List.length (hbits.symm.trans hz)
          simp only [List.length_append, List.length_nil] at hl
          omega
        cases ticks with
        | zero => omega
        | succ ticks =>
          obtain ⟨items, hit, hi⟩ := ih rest apps' (fun a hm => ha a (by simp [hm])) ht
            (acc ++ block item) ticks (by omega)
          refine ⟨item :: items, ?_, by simp [hgate, hi]⟩
          rw [Function.iterate_succ_apply]
          simp only [framingStep, firstPayload_pack, secondPayload_pack, ite_eq_right hn, hhead, htail]
          simpa only [List.append_assoc, stream_cons] using hit

theorem frameApplications_readMany (S : Signature) (width : Binary) (count : ℕ)
    (bits : Binary) (apps : List RawApplication)
    (ha : ∀ a ∈ apps, a.Valid S (decodeNat width))
    (h : readMany rawApplicationCodec count bits = some (apps, [])) :
    ∃ items : List Binary, frameApplications S bits = stream items ∧
      items.map (fun item => gateOutput S (pack width item)) = apps.map rawApplicationCodec.put := by
  have hcount := readManyApplication_length_le S width count bits apps [] ha h
  obtain ⟨items, hit, hi⟩ := framingIterate_readMany S width count bits apps ha h []
    bits.length (by simpa using hcount)
  exact ⟨items, by rw [frameApplications, unaryIteration, firstPayload_pack, secondPayload_pack,
    BinaryUnaryLengthMachine.lengthClock_length, hit, firstPayload_pack, List.nil_append], hi⟩

/-! The instance header carries four escaped blocks before the gate records. -/
theorem rawInstance_get_header {bits : Binary} {r : RawInstance} {tail : Binary}
    (h : rawCodec.get bits = some (r, tail)) :
    ∃ width count gateBits : Binary,
      bits = stream [width, r.2.1, r.2.2.1, count] ++ gateBits ∧ decodeNat width = r.1 ∧
      readMany rawApplicationCodec (decodeNat count) gateBits = some (r.2.2.2, tail) := by
  change (natCodec.pair (binaryCodec.pair (binaryCodec.pair rawApplicationCodec.list))).get bits =
    some (r, tail) at h
  cases hw : readBlock bits with
  | none => simp [Codec.pair, natCodec, hw] at h
  | some p =>
    rcases p with ⟨w, afterW⟩
    cases hx : readBlock afterW with
    | none => simp [Codec.pair, natCodec, binaryCodec, hw, hx] at h
    | some p =>
      rcases p with ⟨x, afterX⟩
      cases hy : readBlock afterX with
      | none => simp [Codec.pair, natCodec, binaryCodec, hw, hx, hy] at h
      | some p =>
        rcases p with ⟨y, afterY⟩
        cases hc : readBlock afterY with
        | none => simp [Codec.pair, Codec.list, natCodec, binaryCodec, hw, hx, hy, hc] at h
        | some p =>
          rcases p with ⟨count, gateBits⟩
          have hwidth : natCodec.get bits = some (decodeNat w, afterW) := by simp [natCodec, hw]
          have hin : binaryCodec.get afterW = some (x, afterX) := hx
          have hout : binaryCodec.get afterX = some (y, afterY) := hy
          have hcnt : natCodec.get afterY = some (decodeNat count, gateBits) := by simp [natCodec, hc]
          cases hm : readMany rawApplicationCodec (decodeNat count) gateBits with
          | none => simp [Codec.pair, Codec.list, hwidth, hin, hout, hcnt, hm] at h
          | some p =>
            rcases p with ⟨apps, rest⟩
            have he : ((decodeNat w, x, y, apps), rest) = (r, tail) := by
              simpa [Codec.pair, Codec.list, hwidth, hin, hout, hcnt, hm] using h
            cases he
            refine ⟨w, count, gateBits, ?_, rfl, hm⟩
            rw [readBlock_eq_some_input _ _ _ hw, readBlock_eq_some_input _ _ _ hx,
              readBlock_eq_some_input _ _ _ hy, readBlock_eq_some_input _ _ _ hc]
            simp only [stream_cons, stream_nil, List.append_nil, List.append_assoc]

end AdditiveDichotomyRebuild.BinaryNativeInstanceSanitize
