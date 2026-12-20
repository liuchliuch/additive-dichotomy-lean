import AdditiveDichotomyRebuild.BinaryNativeApplicationParserBlocks

/-!
# A native-application parser whose work is fixed by the gate signature

The natural gate index selects one of finitely many compiled parsers. A
selected parser consumes exactly `arity + 2` escaped blocks: gate index,
port-list count, and ports. The claimed port-list count never controls a
loop. All raw inputs run in polynomial time, including invalid gate indices
and arbitrarily large claimed binary counts.
-/
namespace AdditiveDichotomyRebuild.BinaryNativeApplicationParser

open ComputationalBitModel Computability BinaryBlockDecoderMachine BinarySecondBlockDecoder
open BinaryConditionalMachine
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)

def rawApplicationCodec : Codec RawApplication := natCodec.pair natCodec.list

def applicationPayloads (a : RawApplication) : List Binary :=
  encodeNat a.1 :: encodeNat a.2.length :: a.2.map encodeNat

theorem applicationPayloads_length (a : RawApplication) :
    (applicationPayloads a).length = a.2.length + 2 := by
  simp only [applicationPayloads, List.length_cons, List.length_map]

theorem rawApplicationCodec_put_stream (a : RawApplication) :
    rawApplicationCodec.put a = (applicationPayloads a).flatMap block := by
  simp only [rawApplicationCodec, Codec.pair, Codec.list, natCodec, applicationPayloads,
    List.flatMap_cons, List.flatMap_map]

private theorem dispatchNatural_eq_of_key (payload fallback : Binary → Binary)
    (entries : List (ℕ × (Binary → Binary))) (bits : Binary) (n : ℕ) (result : Binary)
    (hkey : decodeNat (payload bits) = n)
    (hmem : n ∈ entries.map Prod.fst)
    (hsame : ∀ entry ∈ entries, entry.1 = n → entry.2 bits = result) :
    dispatchNatural payload fallback entries bits = result := by
  induction entries with
  | nil => simp at hmem
  | cons entry entries ih =>
      by_cases he : decodeNat (payload bits) = entry.1
      · rw [dispatchNatural, ite_eq_left he]
        exact hsame entry (by simp) (he.symm.trans hkey)
      · rw [dispatchNatural, ite_eq_right he]
        apply ih
        · have hn : n ≠ entry.1 := fun hn => he (hkey.trans hn)
          simpa only [List.map_cons, List.mem_cons, hn, false_or] using hmem
        · intro e hm hval
          exact hsame e (by simp [hm]) hval

private theorem dispatchNatural_property (payload fallback : Binary → Binary)
    (entries : List (ℕ × (Binary → Binary))) (bits : Binary) (P : Binary → Prop)
    (hfallback : P (fallback bits)) (hbranches : ∀ entry ∈ entries, P (entry.2 bits)) :
    P (dispatchNatural payload fallback entries bits) := by
  induction entries with
  | nil => exact hfallback
  | cons entry entries ih =>
      simp only [dispatchNatural]
      split_ifs
      · exact hbranches entry (by simp)
      · exact ih (fun e he => hbranches e (by simp [he]))

def applicationBranches (S : Signature) : List (ℕ × (Binary → Binary)) :=
  List.ofFn (fun g : Fin S.size => (g.val, splitBlocks (S.arity g + 2)))

/-- Invalid gate indices use the fixed two-block parser. This is total
error behavior, not a validity decision for the decoded application. -/
def splitApplication (S : Signature) : Binary → Binary :=
  dispatchNatural firstPayload (splitBlocks 2) (applicationBranches S)

def applicationHead (S : Signature) (bits : Binary) : Binary := firstPayload (splitApplication S bits)
def applicationTail (S : Signature) (bits : Binary) : Binary := secondPayload (splitApplication S bits)

theorem bitPolyTime_splitApplication (S : Signature) : BitPolyTime (splitApplication S) := by
  apply bitPolyTime_dispatchNatural bitPolyTime_firstPayload (bitPolyTime_splitBlocks 2)
  intro entry he
  obtain ⟨g, rfl⟩ := List.mem_ofFn.mp he
  exact bitPolyTime_splitBlocks (S.arity g + 2)

theorem bitPolyTime_applicationHead (S : Signature) : BitPolyTime (applicationHead S) := by
  unfold applicationHead
  simpa only [Function.comp_def] using
    bitPolyTime_firstPayload.comp (bitPolyTime_splitApplication S)

theorem bitPolyTime_applicationTail (S : Signature) : BitPolyTime (applicationTail S) := by
  unfold applicationTail
  simpa only [Function.comp_def] using
    bitPolyTime_secondPayload.comp (bitPolyTime_splitApplication S)

theorem splitApplication_gate (S : Signature) (bits : Binary) (g : Fin S.size)
    (hkey : decodeNat (firstPayload bits) = g.val) :
    splitApplication S bits = splitBlocks (S.arity g + 2) bits := by
  apply dispatchNatural_eq_of_key _ _ _ _ g.val _ hkey
  · apply List.mem_map.mpr
    exact ⟨(g.val, splitBlocks (S.arity g + 2)), List.mem_ofFn.mpr ⟨g, rfl⟩, rfl⟩
  · intro entry he hval
    obtain ⟨g', rfl⟩ := List.mem_ofFn.mp he
    have hg : g' = g := Fin.ext hval
    subst g'
    rfl

theorem encoded_gate_index (a : RawApplication) (suffix : Binary) :
    decodeNat (firstPayload (rawApplicationCodec.put a ++ suffix)) = a.1 := by
  rw [rawApplicationCodec_put_stream]
  simp only [applicationPayloads, List.flatMap_cons, List.append_assoc,
    firstPayload_block_append, decode_encodeNat]

/-- Exact original application and suffix for every valid canonical native
application, without inspecting the claimed port count as a loop budget. -/
theorem splitApplication_valid_encoded (S : Signature) (n : ℕ) (a : RawApplication)
    (ha : a.Valid S n) (suffix : Binary) :
    splitApplication S (rawApplicationCodec.put a ++ suffix) = pack (rawApplicationCodec.put a) suffix := by
  obtain ⟨hg, hlen, _, _⟩ := ha
  have hcount : (applicationPayloads a).length = S.arity ⟨a.1, hg⟩ + 2 := by
    rw [applicationPayloads_length, hlen]
  rw [splitApplication_gate S _ ⟨a.1, hg⟩ (encoded_gate_index a suffix), ← hcount,
    splitBlocks, rawApplicationCodec_put_stream,
    prefixBlocks_stream_append, skipBlocks_stream_append]

theorem applicationHead_valid_encoded (S : Signature) (n : ℕ) (a : RawApplication)
    (ha : a.Valid S n) (suffix : Binary) :
    applicationHead S (rawApplicationCodec.put a ++ suffix) = rawApplicationCodec.put a := by
  rw [applicationHead, splitApplication_valid_encoded S n a ha suffix, firstPayload_pack]

theorem applicationTail_valid_encoded (S : Signature) (n : ℕ) (a : RawApplication)
    (ha : a.Valid S n) (suffix : Binary) :
    applicationTail S (rawApplicationCodec.put a ++ suffix) = suffix := by
  rw [applicationTail, splitApplication_valid_encoded S n a ha suffix, secondPayload_pack]

/-- A constant depending only on the fixed finite gate signature. -/
def blockBudget (S : Signature) : ℕ := Finset.univ.sup S.arity + 2

theorem splitApplication_eq_splitBlocks (S : Signature) (bits : Binary) :
    ∃ k, 2 ≤ k ∧ k ≤ blockBudget S ∧ splitApplication S bits = splitBlocks k bits := by
  apply dispatchNatural_property _ _ _ _
    (fun result => ∃ k, 2 ≤ k ∧ k ≤ blockBudget S ∧ result = splitBlocks k bits)
  · exact ⟨2, le_rfl, by simp [blockBudget], rfl⟩
  · intro entry he
    obtain ⟨g, rfl⟩ := List.mem_ofFn.mp he
    refine ⟨S.arity g + 2, by omega, ?_, rfl⟩
    exact Nat.add_le_add_right (Finset.le_sup (f := S.arity) (Finset.mem_univ g)) 2

/-- All raw tails make physical progress, independently of numeric fields. -/
theorem applicationTail_length_le_sub_two (S : Signature) (bits : Binary) :
    (applicationTail S bits).length ≤ bits.length - 2 := by
  obtain ⟨k, hk, _, he⟩ := splitApplication_eq_splitBlocks S bits
  rw [applicationTail, he, splitBlocks, secondPayload_pack]
  have hs := skipBlocks_length_le_sub k bits
  omega

/-- Even malformed blocks add at most a signature-dependent constant. -/
theorem applicationHead_tail_length_le (S : Signature) (bits : Binary) :
    (applicationHead S bits).length + (applicationTail S bits).length ≤ bits.length + blockBudget S := by
  obtain ⟨k, _, hk, he⟩ := splitApplication_eq_splitBlocks S bits
  rw [applicationHead, applicationTail, he, splitBlocks, firstPayload_pack, secondPayload_pack]
  exact (prefix_skip_length_le k bits).trans (Nat.add_le_add_left hk bits.length)

end AdditiveDichotomyRebuild.BinaryNativeApplicationParser
