import AdditiveDichotomyRebuild.ComputationalBitModel

/-!
# Streaming stability of the actual circuit codecs

Successful parsing is preserved when a suffix is appended, including for
noncanonical but accepted binary natural encodings. The property is proved
for the actual primitive parsers and preserved by their constructors; it is
not assumed for arbitrary `Codec`s merely from their printing left inverse.
-/
namespace AdditiveDichotomyRebuild.ComputationalBitModel

/-- Successful prefix parsing leaves an appended suffix untouched. -/
def Codec.AppendStable {α : Type} (c : Codec α) : Prop :=
  ∀ (bits : Binary) (a : α) (rest : Binary), c.get bits = some (a, rest) →
    ∀ suffix : Binary, c.get (bits ++ suffix) = some (a, rest ++ suffix)

theorem readBlock_append_of_eq (bits payload rest : Binary)
    (h : readBlock bits = some (payload, rest)) (suffix : Binary) :
    readBlock (bits ++ suffix) = some (payload, rest ++ suffix) := by
  induction bits using List.twoStepInduction generalizing payload rest with
  | nil => simp [readBlock] at h
  | singleton b =>
    cases b
    · simp [readBlock] at h
    · have he : ([], []) = (payload, rest) := by simpa [readBlock] using h
      cases he
      rfl
  | cons_cons b c xs ih _ =>
    cases b
    · cases hr : readBlock xs with
      | none => simp [readBlock, hr] at h
      | some p =>
        rcases p with ⟨ys, tail⟩
        have he : (c :: ys, tail) = (payload, rest) := by simpa [readBlock, hr] using h
        cases he
        simpa only [List.cons_append, readBlock, Option.map_some] using
          congrArg (Option.map (fun p : Binary × Binary => (c :: p.1, p.2)))
            (ih ys rest hr)
    · have he : ([], c :: xs) = (payload, rest) := by simpa [readBlock] using h
      cases he
      rfl

theorem binaryCodec_append_stable : binaryCodec.AppendStable :=
  readBlock_append_of_eq

theorem natCodec_append_stable : natCodec.AppendStable := by
  intro bits a rest h suffix
  cases hr : readBlock bits with
  | none => simp [natCodec, hr] at h
  | some p =>
    rcases p with ⟨bs, tail⟩
    have he : (Computability.decodeNat bs, tail) = (a, rest) := by
      simpa [natCodec, hr] using h
    cases he
    simp only [natCodec, readBlock_append_of_eq bits bs rest hr suffix, Option.map_some]

theorem Codec.AppendStable.pair {α β : Type} {ca : Codec α} {cb : Codec β}
    (ha : ca.AppendStable) (hb : cb.AppendStable) : (ca.pair cb).AppendStable := by
  intro bits a rest h suffix
  cases hca : ca.get bits with
  | none => simp [Codec.pair, hca] at h
  | some p =>
    rcases p with ⟨x, tail⟩
    cases hcb : cb.get tail with
    | none => simp [Codec.pair, hca, hcb] at h
    | some q =>
      rcases q with ⟨y, tail'⟩
      have he : ((x, y), tail') = (a, rest) := by
        simpa [Codec.pair, hca, hcb] using h
      cases he
      simp [Codec.pair, ha bits x tail hca suffix, hb tail y rest hcb suffix]

theorem readMany_append_of_eq {α : Type} (c : Codec α) (hc : c.AppendStable)
    (n : ℕ) (bits : Binary) (as : List α) (rest : Binary)
    (h : readMany c n bits = some (as, rest)) (suffix : Binary) :
    readMany c n (bits ++ suffix) = some (as, rest ++ suffix) := by
  induction n generalizing bits as rest with
  | zero =>
    have he : ([], bits) = (as, rest) := by simpa [readMany] using h
    cases he
    rfl
  | succ n ih =>
    cases hca : c.get bits with
    | none => simp [readMany, hca] at h
    | some p =>
      rcases p with ⟨x, tail⟩
      cases hrest : readMany c n tail with
      | none => simp [readMany, hca, hrest] at h
      | some q =>
        rcases q with ⟨xs, tail'⟩
        have he : (x :: xs, tail') = (as, rest) := by
          simpa [readMany, hca, hrest] using h
        cases he
        simp [readMany, hc bits x tail hca suffix, ih tail xs rest hrest]

theorem Codec.AppendStable.list {α : Type} {c : Codec α}
    (hc : c.AppendStable) : c.list.AppendStable := by
  intro bits as rest h suffix
  cases hn : natCodec.get bits with
  | none => simp [Codec.list, hn] at h
  | some p =>
    rcases p with ⟨n, tail⟩
    have hrest : readMany c n tail = some (as, rest) := by
      simpa [Codec.list, hn] using h
    simp only [Codec.list, natCodec_append_stable bits n tail hn suffix, Option.bind_some]
    exact readMany_append_of_eq c hc n tail as rest hrest suffix

theorem rawCodec_append_stable : rawCodec.AppendStable :=
  natCodec_append_stable.pair (binaryCodec_append_stable.pair
    (binaryCodec_append_stable.pair
      (natCodec_append_stable.pair natCodec_append_stable.list).list))

theorem Codec.get_eq_of_decode_eq {α : Type} (c : Codec α) {bits : Binary} {a : α}
    (h : c.decode bits = some a) : c.get bits = some (a, []) := by
  cases hc : c.get bits with
  | none => simp [Codec.decode, hc] at h
  | some p =>
    rcases p with ⟨x, tail⟩
    by_cases ht : tail = []
    · subst tail
      have hx : x = a := by simpa [Codec.decode, hc] using h
      simpa [hx] using hc
    · simp [Codec.decode, hc, ht] at h

theorem decodeInstance_get_eq {S : Signature} {bits : Binary} {i : Instance S}
    (h : decodeInstance S bits = some i) : rawCodec.get bits = some (i.val, []) := by
  cases hd : rawCodec.decode bits with
  | none => simp [decodeInstance, hd] at h
  | some r =>
    by_cases hr : r.Valid S
    · have hi : (⟨r, hr⟩ : Instance S) = i := by simpa [decodeInstance, hd, hr] using h
      have he : r = i.val := congrArg Subtype.val hi
      exact rawCodec.get_eq_of_decode_eq (he ▸ hd)
    · simp [decodeInstance, hd, hr] at h

end AdditiveDichotomyRebuild.ComputationalBitModel
