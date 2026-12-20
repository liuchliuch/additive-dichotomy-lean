import AdditiveDichotomyRebuild.CodecAppendSemantics

/-!
# Size bounds for all successfully decoded circuit descriptions

These bounds apply to arbitrary accepted inputs, including noncanonical
binary natural encodings. Endpoint widths, gate counts, and port counts are
charged to the actual input, rather than only to a canonical re-encoding.
-/
namespace AdditiveDichotomyRebuild.ComputationalBitModel

theorem readBlock_eq_some_input (bits payload rest : Binary)
    (h : readBlock bits = some (payload, rest)) : bits = block payload ++ rest := by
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
            have he : (c :: ys, tail) = (payload, rest) := by
              simpa [readBlock, hr] using h
            cases he
            simp [block, ih ys rest hr]
      · have he : ([], c :: xs) = (payload, rest) := by simpa [readBlock] using h
        cases he
        rfl

/-- A lower bound on the number of input symbols consumed by a successful parse. -/
def Codec.Consumes {α : Type} (c : Codec α) (weight : α → ℕ) : Prop :=
  ∀ (bits : Binary) (a : α) (rest : Binary), c.get bits = some (a, rest) →
    weight a + rest.length ≤ bits.length

theorem binaryCodec_consumes : binaryCodec.Consumes (fun bs => 2 * bs.length + 1) := by
  intro bits payload rest h
  have he := readBlock_eq_some_input bits payload rest h
  simp [he]

theorem natCodec_consumes : natCodec.Consumes (fun _ => 1) := by
  intro bits n rest h
  cases hr : readBlock bits with
  | none => simp [natCodec, hr] at h
  | some p =>
      rcases p with ⟨payload, tail⟩
      have he : (Computability.decodeNat payload, tail) = (n, rest) := by
        simpa [natCodec, hr] using h
      cases he
      have hb := binaryCodec_consumes bits payload rest hr
      dsimp at hb ⊢
      omega

theorem Codec.Consumes.pair {α β : Type} {ca : Codec α} {cb : Codec β}
    {wa : α → ℕ} {wb : β → ℕ} (ha : ca.Consumes wa) (hb : cb.Consumes wb) :
    (ca.pair cb).Consumes (fun p => wa p.1 + wb p.2) := by
  intro bits a rest h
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
          have h₁ := ha bits x tail hca
          have h₂ := hb tail y rest hcb
          dsimp
          omega

theorem readMany_consumes {α : Type} (c : Codec α) {weight : α → ℕ}
    (hc : c.Consumes weight) (n : ℕ) (bits : Binary) (as : List α) (rest : Binary)
    (h : readMany c n bits = some (as, rest)) :
    (as.map weight).sum + rest.length ≤ bits.length := by
  induction n generalizing bits as rest with
  | zero =>
      have he : ([], bits) = (as, rest) := by simpa [readMany] using h
      cases he
      simp
  | succ n ih =>
      cases hca : c.get bits with
      | none => simp [readMany, hca] at h
      | some p =>
          rcases p with ⟨x, tail⟩
          cases ht : readMany c n tail with
          | none => simp [readMany, hca, ht] at h
          | some q =>
              rcases q with ⟨xs, tail'⟩
              have he : (x :: xs, tail') = (as, rest) := by
                simpa [readMany, hca, ht] using h
              cases he
              have h₁ := hc bits x tail hca
              have h₂ := ih tail xs rest ht
              simp only [List.map_cons, List.sum_cons]
              omega

theorem Codec.Consumes.list {α : Type} {c : Codec α} {weight : α → ℕ}
    (hc : c.Consumes weight) : c.list.Consumes (fun as => 1 + (as.map weight).sum) := by
  intro bits as rest h
  cases hn : natCodec.get bits with
  | none => simp [Codec.list, hn] at h
  | some p =>
      rcases p with ⟨n, tail⟩
      have ht : readMany c n tail = some (as, rest) := by
        simpa [Codec.list, hn] using h
      have h₁ := natCodec_consumes bits n tail hn
      have h₂ := readMany_consumes c hc n tail as rest ht
      dsimp at h₁ ⊢
      omega

def RawInstance.bitCost (r : RawInstance) : ℕ :=
  4 + 2 * r.2.1.length + 2 * r.2.2.1.length +
    (r.2.2.2.map (fun a => 2 + a.2.length)).sum

theorem rawCodec_consumes : rawCodec.Consumes RawInstance.bitCost := by
  have h := natCodec_consumes.pair (binaryCodec_consumes.pair
    (binaryCodec_consumes.pair
      (natCodec_consumes.pair natCodec_consumes.list).list))
  intro bits r rest hr
  have hb := h bits r rest hr
  convert hb using 1
  simp [RawInstance.bitCost, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
  ring

/-- Actual accepted input size, without a canonical encoding hypothesis. -/
theorem decoded_instance_bitCost {S : Signature} {bits : Binary} {i : Instance S}
    (h : decodeInstance S bits = some i) : i.val.bitCost ≤ bits.length := by
  simpa using rawCodec_consumes bits i.val [] (decodeInstance_get_eq h)

theorem width_le_decoded_input_length {S : Signature} {bits : Binary} {i : Instance S}
    (h : decodeInstance S bits = some i) : i.width ≤ bits.length := by
  have hb := decoded_instance_bitCost h
  have hx := i.property.1
  simp only [RawInstance.bitCost] at hb
  change i.val.1 ≤ bits.length
  omega

theorem length_le_sum_application_cost (as : List RawApplication) :
    2 * as.length ≤ (as.map (fun a => 2 + a.2.length)).sum := by
  induction as with
  | nil => simp
  | cons a as ih => simp only [List.length_cons, List.map_cons, List.sum_cons]; omega

theorem gate_count_le_decoded_input_length {S : Signature} {bits : Binary} {i : Instance S}
    (h : decodeInstance S bits = some i) : i.val.2.2.2.length ≤ bits.length := by
  have hb := decoded_instance_bitCost h
  have hg := length_le_sum_application_cost i.val.2.2.2
  simp only [RawInstance.bitCost] at hb
  omega

theorem full_endpoint_cost_le_decoded_input_length {S : Signature}
    {bits : Binary} {i : Instance S} (h : decodeInstance S bits = some i) :
    4 + 4 * i.width + 2 * i.val.2.2.2.length ≤ bits.length := by
  have hb := decoded_instance_bitCost h
  have hg := length_le_sum_application_cost i.val.2.2.2
  have hx := i.property.1
  have hy := i.property.2.1
  simp only [RawInstance.bitCost] at hb
  change 4 + 4 * i.val.1 + 2 * i.val.2.2.2.length ≤ bits.length
  omega

end AdditiveDichotomyRebuild.ComputationalBitModel
