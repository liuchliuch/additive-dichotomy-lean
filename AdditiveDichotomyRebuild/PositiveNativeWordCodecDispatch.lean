import AdditiveDichotomyRebuild.PositiveNativeWordCodecOperations

/-! Every raw input to the compiled finite dispatch program selects either
the explicit fallback or a branch for an actual signed native application. -/
namespace AdditiveDichotomyRebuild.PositiveNativeWordCodec

open GateSemantics PositiveWordSubstitution ComputationalBitModel
open BinaryConditionalMachine BinaryFramedListFold
open SignedWordCommutatorStability (inverseWord inverseWord_length)

private theorem dispatchBy_cases (key fallback : Binary → Binary)
    (entries : List (Binary × (Binary → Binary))) (bits : Binary) :
    dispatchBy key fallback entries bits = fallback bits ∨
      ∃ entry ∈ entries, dispatchBy key fallback entries bits = entry.2 bits := by
  induction entries with
  | nil => exact Or.inl rfl
  | cons entry entries ih =>
    by_cases h : key bits = entry.1
    · right
      exact ⟨entry, by simp, by simp only [dispatchBy, ite_eq_left h]⟩
    · simp only [dispatchBy, ite_eq_right h]
      rcases ih with hf | ⟨e, he, hr⟩
      · exact Or.inl hf
      · exact Or.inr ⟨e, by simp [he], hr⟩

/-- Complete case analysis, including malformed inputs and empty alphabets. -/
theorem signedDispatch_cases (G : GateLibrary) (n : ℕ)
    (key fallback : Binary → Binary) (branch : SignedApplication G n → Binary → Binary)
    (bits : Binary) :
    signedDispatch G n key fallback branch bits = fallback bits ∨
      ∃ a ∈ signedAlphabet G n,
        signedDispatch G n key fallback branch bits = branch a bits := by
  rcases dispatchBy_cases key fallback
      ((signedAlphabet G n).map (fun a => (signedApplicationPayload a, branch a))) bits with
      hf | ⟨entry, he, hr⟩
  · exact Or.inl hf
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp he
    exact Or.inr ⟨a, ha, hr⟩

/-- Pointwise branch properties survive the actual compiled dispatcher. -/
theorem signedDispatch_property (G : GateLibrary) (n : ℕ)
    (key fallback : Binary → Binary) (branch : SignedApplication G n → Binary → Binary)
    (bits : Binary) (P : Binary → Prop) (hfallback : P (fallback bits))
    (hbranch : ∀ a, P (branch a bits)) :
    P (signedDispatch G n key fallback branch bits) := by
  rcases signedDispatch_cases G n key fallback branch bits with hf | ⟨a, _, ha⟩
  · rw [hf]
    exact hfallback
  · rw [ha]
    exact hbranch a

/-- Each actual physical item requires at least one escaped framing bit. -/
theorem signedWord_length_le_encoding_length {G : GateLibrary} {n : ℕ}
    (w : SignedWord G n) : w.length ≤ (encodeSignedWord w).length := by
  have h := length_le_stream_length (w.map signedApplicationPayload)
  rw [List.length_map] at h
  rw [encodeSignedWord_eq, List.length_append]
  omega

theorem circuit_length_le_encoding_length {G : GateLibrary} {n : ℕ}
    (w : Circuit G n) : w.length ≤ (encodeCircuit w).length := by
  have h := length_le_stream_length (w.map applicationPayload)
  rw [List.length_map] at h
  rw [encodeCircuit_eq, List.length_append]
  omega

/-- The inverse program retains exactly one semantic item per original item. -/
theorem inverseWordOutput_item_count {G : GateLibrary} {n : ℕ} (w : SignedWord G n) :
    (inverseWord w).length = w.length := inverseWord_length w

end AdditiveDichotomyRebuild.PositiveNativeWordCodec
