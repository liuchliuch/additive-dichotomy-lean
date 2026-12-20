import AdditiveDichotomyRebuild.BinaryAlgebraicComplexApproximation

/-! Fixed finite algebraic tables are computed by actual finite compositions
of the complex approximation machines. Both the list length prefix and all
entry words are printed by proved polynomial-time bit machines. -/
namespace AdditiveDichotomyRebuild.BinaryAlgebraicComplexApproximation

open ComputationalBitModel GateSemantics

noncomputable def listPayload {ι : Type*} (z : ι → ℂ)
    (hz : ∀ i, IsAlgebraic ℚ (z i)) : List ι → Binary → Binary
  | [], _ => []
  | i :: is, bits => complexOutput (z i) (hz i) bits ++ listPayload z hz is bits

theorem bitPolyTime_listPayload {ι : Type*} (z : ι → ℂ)
    (hz : ∀ i, IsAlgebraic ℚ (z i)) (indices : List ι) :
    BitPolyTime (listPayload z hz indices) := by
  induction indices with
  | nil => exact BinaryNaturalDivision.bitPolyTime_const []
  | cons i is ih => exact (bitPolyTime_complexOutput (z i) (hz i)).append ih

theorem listPayload_correct {ι : Type*} (z : ι → ℂ)
    (hz : ∀ i, IsAlgebraic ℚ (z i)) (indices : List ι) (bits : Binary) :
    ∃ ds : List DyadicComplex,
      listPayload z hz indices bits = ds.flatMap complexCodec.put ∧
      List.Forall₂ (fun i d => ‖complexValue d - z i‖ ≤
        (2 : ℝ) ^ (-(bits.length : ℤ))) indices ds := by
  induction indices with
  | nil => exact ⟨[], rfl, .nil⟩
  | cons i is ih =>
      obtain ⟨d, hd, he⟩ := complexOutput_correct_exact (z i) (hz i) bits
      obtain ⟨ds, hds, hes⟩ := ih
      refine ⟨d :: ds, ?_, .cons he hes⟩
      simp only [listPayload, hd, hds, List.flatMap_cons]

noncomputable def tableOutput {ι : Type*} (z : ι → ℂ)
    (hz : ∀ i, IsAlgebraic ℚ (z i)) (indices : List ι) (bits : Binary) : Binary :=
  natCodec.put indices.length ++ listPayload z hz indices bits

theorem bitPolyTime_tableOutput {ι : Type*} (z : ι → ℂ)
    (hz : ∀ i, IsAlgebraic ℚ (z i)) (indices : List ι) :
    BitPolyTime (tableOutput z hz indices) :=
  (BinaryNaturalDivision.bitPolyTime_const (natCodec.put indices.length)).append
    (bitPolyTime_listPayload z hz indices)

theorem tableOutput_correct {ι : Type*} (z : ι → ℂ)
    (hz : ∀ i, IsAlgebraic ℚ (z i)) (indices : List ι) (bits : Binary) :
    ∃ ds : List DyadicComplex,
      complexCodec.list.decode (tableOutput z hz indices bits) = some ds ∧
      List.Forall₂ (fun i d => ‖complexValue d - z i‖ ≤
        (2 : ℝ) ^ (-(bits.length : ℤ))) indices ds := by
  obtain ⟨ds, hd, he⟩ := listPayload_correct z hz indices bits
  refine ⟨ds, ?_, he⟩
  have hlen := he.length_eq
  have hout : tableOutput z hz indices bits = complexCodec.list.put ds := by
    simp only [tableOutput, hd, hlen, Codec.list]
  rw [hout]
  exact complexCodec.list.decode_put ds

/-- Every fixed finite table has a single actual machine. The index list is
fixed preprocessing, while the precision word is the varying machine input. -/
theorem exists_bitPolyTime_table {ι : Type*} (z : ι → ℂ)
    (hz : ∀ i, IsAlgebraic ℚ (z i)) (indices : List ι) :
    ∃ f : Binary → Binary, BitPolyTime f ∧ ∀ bits,
      ∃ ds : List DyadicComplex, complexCodec.list.decode (f bits) = some ds ∧
        List.Forall₂ (fun i d => ‖complexValue d - z i‖ ≤
          (2 : ℝ) ^ (-(bits.length : ℤ))) indices ds :=
  ⟨tableOutput z hz indices, bitPolyTime_tableOutput z hz indices,
    tableOutput_correct z hz indices⟩

abbrev GateEntry (G : GateLibrary) :=
  (g : Fin G.size) × (Bits (G.arity g) × Bits (G.arity g))

def gateEntryValue (G : GateLibrary) (e : GateEntry G) : ℂ :=
  G.matrix e.1 e.2.1 e.2.2

noncomputable def gateEntries (G : GateLibrary) : List (GateEntry G) := by
  classical
  exact Finset.univ.toList

@[simp] theorem mem_gateEntries (G : GateLibrary) (e : GateEntry G) :
    e ∈ gateEntries G := by
  classical
  simp [gateEntries]

theorem gateEntries_nodup (G : GateLibrary) : (gateEntries G).Nodup := by
  classical
  exact Finset.nodup_toList _

/-- One fixed finite bit machine prints all original native gate entries,
exactly once in the specified finite enumeration, with the requested complex
precision for every entry. Only the original library's algebraicity is used. -/
theorem exists_bitPolyTime_native_gate_table (G : GateLibrary) :
    ∃ f : Binary → Binary, BitPolyTime f ∧ ∀ bits,
      ∃ ds : List DyadicComplex, complexCodec.list.decode (f bits) = some ds ∧
        List.Forall₂ (fun e d => ‖complexValue d - gateEntryValue G e‖ ≤
          (2 : ℝ) ^ (-(bits.length : ℤ))) (gateEntries G) ds :=
  exists_bitPolyTime_table (gateEntryValue G)
    (fun e => G.algebraic e.1 e.2.1 e.2.2) (gateEntries G)

end AdditiveDichotomyRebuild.BinaryAlgebraicComplexApproximation
