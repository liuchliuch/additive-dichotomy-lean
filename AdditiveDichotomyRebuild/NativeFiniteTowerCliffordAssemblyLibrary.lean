import AdditiveDichotomyRebuild.NativeFiniteTowerCliffordAssemblySourceNormalizer
import AdditiveDichotomyRebuild.CliffordCircuitEstimator

/-! # Reflect the recovered native frame to the original gate library

An actual ordered placement is a wire reindexing of the local matrix
tensored with the spectator identity. The full Pauli normalizer reflects
through both operations, so one fixed native width containing every gate
already determines the original library's Clifford condition.
-/
namespace AdditiveDichotomyRebuild.NativeFiniteTowerCliffordAssemblyLibrary
open GateSemantics ProjectiveTower PauliNormalForm TensorCliffordReflection
open CliffordCircuitEstimator MonomialCircuitEstimator TensorFrameReflection
open NativeExtraspecialOperatorBasis NativeCharacteristicPCore
open NativeFiniteTowerCliffordAssemblySourceNormalizer
open NativeFiniteTowerCliffordAssemblyPauliInclusion NativeFiniteTowerCliffordAssemblyLocalAlgebras
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1200000

/-- Both directions of the actual Pauli normalizer survive physical wire
relabeling. The reverse implication uses the inverse wire equivalence. -/
theorem wire_reindex_mem_normalizer_iff {m n : ℕ} (e : Fin m ≃ Fin n)
    (u : (QubitMatrix m)ˣ) :
    reindexUnit (wireBitsEquiv e) u ∈ Subgroup.normalizer (pauliSubgroup n : Set _) ↔
      u ∈ Subgroup.normalizer (pauliSubgroup m : Set _) := by
  constructor
  · intro h
    have hback := wire_reindex_mem_normalizer e.symm h
    simpa only [wireBitsEquiv_symm, reindexUnit_symm_apply] using hback
  · exact wire_reindex_mem_normalizer e

/-- Identity spectators can be removed from the full generated-Pauli
normalizer, including arity zero. -/
theorem blockTensorUnit_one_mem_normalizer_iff {k m : ℕ} (u : (QubitMatrix k)ˣ) :
    blockTensorUnit u (1 : (QubitMatrix m)ˣ) ∈
      Subgroup.normalizer (pauliSubgroup (k + m) : Set _) ↔
    u ∈ Subgroup.normalizer (pauliSubgroup k : Set _) := by
  constructor
  · intro hu
    apply Subgroup.mem_normalizer_iff.mpr
    intro p
    have hleft := blockTensorUnit_one_mem_pauliSubgroup_iff (m := m) p
    have hright := blockTensorUnit_one_mem_pauliSubgroup_iff (m := m) (u * p * u⁻¹)
    have hconj := Subgroup.mem_normalizer_iff.mp hu
      (blockTensorUnit p (1 : (QubitMatrix m)ˣ))
    rw [blockTensorUnit_conjugate] at hconj
    simp only [mul_one, mul_inv_cancel] at hconj
    exact hleft.symm.trans (hconj.trans hright)
  · intro hu
    exact blockTensorUnit_mem_normalizer hu
      (Subgroup.normalizer (pauliSubgroup m : Set (QubitMatrix m)ˣ)).one_mem

/-- Genuine arbitrary ordered-placement reflection, with no supplied
reflection or scalar-intersection certificate. -/
theorem isCliffordUnitary_place_iff {k n : ℕ} (p : Placement k n)
    {U : QubitMatrix k} (hU : IsUnitary U) :
    IsCliffordUnitary (place p U) ↔ IsCliffordUnitary U := by
  constructor
  · rintro ⟨hplaced, hn⟩
    refine ⟨hU, ?_⟩
    have he : toMatrixUnit (place p U) hplaced =
        reindexUnit (wireBitsEquiv (placementBlockWires p))
          (blockTensorUnit (toMatrixUnit U hU) (1 : (QubitMatrix (offCount p))ˣ)) := by
      apply Units.ext
      exact place_eq_wire_reindex_blockTensor p U
    rw [he] at hn
    exact (blockTensorUnit_one_mem_normalizer_iff (toMatrixUnit U hU)).mp
      ((wire_reindex_mem_normalizer_iff (placementBlockWires p) _).mp hn)
  · exact place_isCliffordUnitary p

/-- The same unary frame is retained when spectator wires are removed. -/
theorem isCliffordUnitary_inFrame_place_iff {k n : ℕ} (V : UnaryFrame)
    (p : Placement k n) {U : QubitMatrix k} (hU : IsUnitary U) :
    IsCliffordUnitary (inFrame V (place p U)) ↔ IsCliffordUnitary (inFrame V U) := by
  rw [inFrame_place]
  exact isCliffordUnitary_place_iff p (inFrame_isUnitary V hU)

/-- At one width containing each gate, native-placement Clifford control
reflects to every original gate in exactly the same frame. This includes
empty libraries and zero-arity gates; positive width is unnecessary. -/
theorem library_clifford_in_of_native_placements (G : GateLibrary) {n : ℕ}
    (V : UnaryFrame) (hwidth : ∀ g, G.arity g ≤ n)
    (h : ∀ a : GateApplication G n,
      IsCliffordUnitary (inFrame V (nativeGateUnit a).val)) : LibraryCliffordIn G V := by
  intro g
  let p : Placement (G.arity g) n := {
    toFun i := ⟨i.val, lt_of_lt_of_le i.isLt (hwidth g)⟩
    inj' := by intro i j hij; apply Fin.ext; exact congrArg (fun x : Fin n => x.val) hij }
  exact (isCliffordUnitary_inFrame_place_iff V p (G.unitary g)).mp (h ⟨g, p⟩)

theorem satisfiesCliffordCondition_of_native_placements (G : GateLibrary) {n : ℕ}
    (hwidth : ∀ g, G.arity g ≤ n)
    (h : ∃ V : UnaryFrame, ∀ a : GateApplication G n,
      IsCliffordUnitary (inFrame V (nativeGateUnit a).val)) : SatisfiesCliffordCondition G := by
  obtain ⟨V, hV⟩ := h
  exact ⟨V, library_clifford_in_of_native_placements G V hwidth hV⟩

/-- Original-library endpoint of the elementary core/block/frame chain.
The source two-block inclusion and physical-width moment hypotheses remain
explicit; no finite classification or inclusion assertion is postulated. -/
theorem native_core_satisfiesCliffordCondition (G : GateLibrary) (n : ℕ)
    [Fintype (widthGroup G n)] {k : ℕ}
    (hwidth : ∀ g, G.arity g ≤ n)
    (hd : 2 ≤ Fintype.card (Bits n))
    (hm : FiniteMoment.fourthMoment (fun g => (nativeUnitaryRepresentation G n g).val) = 2)
    (hn : ¬ pCore 2 (widthGroup G n) ≤ Subgroup.center (widthGroup G n))
    (Qb : {J : Finset (Fin n) // J.card = k} → Type*)
    [∀ J, CommGroup (Qb J)] [∀ J, Fintype (Qb J)] [∀ J, DecidableEq (Qb J)]
    (t : (J : {J : Finset (Fin n) // J.card = k}) → System (Qb J) (Bits J.val.card))
    (hinclusion : ∀ J q,
      project (placedUnit (supportPlacement J.val) ((t J).representative q)) ∈ nativeCorePauli G n)
    (hkpos : 0 < k) (hk : k < n) : SatisfiesCliffordCondition G := by
  obtain ⟨V, _, _, hV⟩ := native_core_common_unary_clifford_frame G n
    hd hm hn Qb t hinclusion hkpos hk
  exact ⟨V, library_clifford_in_of_native_placements G V hwidth hV⟩

end
end AdditiveDichotomyRebuild.NativeFiniteTowerCliffordAssemblyLibrary
