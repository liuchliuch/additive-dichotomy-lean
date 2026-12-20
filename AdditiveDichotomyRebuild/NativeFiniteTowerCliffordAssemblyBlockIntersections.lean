import AdditiveDichotomyRebuild.NativeFiniteTowerCliffordAssemblyLocalAlgebras

/-! # Recovery of small physical block algebras from large coordinate blocks

For k < n, the intersection of all k-wire sets containing L is exactly L.
The proved physical-placement range theorem transports this combinatorial
identity to actual matrix algebras. Consequently coordinate large blocks
in an actual extraspecial operator basis give coordinate small blocks,
including exactly four Pauli rays at every single physical port.
-/
namespace AdditiveDichotomyRebuild.NativeFiniteTowerCliffordAssemblyBlockIntersections
open GateSemantics NativeFiniteTowerCliffordAssemblyLocalAlgebras
open NativeExtraspecialOperatorBasis
noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

def BlocksAbove {n : ℕ} (L : Finset (Fin n)) (k : ℕ) :=
  {J : Finset (Fin n) // L ⊆ J ∧ J.card = k}

/-- Every outside wire can be omitted while completing L to a k-block. -/
theorem exists_block_avoiding {n k : ℕ} (L : Finset (Fin n))
    (hL : L.card ≤ k) (hk : k < n) (i : Fin n) (hi : i ∉ L) :
    ∃ J : BlocksAbove L k, i ∉ J.val := by
  classical
  have hsub : L ⊆ Finset.univ.erase i := by
    intro j hj
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    exact fun h => hi (h ▸ hj)
  have hcard : k ≤ (Finset.univ.erase i).card := by
    simp only [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin]
    omega
  obtain ⟨J, hLJ, hJ, hJcard⟩ := Finset.exists_subsuperset_card_eq hsub hL hcard
  exact ⟨⟨J, hLJ, hJcard⟩, fun h => (Finset.mem_erase.mp (hJ h)).1 rfl⟩

theorem intersection_blocksAbove {n k : ℕ} (L : Finset (Fin n))
    (hL : L.card ≤ k) (hk : k < n) :
    (⋂ J : BlocksAbove L k, (J.val : Set (Fin n))) = (L : Set (Fin n)) := by
  classical
  ext i
  simp only [Set.mem_iInter, Finset.mem_coe]
  constructor
  · intro hi
    by_contra hnot
    obtain ⟨J, hJ⟩ := exists_block_avoiding L hL hk i hnot
    exact hJ (hi J)
  · intro hi J
    exact J.property.1 hi

/-- The source local-algebra intersection, on the full actual physical space. -/
theorem localSpace_eq_iInf_blocksAbove {n k : ℕ} (L : Finset (Fin n))
    (hL : L.card ≤ k) (hk : k < n) :
    localSpace (L : Set (Fin n)) =
      ⨅ J : BlocksAbove L k, localSpace (J.val : Set (Fin n)) := by
  rw [← localSpace_iInter, intersection_blocksAbove L hL hk]

/-- Coordinates are recovered in the same fixed ambient basis. -/
theorem localSpace_coordinate_of_blocks {n k : ℕ} {ι : Type*}
    (b : Module.Basis ι ℂ (QubitMatrix n)) (L : Finset (Fin n))
    (hL : L.card ≤ k) (hk : k < n)
    (hblocks : ∀ J : BlocksAbove L k, IsCoordinate b (localSpace (J.val : Set (Fin n)))) :
    IsCoordinate b (localSpace (L : Set (Fin n))) := by
  rw [localSpace_eq_iInf_blocksAbove L hL hk]
  exact isCoordinate_iInf b _ hblocks

theorem singleton_coordinate_of_blocks {n k : ℕ} {ι : Type*}
    (b : Module.Basis ι ℂ (QubitMatrix n)) (hkpos : 0 < k) (hk : k < n)
    (hblocks : ∀ J : Finset (Fin n), J.card = k →
      IsCoordinate b (localSpace (J : Set (Fin n)))) (i : Fin n) :
    IsCoordinate b (localSpace ({i} : Set (Fin n))) := by
  simpa only [Finset.coe_singleton] using
    localSpace_coordinate_of_blocks b {i} (by simp; omega) hk
      (fun J => hblocks J.val J.property.2)

theorem coordinateSpace_finrank {ι V : Type*} [Fintype ι]
    [AddCommGroup V] [Module ℂ V] (b : Module.Basis ι ℂ V) (S : Set ι) :
    Module.finrank ℂ (coordinateSpace b S) = Nat.card S := by
  classical
  let : Fintype S := Fintype.ofFinite S
  have he : b '' S = Set.range (fun i : S => b i.val) := by
    ext x
    simp
  rw [coordinateSpace, he, finrank_span_eq_card]
  · exact Nat.card_eq_fintype_card.symm
  · exact b.linearIndependent.comp Subtype.val Subtype.val_injective

section IntrinsicPauli
variable {P : Type*} [CommGroup P] [Fintype P] [DecidableEq P] {n k : ℕ}

/-- The original actual representatives selected by their physical support. -/
def localPauliLabels (s : System P (Bits n)) (L : Set (Fin n)) : Set P :=
  {p | (s.representative p : QubitMatrix n) ∈ localSpace L}

theorem coordinateSpace_labels_eq {ι V : Type*} [AddCommGroup V] [Module ℂ V]
    (b : Module.Basis ι ℂ V) (W : Submodule ℂ V) (hW : IsCoordinate b W) :
    W = coordinateSpace b {i | b i ∈ W} := by
  obtain ⟨S, rfl⟩ := hW
  congr 1
  ext i
  exact b.self_mem_span_image.symm

/-- The local algebra is spanned by precisely those ambient Pauli basis
elements that belong to it, provided the containing block algebras
are coordinate in the same basis. -/
theorem localPauliLabels_span_of_blocks (s : System P (Bits n))
    (L : Finset (Fin n)) (hL : L.card ≤ k) (hk : k < n)
    (hblocks : ∀ J : BlocksAbove L k,
      IsCoordinate (operatorBasis s) (localSpace (J.val : Set (Fin n)))) :
    localSpace (L : Set (Fin n)) =
      Submodule.span ℂ ((fun p => (s.representative p : QubitMatrix n)) ''
        localPauliLabels s (L : Set (Fin n))) := by
  have h := coordinateSpace_labels_eq (operatorBasis s) (localSpace (L : Set (Fin n)))
    (localSpace_coordinate_of_blocks (operatorBasis s) L hL hk hblocks)
  simpa only [coordinateSpace, operatorBasis_apply, localPauliLabels] using h

theorem localPauliLabels_card_of_blocks (s : System P (Bits n))
    (L : Finset (Fin n)) (hL : L.card ≤ k) (hk : k < n)
    (hblocks : ∀ J : BlocksAbove L k,
      IsCoordinate (operatorBasis s) (localSpace (J.val : Set (Fin n)))) :
    Nat.card (localPauliLabels s (L : Set (Fin n))) = 4 ^ L.card := by
  have h := coordinateSpace_labels_eq (operatorBasis s) (localSpace (L : Set (Fin n)))
    (localSpace_coordinate_of_blocks (operatorBasis s) L hL hk hblocks)
  have he := congrArg (fun W : Submodule ℂ (QubitMatrix n) => Module.finrank ℂ W) h
  rw [localSpace_finrank, coordinateSpace_finrank] at he
  simpa only [operatorBasis_apply, localPauliLabels] using he.symm

/-- Precisely four intrinsic Pauli rays lie on each physical unary site. -/
theorem singleton_has_four_intrinsic_pauli_rays (s : System P (Bits n))
    (hkpos : 0 < k) (hk : k < n)
    (hblocks : ∀ J : Finset (Fin n), J.card = k →
      IsCoordinate (operatorBasis s) (localSpace (J : Set (Fin n)))) (i : Fin n) :
    Nat.card (localPauliLabels s {i}) = 4 ∧
      localSpace ({i} : Set (Fin n)) =
        Submodule.span ℂ ((fun p => (s.representative p : QubitMatrix n)) ''
          localPauliLabels s {i}) := by
  have hL : ({i} : Finset (Fin n)).card ≤ k := by simp; omega
  have hb (J : BlocksAbove ({i} : Finset (Fin n)) k) := hblocks J.val J.property.2
  constructor
  · simpa using localPauliLabels_card_of_blocks s {i} hL hk hb
  · simpa only [Finset.coe_singleton] using localPauliLabels_span_of_blocks s {i} hL hk hb

end IntrinsicPauli
end
end AdditiveDichotomyRebuild.NativeFiniteTowerCliffordAssemblyBlockIntersections
