import AdditiveDichotomyRebuild.NativeParityPhysicalPauliSigns
import AdditiveDichotomyRebuild.OneSiteOverlapRigidity

/-! The physical supported rays of one parity sector supply the full
one-site overlap hypotheses for a family of original matrices. -/
namespace AdditiveDichotomyRebuild.NativePauliEvenToUnary

open GateSemantics NativeParityTranspositionTrace NativeExtraspecialOperatorBasis
open NativeFiniteTowerCliffordAssemblyLocalAlgebras
open PortLocalAxisGeometry OneSiteOverlapRigidity OneSiteCoefficientExtraction

noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem place_trans {k m n : ℕ} (p : Placement k m) (q : Placement m n)
    (A : QubitMatrix k) : place (p.trans q) A = place q (place p A) := by
  classical
  ext y x
  have h : AgreeOff (p.trans q) y x ↔ AgreeOff q y x ∧ AgreeOff p (restrict q y) (restrict q x) := by
    constructor
    · intro hg
      refine ⟨fun j hj => hg j (fun ⟨i,hi⟩ => hj ⟨p i,hi⟩), ?_⟩
      exact fun j hj => hg (q j) (fun ⟨i,hi⟩ => hj ⟨i,q.injective hi⟩)
    · rintro ⟨hq,hp⟩ j hj
      by_cases hjq : j ∈ Set.range q
      · obtain ⟨a,rfl⟩ := hjq
        exact hp a (fun ⟨b,hb⟩ => hj ⟨b,congrArg q hb⟩)
      · exact hq j hjq
  have hr (z : Bits n) : restrict (p.trans q) z = restrict p (restrict q z) := rfl
  rw [place,h,hr,hr,place,place]
  split_ifs <;> simp_all

private theorem embed_placement_in_support {k n : ℕ} (p : Placement k n)
    (S : Finset (Fin n)) (hS : ∀ i, p i ∈ S) :
    ∃ q : Placement k S.card, q.trans (supportPlacement S) = p := by
  let pS : Fin k ↪ S := ⟨fun i => ⟨p i,hS i⟩, fun _ _ h => p.injective (congrArg Subtype.val h)⟩
  refine ⟨pS.trans S.equivFin.toEmbedding,?_⟩
  apply Function.Embedding.ext
  intro i
  change (S.equivFin.symm (S.equivFin (pS i))).val = p i
  simp [pS]

private def supportOfPlacement {k n : ℕ} (p : Placement k n) : Finset (Fin n) :=
  Finset.univ.map p

@[simp] private theorem card_supportOfPlacement {k n : ℕ} (p : Placement k n) :
    (supportOfPlacement p).card = k := by simp [supportOfPlacement]

private theorem range_supportOfPlacement {k n : ℕ} (p : Placement k n) :
    Set.range p = (supportOfPlacement p : Set (Fin n)) := by
  ext j
  simp [supportOfPlacement]

variable {P : Type*} [CommGroup P] [Fintype P] [DecidableEq P]
  [Fact (∀ p : P, p*p=1)] {n : ℕ} {e : Bit} [Nonempty (parityLabels n e)]

private theorem placed_sector_signed_relation {k l : ℕ}
    (s : System P (parityLabels n e)) (hn : k+l < n)
    (p : Placement k n) (q : Placement l n) (A : QubitMatrix k) (B : QubitMatrix l)
    (hAp : PreservesPhysicalParity (place p A)) (hBp : PreservesPhysicalParity (place q B))
    (U V : MatUnit (parityLabels n e))
    (hU : (U : Mat (parityLabels n e)) = tensorZParityRestriction e (place p A))
    (hV : (V : Mat (parityLabels n e)) = tensorZParityRestriction e (place q B))
    (hu : project U ∈ representedPauli s) (hv : project V ∈ representedPauli s) :
    ∃ c : ℂ, (c = 1 ∨ c = -1) ∧ place p A * place q B = c • (place q B * place p A) := by
  let S := supportOfPlacement p
  let T := supportOfPlacement q
  have hcard : (S ∪ T).card < (Finset.univ : Finset (Fin n)).card := by
    have hs := Finset.card_union_le S T
    have heS : S.card = k := card_supportOfPlacement p
    have heT : T.card = l := card_supportOfPlacement q
    simp only [Finset.card_univ,Fintype.card_fin]
    omega
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  have hA : place p A ∈ localSpace (S : Set (Fin n)) := by
    rw [← range_supportOfPlacement p,localSpace_range_placement]
    exact ⟨A,rfl⟩
  have hB : place q B ∈ localSpace (T : Set (Fin n)) := by
    rw [← range_supportOfPlacement q,localSpace_range_placement]
    exact ⟨B,rfl⟩
  exact physical_signed_commutation_of_sectorPaulis s S T hi hA hB hAp hBp U V hU hV hu hv

/-- Fixed-width physical Pauli data determine the signs on arbitrary
overlaps by factoring the two placements through their common support. -/
theorem physicalOverlapSigned_of_sectorPaulis {k l : ℕ}
    (s : System P (parityLabels n e)) (hn : k+l < n) (A : QubitMatrix k) (B : QubitMatrix l)
    (hA : ∀ p : Placement k n, PreservesPhysicalParity (place p A) ∧
      ∃ U : MatUnit (parityLabels n e),
        (U : Mat (parityLabels n e)) = tensorZParityRestriction e (place p A) ∧
          project U ∈ representedPauli s)
    (hB : ∀ q : Placement l n, PreservesPhysicalParity (place q B) ∧
      ∃ V : MatUnit (parityLabels n e),
        (V : Mat (parityLabels n e)) = tensorZParityRestriction e (place q B) ∧
          project V ∈ representedPauli s) :
    PhysicalOverlapSigned A B := by
  intro m p q _
  let S := supportOfPlacement p ∪ supportOfPlacement q
  have hs : S.card ≤ n := by
    apply le_trans (Finset.card_union_le _ _)
    simp [hn.le]
  obtain ⟨a,ha⟩ := embed_placement_in_support p S
    (fun i => Finset.mem_union_left _ (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩))
  obtain ⟨b,hb⟩ := embed_placement_in_support q S
    (fun i => Finset.mem_union_right _ (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩))
  let f := Fin.castLEEmb hs
  obtain ⟨hap,U,hU,hu⟩ := hA (a.trans f)
  obtain ⟨hbp,V,hV,hv⟩ := hB (b.trans f)
  obtain ⟨c,hc,he⟩ := placed_sector_signed_relation s hn (a.trans f) (b.trans f) A B hap hbp U V hU hV hu hv
  have hab : place a A * place b B = c • (place b B * place a A) := by
    apply placementLinear_injective f
    rw [LinearMap.map_smul]
    change place f (_ * _) = c • place f (_ * _)
    simp only [place_mul,← place_trans]
    exact he
  refine ⟨c,hc,?_⟩
  have hv := congrArg (placementLinear (supportPlacement S)) hab
  rw [LinearMap.map_smul] at hv
  change place (supportPlacement S) (_ * _) = c • place (supportPlacement S) (_ * _) at hv
  simp only [place_mul,← place_trans,ha,hb] at hv
  exact hv

/-- Suppose every placement of each Hermitian unitary preserves parity
and restricts to a Pauli ray on a fixed sector. If the sum of any two
arities is below the ambient width, the family admits a common diagonal
frame or a common signed Pauli tensor frame. -/
theorem common_frame_of_sectorPauli_family {ι : Type*} (s : System P (parityLabels n e))
    (width : ι → ℕ) (T : (t : ι) → QubitMatrix (width t))
    (hwidth : ∀ t u, width t + width u < n)
    (hTH : ∀ t, TailHermitian (T t)) (hTU : ∀ t, IsUnitary (T t))
    (hdata : ∀ t (p : Placement (width t) n), PreservesPhysicalParity (place p (T t)) ∧
      ∃ U : MatUnit (parityLabels n e),
        (U : Mat (parityLabels n e)) = tensorZParityRestriction e (place p (T t)) ∧
          project U ∈ representedPauli s) :
    HasCommonDiagonalFrame width T ∨ HasCommonSignedPauliTensorFrame width T :=
  one_site_overlap_rigidity_unitary width T hTH hTU
    (fun t u => physicalOverlapSigned_of_sectorPaulis s (hwidth t u) (T t) (T u) (hdata t) (hdata u))

end
end AdditiveDichotomyRebuild.NativePauliEvenToUnary
