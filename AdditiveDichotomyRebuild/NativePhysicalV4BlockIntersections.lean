import AdditiveDichotomyRebuild.NativePhysicalV4Faithful
import AdditiveDichotomyRebuild.NativeFiniteTowerCliffordAssemblyBlockIntersections

/-! The local commuting algebras on the actual simultaneous eigenspace.
Faithfulness identifies their common physical lifts. -/
namespace AdditiveDichotomyRebuild.NativePhysicalV4Sector

open GateSemantics
open NativeFiniteTowerCliffordAssemblyLocalAlgebras
open NativeFiniteTowerCliffordAssemblyBlockIntersections

noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

def globalCommutingSpace (n : ℕ) : Submodule ℂ (QubitMatrix n) where
  carrier := {A | CommutesWithGlobals A}
  zero_mem' := ⟨Commute.zero_left _,Commute.zero_left _⟩
  add_mem' hA hB := ⟨hA.1.add_left hB.1,hA.2.add_left hB.2⟩
  smul_mem' c _ hA := hA.smul c

def jointRestrictionLinear {n : ℕ} (a b : Bit) :
    globalCommutingSpace n →ₗ[ℂ] Module.End ℂ (jointSector n a b) where
  toFun A := jointRestriction a b A.val A.property
  map_add' A B := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    exact DFunLike.congr_fun (map_add (Matrix.toEuclideanCLM (𝕜 := ℂ)) A.val B.val) v.val
  map_smul' c A := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    exact asOperator_smul_apply c A.val v.val

/-- The physical local commutant restricted to the actual Hilbert sector. -/
def jointBlockSpace {n : ℕ} (a b : Bit) (S : Set (Fin n)) :
    Submodule ℂ (Module.End ℂ (jointSector n a b)) :=
  ((localSpace S).comap (globalCommutingSpace n).subtype).map (jointRestrictionLinear a b)

theorem jointBlockSpace_mono {n : ℕ} (a b : Bit) {S T : Set (Fin n)} (hST : S ⊆ T) :
    jointBlockSpace a b S ≤ jointBlockSpace a b T :=
  Submodule.map_mono (Submodule.comap_mono (localSpace_mono hST))

/-- Two lifts on supports whose union has a spectator agree. This makes
restriction commute with the indicated physical block intersections. -/
theorem jointBlockSpace_iInter {n : ℕ} (hn : Even n) (a b : Bit)
    {ι : Type*} [Nonempty ι] (S : ι → Set (Fin n))
    (hproper : ∀ i j, ∃ w, w ∉ S i ∪ S j) :
    jointBlockSpace a b (⋂ i, S i) = ⨅ i, jointBlockSpace a b (S i) := by
  classical
  apply le_antisymm
  · apply le_iInf
    intro i
    exact jointBlockSpace_mono a b (Set.iInter_subset S i)
  · intro M hM
    rw [Submodule.mem_iInf] at hM
    let i₀ : ι := Classical.choice inferInstance
    obtain ⟨A,hA,hAM⟩ := hM i₀
    refine ⟨A,?_,hAM⟩
    change A.val ∈ localSpace (⋂ i, S i)
    rw [localSpace_iInter,Submodule.mem_iInf]
    intro j
    obtain ⟨B,hB,hBM⟩ := hM j
    obtain ⟨w,hw⟩ := hproper i₀ j
    have he := jointRestriction_injective_on_localSpace hn hw a b
      (localSpace_mono Set.subset_union_left hA) (localSpace_mono Set.subset_union_right hB)
      A.property B.property (hAM.trans hBM.symm)
    change A.val = B.val at he
    rw [he]
    exact hB

private theorem nonempty_blocksAbove {n k : ℕ} (L : Finset (Fin n))
    (hL : L.card ≤ k) (hk : k ≤ n) : Nonempty (BlocksAbove L k) := by
  obtain ⟨J,hLJ,_,hcard⟩ := Finset.exists_subsuperset_card_eq
    (Finset.subset_univ L) hL (by simpa using hk)
  exact ⟨⟨J,hLJ,hcard⟩⟩

private theorem blocksAbove_union_proper {k : ℕ} (L : Finset (Fin (k+k)))
    (hL : L.Nonempty) (J J' : BlocksAbove L k) :
    ∃ i : Fin (k+k), i ∉ (J.val : Set (Fin (k+k))) ∪ (J'.val : Set (Fin (k+k))) := by
  have hinter : 0 < (J.val ∩ J'.val).card := by
    obtain ⟨i,hi⟩ := hL
    exact Finset.card_pos.mpr ⟨i,Finset.mem_inter.mpr ⟨J.property.1 hi,J'.property.1 hi⟩⟩
  have huh := Finset.card_union_add_card_inter J.val J'.val
  rw [J.property.2,J'.property.2] at huh
  have hu : (J.val ∪ J'.val).card < (Finset.univ : Finset (Fin (k+k))).card := by
    simp only [Finset.card_univ,Fintype.card_fin]
    omega
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_notMem_of_card_lt_card hu
  exact ⟨i,by simpa using hi⟩

/-- The actual sector block for a nonempty L is the intersection over
all k-wire blocks containing L at width 2k. -/
theorem jointBlockSpace_eq_iInf_blocksAbove {k : ℕ} (a b : Bit) (L : Finset (Fin (k+k)))
    (hL : L.Nonempty) (hcard : L.card ≤ k) :
    jointBlockSpace a b (L : Set (Fin (k+k))) =
      ⨅ J : BlocksAbove L k, jointBlockSpace a b (J.val : Set (Fin (k+k))) := by
  have hk : 0 < k := (Finset.card_pos.mpr hL).trans_le hcard
  let _ : Nonempty (BlocksAbove L k) := nonempty_blocksAbove L hcard (by omega)
  rw [← intersection_blocksAbove L hcard (by omega)]
  exact jointBlockSpace_iInter ⟨k,rfl⟩ a b _ (blocksAbove_union_proper L hL)

/-- Coordinate large blocks give coordinate small blocks in the same
fixed Pauli-ray basis of the actual joint sector. -/
theorem jointBlockSpace_coordinate_of_blocks {k : ℕ} (a b : Bit) {ι : Type*}
    (basis : Module.Basis ι ℂ (Module.End ℂ (jointSector (k+k) a b)))
    (L : Finset (Fin (k+k))) (hL : L.Nonempty) (hcard : L.card ≤ k)
    (hblocks : ∀ J : BlocksAbove L k,
      IsCoordinate basis (jointBlockSpace a b (J.val : Set (Fin (k+k))))) :
    IsCoordinate basis (jointBlockSpace a b (L : Set (Fin (k+k)))) := by
  rw [jointBlockSpace_eq_iInf_blocksAbove a b L hL hcard]
  exact isCoordinate_iInf basis _ hblocks

end
end AdditiveDichotomyRebuild.NativePhysicalV4Sector
