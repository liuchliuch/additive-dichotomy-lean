import AdditiveDichotomyRebuild.NativePhysicalV4JointMoments
import AdditiveDichotomyRebuild.NativePhysicalV4PairIntrinsic
import AdditiveDichotomyRebuild.NativePauliRankThreeCoreActualReflection
import AdditiveDichotomyRebuild.NativeTetrahedralPairRigidity

/-! Actual wire transpositions have exact traces on joint V4 sectors
and displacement rank two on the odd parity block. -/
namespace AdditiveDichotomyRebuild.NativePhysicalV4Sector

open GateSemantics ProjectiveTower NativeParityTranspositionTrace NativePauliEvenToUnary
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective
open NativeParitySubdirect NativePauliRankThreeCore NativeFlowPlacementFamily
open NativeBinaryGLCocycle NativeParityOrthogonalGraph NativeParitySectorWireAction
open NativeFiniteTowerCliffordAssemblyLocalAlgebras
open NativeTetrahedral (pairSwapMatrix trace_pairSwapMatrix place_physicalPermutation)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

private def swapPlacement {n : ℕ} (i j : Fin n) (hij : i ≠ j) : Placement 2 n :=
  ⟨![i,j], by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all⟩

private theorem swapPlacement_matrix {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    place (swapPlacement i j hij) pairSwapMatrix = physicalPermutation (Equiv.swap i j) := by
  let p := swapPlacement i j hij
  change place p pairSwapMatrix = _
  rw [pairSwapMatrix,place_physicalPermutation]
  congr 1
  apply Equiv.ext
  intro z
  by_cases hz : z ∈ Set.range p
  · obtain ⟨w,rfl⟩ := hz
    rw [Equiv.Perm.viaFintypeEmbedding_apply_image]
    fin_cases w
    · exact (congrArg p (Equiv.swap_apply_left (0 : Fin 2) 1)).trans
        (Equiv.swap_apply_left i j).symm
    · exact (congrArg p (Equiv.swap_apply_right (0 : Fin 2) 1)).trans
        (Equiv.swap_apply_right i j).symm
  · have hi : z ≠ i := fun h => hz ⟨0,h.symm⟩
    have hj : z ≠ j := fun h => hz ⟨1,h.symm⟩
    rw [Equiv.Perm.viaFintypeEmbedding_apply_notMem_range _ _ hz,
      Equiv.swap_apply_of_ne_of_ne hi hj]

/-- The trace of an actual wire transposition on either joint eigensign
carrier equals half of that carrier's dimension. -/
theorem joint_wire_swap_trace {n : ℕ} (hn : Even n) (a b : Bit)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Module.Basis ι ℂ (jointSector n a b)) (G : GateLibrary)
    (hG : libraryCommutesWithGlobals G)
    (i j c : Fin n) (hij : i ≠ j) (hic : i ≠ c) (hjc : j ≠ c) (hwidth : 3 ≤ n) :
    Matrix.trace (jointWidthRepresentation G hG B
      ⟨physicalPermutationHom n (Equiv.swap i j), physicalPermutation_mem_widthGroup G _⟩).val =
        (2 : ℂ)^(n-3) := by
  let p := swapPlacement i j hij
  let A := physicalPermutation (Equiv.swap i j)
  have hA : CommutesWithGlobals A := physicalPermutation_commutesWithGlobals _
  have hc : c ∉ Set.range p := by
    rintro ⟨w,hw⟩
    fin_cases w
    · exact hic hw
    · exact hjc hw
  have hlocal : A ∈ localSpace (Set.range p) := by
    change physicalPermutation (Equiv.swap i j) ∈ localSpace (Set.range p)
    rw [← swapPlacement_matrix i j hij,localSpace_range_placement]
    exact ⟨pairSwapMatrix,rfl⟩
  change Matrix.trace (LinearMap.toMatrix B B (jointRestriction a b A hA)) = _
  rw [← LinearMap.trace_eq_matrix_trace ℂ B,
    ← trace_jointCompressed_eq_trace_jointRestriction hn a b hA,
    trace_jointCompressed_localSpace hc a b hlocal]
  change (1/4 : ℂ) * Matrix.trace (physicalPermutation (Equiv.swap i j)) = _
  rw [← swapPlacement_matrix i j hij,trace_place,trace_pairSwapMatrix,
    show n-2 = n-3+1 by omega,pow_succ]
  ring

/-- A physical transposition on the actual one-block parity carrier has
rank-two displacement in every normal Pauli system there. -/
theorem oddLogical_wire_swap_label_rank {d : ℕ}
    (G : GateLibrary) (hG : libraryCommutesWithGlobals G)
    (s : System (Label d) (parityLabels (d+1) 0))
    (hn : ∀ g, project
      (parityWidthRepresentation G (d+1) 0 (widthGroup_preserves_evenParity G hG (d+1)) g) ∈
        Subgroup.normalizer ((labelProjective s).range : Set _))
    (i j c : Fin (d+1)) (hij : i ≠ j) (hic : i ≠ c) (hjc : j ≠ c) (hd : 2 ≤ d) :
    Module.finrank (ZMod 2) ((canonicalLabelAction s
      (parityWidthRepresentation G (d+1) 0 (widthGroup_preserves_evenParity G hG (d+1))) hn
      ⟨physicalPermutationHom (d+1) (Equiv.swap i j), physicalPermutation_mem_widthGroup G _⟩
        ).toLinearMap - LinearMap.id).range = 2 := by
  let u := parityWidthRepresentation G (d+1) 0 (widthGroup_preserves_evenParity G hG (d+1))
  let w : widthGroup G (d+1) :=
    ⟨physicalPermutationHom (d+1) (Equiv.swap i j),physicalPermutation_mem_widthGroup G _⟩
  have hU : FiniteFormExtension.IsUnitaryMatrix (u w : Mat (parityLabels (d+1) 0)) := by
    dsimp only [u]
    rw [← oddLogicalUnitary_matrixUnits G hG (d+1)]
    exact (oddLogicalUnitary G hG (d+1) w).property
  apply canonicalLabelAction_displacement_rank_of_trace s u hn w hU (by omega)
  change ‖Matrix.trace (tensorZParityRestriction 0
    (physicalPermutation (Equiv.swap i j)))‖^2 = _
  rw [norm_trace_transposition_parity_sq 0 i j c hij hic hjc]
  congr 1
  omega

end
end AdditiveDichotomyRebuild.NativePhysicalV4Sector
