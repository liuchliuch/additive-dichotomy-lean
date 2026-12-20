import AdditiveDichotomyRebuild.NativeFiniteTowerCliffordAssemblyLibrary
import AdditiveDichotomyRebuild.NativeDyadicActualMomentAlternatives
import AdditiveDichotomyRebuild.NativePauliTwoBlockNativeInclusion

/-! Recover the original Clifford frame from the actual block Pauli
inclusion in the full-width system. This presentation works for the
ordinary or form-normalized width image. -/
namespace AdditiveDichotomyRebuild.NativeTrivialUnaryPauliFrame

open GateSemantics ProjectiveTower PauliSamplingCoordinates
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective
open NativeFiniteTowerCliffordAssemblyNormalizer NativeFiniteTowerCliffordAssemblyLibrary
open NativeFiniteTowerCliffordAssemblyPauliInclusion NativeFiniteTowerCliffordAssemblyLocalAlgebras
open NativeParityOrthogonalGraph NativeParitySubdirect
open NativeBellCharacterBridge NativeMultiplicityMoments

noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- The actual full-width Pauli system and physical block inclusions
supply the common unary frame on the original gate library. -/
theorem library_clifford_of_actual_full_width_pauli_inclusion
    (G : GateLibrary) {n k : ℕ} (hk0 : 0 < k) (hkn : k < n)
    (hwidth : ∀ g, G.arity g ≤ n)
    (S : System (NativeParityOrthogonalGraph.Label n) (Bits n))
    (T : (J : {J : Finset (Fin n) // J.card = k}) →
      System (NativeParityOrthogonalGraph.Label J.val.card) (Bits J.val.card))
    (hnormal : ∀ g : widthGroup G n, project (g.val : (QubitMatrix n)ˣ) ∈
      Subgroup.normalizer (projectivePauli S : Set _))
    (hinclusion : ∀ J q, project (placedUnit (supportPlacement J.val) ((T J).representative q)) ∈
      projectivePauli S) :
    SatisfiesCliffordCondition G := by
  have helem (p : NativeParityOrthogonalGraph.Label n) : p * p = 1 := by
    apply congrArg Multiplicative.ofAdd
    exact CFSG.GroupTheory.GLnTwoSplitting.two_add_self p.toAdd
  have hperm (p : Equiv.Perm (Fin n)) : project (physicalPermutationHom n p) ∈
      Subgroup.normalizer (projectivePauli S : Set _) :=
    hnormal ⟨physicalPermutationHom n p, physicalPermutation_mem_widthGroup G p⟩
  obtain ⟨V, _, hV⟩ := common_clifford_frame_of_block_inclusion S helem
    (fun J => NativeParityOrthogonalGraph.Label J.val.card) T hinclusion hk0 hkn hperm
  refine ⟨V, library_clifford_in_of_native_placements G V hwidth ?_⟩
  intro a
  let g : widthGroup G n := ⟨nativeGateUnit a, nativeGateUnit_mem_widthGroup a⟩
  let U := widthUnitaryRepresentation G n g
  have hU : Unitary.toUnits U = g.val := Units.ext rfl
  exact hV U (by rw [hU]; exact hnormal g)

end
end AdditiveDichotomyRebuild.NativeTrivialUnaryPauliFrame
