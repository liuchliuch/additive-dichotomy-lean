import AdditiveDichotomyRebuild.NativePhysicalV4UnitaryLabelRadical
import AdditiveDichotomyRebuild.NativeParityPrimeCoreActual
import AdditiveDichotomyRebuild.NativePauliTransitiveCoreWireEmbedding

/-! The literal permutations of the odd physical block inject into the
canonical binary Pauli action by the existing ordinary-image theorem. -/
namespace AdditiveDichotomyRebuild.NativePhysicalV4Sector

open GateSemantics ProjectiveTower NativeParityTranspositionTrace
open NativeParitySectorWireAction NativePauliEvenToUnary NativeParityPrimeCore
open NativeBinaryGLCocycle NativeParityOrthogonalGraph NativeParitySubdirect
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective
open NativePauliNormalizerTrace NativePauliTransitiveCore

noncomputable section
set_option maxHeartbeats 1250000
set_option backward.isDefEq.respectTransparency false

/-- The actual wire permutations are faithful on the canonical odd
logical Pauli labels. The proof compares the two actions on the same
represented projective Pauli basis. -/
theorem oddLogical_wire_permutation_embedding {d : ℕ} (hd : 4 ≤ d)
    (G : GateLibrary) (hG : libraryCommutesWithGlobals G)
    (s : System (Label d) (parityLabels (d+1) 0)) :
    let u := parityWidthRepresentation G (d+1) 0 (widthGroup_preserves_evenParity G hG (d+1))
    ∀ (hn : ∀ g, project (u g) ∈ Subgroup.normalizer ((labelProjective s).range : Set _)),
      ∃ w : Equiv.Perm (Fin (d+1)) →* canonicalLabelQuotient s u hn, Function.Injective w := by
  intro u hn
  let hP := widthGroup_preserves_evenParity G hG (d+1)
  let σ := paritySectorUnitary G (d+1) 0 hP
  let L := σ.range
  let hN := paritySectorUnitary_range_normalizes G hP s hn
  let hWire := fun t => parityWirePermutation_mem_sectorUnitary_range (e := (0 : Bit)) G hP t
  let : Fact (∀ p : Label d, p*p = 1) :=
    ⟨fun p => congrArg Multiplicative.ofAdd
      (CFSG.GroupTheory.GLnTwoSplitting.two_add_self p.toAdd)⟩
  let W := (physicalPermutationHom (d+1)).codRestrict (widthGroup G (d+1))
    (physicalPermutation_mem_widthGroup G)
  let w := (canonicalLabelProjection s u hn).comp W
  let W' := wirePauliAction s L hN hWire
  have hW' : Function.Injective W' := wirePauliAction_injective s L hN hWire hd
  have hwval (t : Equiv.Perm (Fin (d+1))) :
      σ.rangeRestrict (W t) = ⟨parityWirePermutation 0 t, hWire t⟩ := by
    apply Subtype.ext
    apply Subtype.ext
    exact (parityWirePermutation_val 0 t).symm
  have hCompare (g : widthGroup G (d+1)) :
      pauliAction s L hN (σ.rangeRestrict g) = labelAut (canonicalLabelAction s u hn g) := by
    have hU : Unitary.toUnits (σ.rangeRestrict g).val = u g :=
      paritySectorUnitary_toUnits G hP g
    have hOld : RealizesAction s (Unitary.toUnits (σ.rangeRestrict g).val)
        (pauliAction s L hN (σ.rangeRestrict g)) := by
      rw [pauliAction_apply]
      exact labelActionOfNormalizer_realizes s _ _
    have hOld' : RealizesAction s (u g) (pauliAction s L hN (σ.rangeRestrict g)) := hU ▸ hOld
    apply MulEquiv.ext
    intro p
    apply projective_representatives_injective s
    exact (hOld' p).symm.trans (canonicalLabelProjection_realizes s u hn g p)
  refine ⟨w,?_⟩
  intro a b he
  apply hW'
  apply Subtype.ext
  change linearPauliAction s L hN ⟨parityWirePermutation 0 a,hWire a⟩ =
    linearPauliAction s L hN ⟨parityWirePermutation 0 b,hWire b⟩
  rw [← hwval a,← hwval b]
  change labelLinearAction (pauliAction s L hN (σ.rangeRestrict (W a))) =
    labelLinearAction (pauliAction s L hN (σ.rangeRestrict (W b)))
  rw [hCompare,hCompare]
  exact congrArg (fun x : HyperbolicLinear d => labelLinearAction (labelAut x))
    (congrArg Subtype.val he)

end
end AdditiveDichotomyRebuild.NativePhysicalV4Sector
