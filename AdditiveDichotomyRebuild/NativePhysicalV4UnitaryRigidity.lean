import AdditiveDichotomyRebuild.NativePhysicalV4UnitaryCatalogueReduction

/-! The unitary fourth-moment case for Klein four symmetry.
The Clifford criterion uses the finite simple group catalogue. It assumes
that the logical space of the odd block and the joint sector at twice its
width both have fourth moment two and neither has an almost simple image. -/
namespace AdditiveDichotomyRebuild.NativePhysicalV4Sector

open GateSemantics ProjectiveTower NativePauliEvenToUnary NativeParityTranspositionTrace
open NativeParitySectorWireAction
open NativeParityOrthogonalGraph NativeParitySubdirect NativeBinaryGLCocycle
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective
open NativeExtraspecialPauliFrameBilinear NativeParitySymplecticRefinements
open NativeMultiplicityMoments NativeDihedralSocleExtraction CFSG.Blueprint
open NativeFiniteFourthMomentAlmostSimple (sporadicProjectiveOrderBound titsProjectiveOrderBound)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

/-- Once the actual unitary moment-two alternatives exclude almost
simplicity on the original odd and doubled joint carriers, the literal
Pauli systems and the classified small block core give Clifford gates. -/
theorem library_clifford_of_v4_unitary_moments_of_no_almostSimple
    {d : ℕ} (hd : 994 < d) (hpow : ∃ a : ℕ, d = 2^a) (hk : Odd (d+1))
    (hSporadic : sporadicProjectiveOrderBound < d) (hTits : titsProjectiveOrderBound < d)
    (catalogue : ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S], Catalog S)
    (G : GateLibrary) (hG : libraryCommutesWithGlobals G)
    (hWidth : ∀ g, G.arity g+2 ≤ (d+1)+(d+1))
    [Fintype (widthGroup G (d+1))] [Fintype (widthGroup G ((d+1)+(d+1)))]
    {a b : Bit} {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (B : OrthonormalBasis ι ℂ (jointSector ((d+1)+(d+1)) a b))
    (hM : FiniteMoment.fourthMoment (fun g => (oddLogicalUnitary G hG (d+1) g).val) = 2)
    (hJ : FiniteMoment.fourthMoment (fun g => (jointSectorUnitary G hG B g).val) = 2)
    (hNoBlock : ¬ Nonempty (AlmostSimpleMomentImage (oddLogicalUnitary G hG (d+1)).range.subtype))
    (hNoJoint : ¬ Nonempty (AlmostSimpleMomentImage (jointSectorUnitary G hG B).range.subtype)) :
    SatisfiesCliffordCondition G := by
  let O := oddLogicalUnitary G hG (d+1)
  let J := jointSectorUnitary G hG B
  let : Nonempty (parityLabels (d+1) 0) := parityLabels_nonempty
  have hOdim : 2 ≤ Fintype.card (parityLabels (d+1) 0) := by
    rw [card_parityLabels]
    exact (by decide : 2 ≤ (2:ℕ)^3).trans
      (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 3 ≤ d by omega))
  have hJdim : 2 ≤ Fintype.card ι := by
    rw [Fintype.card_congr (jointDoubledSectorEquivBits B),show Fintype.card (Bits (2*d)) = 2^(2*d)
      by simp [Bits,Bit]]
    exact (by decide : 2 ≤ (2:ℕ)^3).trans
      (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 3 ≤ 2*d by omega))
  have hO := (dyadic_moment_two_literal_paulis_or_almostSimple O (parityLabelsEquivBits d 0)
    hOdim hM).resolve_right hNoBlock
  have hJ' := (dyadic_moment_two_literal_paulis_or_almostSimple J (jointDoubledSectorEquivBits B)
    hJdim hJ).resolve_right hNoJoint
  rw [show matrixUnits O = parityWidthRepresentation G (d+1) 0
    (widthGroup_preserves_evenParity G hG (d+1)) from oddLogicalUnitary_matrixUnits G hG (d+1)] at hO
  rw [show matrixUnits J = jointWidthRepresentation G hG B.toBasis
    from jointSectorUnitary_matrixUnits G hG B] at hJ'
  obtain ⟨t,ht,hnt,hPair⟩ := hO
  obtain ⟨s,hs,hns,_⟩ := hJ'
  exact library_clifford_of_dyadic_v4_unitary_catalogue hd hpow hk hSporadic hTits catalogue
    G hG hWidth B.toBasis s t ht hnt hs hns hPair hM

end
end AdditiveDichotomyRebuild.NativePhysicalV4Sector
