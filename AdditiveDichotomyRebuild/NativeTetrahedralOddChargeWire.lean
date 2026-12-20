import AdditiveDichotomyRebuild.NativeTetrahedralOddChargeRepresentation
import AdditiveDichotomyRebuild.NativeTetrahedralPermutationProjection
import AdditiveDichotomyRebuild.NativePhysicalWireAlternatingFaithful
import AdditiveDichotomyRebuild.NativeFiniteLocalMomentWireAlternating

/-! The original physical alternating wire group acts faithfully in
the projective image of every sufficiently large odd tetrahedral charge. -/
namespace AdditiveDichotomyRebuild.NativeTetrahedral

open GateSemantics ProjectiveTower Matrix NativeTetrahedral.BlockAlignment
open NativeExtraspecialOperatorBasis NativeClassTwoOperatorSystemRepresentatives
open NativeParityOrthogonalGraph NativeFiniteLocalMomentDegreesWithPairing
open NativePhysicalWireAlternatingFaithful

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

theorem bigWireAlternating_oddLogicalCharge
    (G : GateLibrary) {n : ℕ} (hn : Odd n) (h₅ : 5≤n) (hcut : wireAlternatingCutoff≤n)
    (hG : ∀ g, Fixed (G.matrix g)) (ζ : ℂ)
    (hd : n+1 < Module.finrank ℂ (oddLogicalChargeSpace hn ζ)) :
    BigWireAlternating (sectorImage (matrixUnitHom (oddLogicalActualChargeUnitary G hn hG ζ))) := by
  let ι := Fin (Module.finrank ℂ (oddLogicalChargeSpace hn ζ))
  letI : Nonempty ι := ⟨⟨0,by omega⟩⟩
  let A := oddLogicalActualChargeUnitary G hn hG ζ
  let ρ := matrixUnitHom A
  let B := oddLogicalChargeBasis hn ζ
  let M := oddLogicalChargeInclusion B
  let J : (ι→ℂ)→ₗ[ℂ](Bits n→ℂ) := Matrix.toLin' M
  let W := physicalWidthPermutation G n
  have hJ : Function.Injective J := by
    intro x y h
    change M *ᵥ x=M *ᵥ y at h
    have h' := congrArg (fun v => M.conjTranspose *ᵥ v) h
    rwa [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,oddLogicalChargeInclusion_isometry B,
      Matrix.one_mulVec,Matrix.one_mulVec] at h'
  have hEquiv (p : Equiv.Perm (Fin n)) (x : ι→ℂ) :
      J ((ρ (W p)).val *ᵥ x)=applyMatrix (physicalPermutation p) (J x) := by
    change M *ᵥ ((A (W p)).val *ᵥ x)=(physicalPermutation p) *ᵥ (M *ᵥ x)
    rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec]
    apply congrArg (fun C : Matrix (Bits n) ι ℂ => C *ᵥ x)
    exact (oddLogicalChargeInclusion_intertwines G hn hG B (W p)).symm
  have hcard : n+1<Fintype.card ι := by simpa only [ι,Fintype.card_fin] using hd
  have hInjective := projective_physical_alternating_injective h₅ ρ W J hJ hEquiv hcard
  let f : alternatingGroup (Fin n) →* sectorImage ρ :=
    (sectorProjection ρ).comp (W.comp (alternatingGroup (Fin n)).subtype)
  apply bigWireAlternating_of_injective_wire hcut f
  intro x y h
  exact hInjective (congrArg Subtype.val h)

end
end AdditiveDichotomyRebuild.NativeTetrahedral

