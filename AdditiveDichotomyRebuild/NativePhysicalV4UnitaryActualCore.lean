import AdditiveDichotomyRebuild.NativePhysicalV4OrthogonalActualCore
import AdditiveDichotomyRebuild.NativeParityLabelMomentTwo

/-! The symplectic model of an actual unitary moment image gives the
two-block native Clifford conclusion at the original V4 widths. -/
namespace AdditiveDichotomyRebuild.NativePhysicalV4Sector

open GateSemantics ProjectiveTower NativeParityTranspositionTrace NativeParitySectorWireAction
open NativeBinaryGLCocycle NativeParityOrthogonalGraph NativeParitySubdirect
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective
open NativePauliTwoBlockCoreInclusion NativePauliTwoBlockModuleBounds Representation
open CFSG.Open (StatedSp)

noncomputable section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

/-- From the symplectic model of an actual normal subgroup at dyadic
logical rank, recover the binary degree and feed it to the physical
placement argument. The irreducibility hypothesis is derived from the
actual odd block action's unitary moment. -/
theorem library_clifford_of_v4_unitary_symplectic_core
    {K : Type} [Field K] [Finite K] [CharP K 2]
    {r f d : ℕ} (hK : Nat.card K = 2^f) (hd : 4 ≤ d) (hD : d = r*f)
    (G : GateLibrary) (hG : libraryCommutesWithGlobals G) (hk : Odd (d+1))
    (hWidth : ∀ g, G.arity g + 2 ≤ (d+1)+(d+1))
    [Fintype (widthGroup G (d+1))]
    {a b : Bit} {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (B : Module.Basis ι ℂ (jointSector ((d+1)+(d+1)) a b))
    (s : System (Label (2*d)) ι) (t : System (Label d) (parityLabels (d+1) 0)) :
    let u := NativePauliEvenToUnary.parityWidthRepresentation G (d+1) 0
      (widthGroup_preserves_evenParity G hG (d+1))
    let v := jointWidthRepresentation G hG B
    ∀ (_ht : ∀ p, labelProjective t p ∈ sectorImage u)
      (hnt : ∀ g, project (u g) ∈ Subgroup.normalizer ((labelProjective t).range : Set _))
      (_hs : ∀ p, labelProjective s p ∈ sectorImage v)
      (_hns : ∀ g, project (v g) ∈ Subgroup.normalizer ((labelProjective s).range : Set _)),
      FiniteMoment.fourthMoment (fun g => (oddLogicalUnitary G hG (d+1) g).val) = 2 →
      ∀ (S : Subgroup (canonicalLabelQuotient t u hnt)) [S.Normal],
        (S ≃* StatedSp r K) → SatisfiesCliffordCondition G := by
  dsimp only
  intro ht hnt hs hns hM S _ e
  let u := NativePauliEvenToUnary.parityWidthRepresentation G (d+1) 0
    (widthGroup_preserves_evenParity G hG (d+1))
  let Q := canonicalLabelQuotient t u hnt
  have hu : NativeMultiplicityMoments.matrixUnits (oddLogicalUnitary G hG (d+1)) = u :=
    oddLogicalUnitary_matrixUnits G hG (d+1)
  have hU (g : widthGroup G (d+1)) : FiniteFormExtension.IsUnitaryMatrix
      (u g : Mat (parityLabels (d+1) 0)) := by
    rw [← hu]
    exact (oddLogicalUnitary G hG (d+1) g).property
  have hM' : FiniteMoment.fourthMoment (FiniteMomentCommutant.matrixValue u) = 2 := by
    rw [← hu]
    exact hM
  have hI := canonicalLabel_irr_of_moment_two (by omega : 0 < d) t u hnt hU hM'
  have hr : 4 ≤ r*f := hD ▸ hd
  let : IsSimpleGroup S :=
    e.isSimpleGroup_congr.mpr (NativeCFSGSymplecticModularDegrees.statedSp_isSimple hK hr)
  let : Finite Q := Finite.of_surjective (canonicalLabelProjection t u hnt)
    (canonicalLabelProjection_surjective t u hnt)
  let : Finite S := Finite.of_injective S.subtype Subtype.val_injective
  have hCenter : Subgroup.center S = ⊥ := by
    rw [← Subgroup.map_center_eq e.symm, NativeCFSGSymplecticModularDegrees.statedSp_center_eq_bot,
      Subgroup.map_bot]
  have hm : 2*d = 2*r*f := by rw [hD,mul_assoc]
  have hDegree : CoreDegreeBounds S (2*d) :=
    Eq.mpr (congrArg (CoreDegreeBounds S) hm)
      (coreDegreeBounds_of_mulEquiv e (symplectic_core_degrees hK hr))
  exact library_clifford_of_actual_v4_normalCore G hG (by omega) hk hWidth B s t
    ht hnt hs hns hI S hCenter hDegree

end
end AdditiveDichotomyRebuild.NativePhysicalV4Sector
