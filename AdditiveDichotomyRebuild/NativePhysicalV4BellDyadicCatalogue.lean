import AdditiveDichotomyRebuild.NativePhysicalV4OrthogonalActualCore
import AdditiveDichotomyRebuild.NativePauliRankThreeCoreDyadicCatalogue

/-! The actual split dyadic Pauli classifier feeds the original paired
Bell branch at the two physical widths. -/
namespace AdditiveDichotomyRebuild.NativePhysicalV4Sector

open GateSemantics ProjectiveTower NativeParityTranspositionTrace NativePauliEvenToUnary
open NativeBinaryGLCocycle NativeParityOrthogonalGraph NativeParitySubdirect NativePauliRankThreeCore
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective
open NativeCentralFittingResidualSocle NativeSocleSimpleFactorsProduct
open CFSG.Blueprint CFSG.ComponentClassification.OuterAutomorphisms CFSG.Timmesfeld
open NativeFiniteFourthMomentAlmostSimple (sporadicProjectiveOrderBound titsProjectiveOrderBound)

noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- The paired Bell source uses its actual Pauli quotient and the
catalogue on the selected normal core. -/
theorem library_clifford_of_v4_bell_dyadic_catalogue
    {K : Type} [Field K] [Fintype K] [DecidableEq K] [CharP K 2] (hK : Fintype.card K = 4)
    (classify : ∀ (N : Type) [Group N] [Finite N] [IsSimpleGroup N], Catalog N)
    (G : GateLibrary) (hG : libraryCommutesWithGlobals G)
    {k j : ℕ} (hPow : k+1=2^(j+1)) (hd : 994 < k+1)
    (hBound : max sporadicProjectiveOrderBound titsProjectiveOrderBound < k+1)
    (hk : Odd (k+1+1))
    (hWidth : ∀ g, G.arity g + 2 ≤ (k+1+1)+(k+1+1))
    [Fintype (widthGroup G (k+1+1))]
    {a b : Bit} {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (B : Module.Basis ι ℂ (jointSector ((k+1+1)+(k+1+1)) a b))
    (s : System (Label (2*(k+1))) ι) (t : System (Label (k+1)) (parityLabels (k+1+1) 0)) :
    let u := parityWidthRepresentation G (k+1+1) 0 (widthGroup_preserves_evenParity G hG (k+1+1))
    let v := jointWidthRepresentation G hG B
    ∀ (_ht : ∀ p, labelProjective t p ∈ sectorImage u)
      (hnt : ∀ g, project (u g) ∈ Subgroup.normalizer ((labelProjective t).range : Set _))
      (_hs : ∀ p, labelProjective s p ∈ sectorImage v)
      (_hns : ∀ g, project (v g) ∈ Subgroup.normalizer ((labelProjective s).range : Set _))
      (F : SourceFormNormalization.SourceData (widthGroup G (k+1+1)) (parityLabels (k+1+1) 0)),
      F.representation = u → FiniteMoment.IsSymmetricForm F.form →
      FiniteMoment.IsNondegenerateForm F.form →
      FiniteMoment.fourthMoment (fun g => (oddLogicalUnitary G hG (k+1+1) g).val) = 3 →
      SatisfiesCliffordCondition G := by
  intro u v ht hnt hs hns F hF hSym hnd hM
  apply library_clifford_of_v4_orthogonal_rank_three_alternatives hK G hG (by omega : 16 ≤ k+1)
    ⟨j+1,hPow⟩ hk hWidth B s t ht hnt hs hns F hF hSym hnd hM
  intro A hA hO hT
  exact canonical_split_dyadic_alternatives_of_simple_group_catalogue hK classify G hPow hd hBound
    (widthGroup_preserves_evenParity G hG (k+1+1)) A hA t hnt hO hT

end
end AdditiveDichotomyRebuild.NativePhysicalV4Sector
