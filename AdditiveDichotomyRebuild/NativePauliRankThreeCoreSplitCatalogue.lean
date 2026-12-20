import AdditiveDichotomyRebuild.NativePauliRankThreeCoreCanonicalSimple
import AdditiveDichotomyRebuild.NativePauliRankThreeCoreCatalogue
import AdditiveDichotomyRebuild.NativePauliRankThreeCorePrimeSplitFaithful

/-! The split prime-width physical quotient contains its literal
orthogonal core given the simple-group catalogue. -/
namespace AdditiveDichotomyRebuild.NativePauliRankThreeCore

open GateSemantics ProjectiveTower NativePauliEvenToUnary
open NativeParitySectorWireAction NativeParityTranspositionTrace NativeParitySubdirect
open NativeBinaryGLCocycle NativeParityOrthogonalGraph
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective
open NativePauliNormalizerTrace
open CFSG.Blueprint CFSG.ClassicalGroups.Orthogonal CFSG.HardMathSupport.Timmesfeld.OrthogonalGeneration
open NativeFiniteFourthMomentAlmostSimple (sporadicProjectiveOrderBound titsProjectiveOrderBound)

noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- The split prime-width conclusion follows from the simple-group
catalogue on the actual simple minimal normal subgroup. -/
theorem canonical_physical_rank_three_split_omega_of_group_catalogue
    (classify : ∀ (N : Type) [Group N] [Finite N] [IsSimpleGroup N], Catalog N)
    (G : GateLibrary) {k : ℕ} (hp : (k+1).Prime) {e : Bit}
    [Fintype (widthGroup G (k+2))]
    (hodd : 994 < k+1)
    (hlarge : max sporadicProjectiveOrderBound titsProjectiveOrderBound < k+1)
    (hP : ∀ g : widthGroup G (k+2), PreservesPhysicalParity (g.val.val : QubitMatrix (k+2)))
    (A : QuadraticForm (ZMod 2) (HyperbolicSpace (k+1))) (hA : IsStdSpace true A (k+1))
    (s : System (Label (k+1)) (parityLabels (k+2) e))
    (hn : ∀ g, project (parityWidthRepresentation G (k+2) e hP g) ∈
      Subgroup.normalizer ((labelProjective s).range : Set _))
    (hO : canonicalLabelQuotient s (parityWidthRepresentation G (k+2) e hP) hn ≤
      TauCeti.QuadraticMap.orthogonalGroup A)
    (hm : FiniteMoment.fourthMoment (FiniteMomentCommutant.matrixValue
      (parityWidthRepresentation G (k+2) e hP)) = 3) :
    elementaryGroup A ≤ canonicalLabelQuotient s (parityWidthRepresentation G (k+2) e hP) hn := by
  let u := parityWidthRepresentation G (k+2) e hP
  let Q := canonicalLabelQuotient s u hn
  let : Finite Q := Finite.of_surjective (canonicalLabelProjection s u hn)
    (canonicalLabelProjection_surjective s u hn)
  obtain ⟨N,hN,hSimple,hNC,hI⟩ :=
    canonical_rank_three_actual_simple_normal_irreducible G hp (by omega) hP A hA s hn hO hm
  let : N.Normal := hN.1
  let : IsSimpleGroup N := hSimple
  have hker := canonical_conjugation_kernel_card_dvd_three (by omega) G hP s hn N hI
  have hfaith := split_odd_rank_conjugation_faithful_of_kernel_card_dvd_three
    (by omega : 2 ≤ k+1) (hp.odd_of_ne_two (by omega)) A hA Q hO N hker
  have h := canonical_physical_rank_three_omega_or_unitary_of_catalogue
    G hp hodd hlarge hP A hA s hn hO hm N hNC hfaith (classify N)
  exact h.resolve_right (fun h => Bool.noConfusion h.1)

end
end AdditiveDichotomyRebuild.NativePauliRankThreeCore
