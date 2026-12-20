import AdditiveDichotomyRebuild.NativePauliRankThreeCoreCanonicalSimple
import AdditiveDichotomyRebuild.NativePauliRankThreeCoreCatalogue
import AdditiveDichotomyRebuild.NativePauliRankThreeCorePrimeSplitFaithful
import AdditiveDichotomyRebuild.NativePauliRankThreeCoreScalarActual

/-! The actual prime-width moment-three quotient has one of the two
literal cores in either sign, using the catalogue in the faithful case. -/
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
set_option maxHeartbeats 1800000

/-- A nonfaithful action on an irreducible normal core of the original
prime-width Pauli quotient supplies the minus-sign unitary alternative. -/
theorem canonical_physical_rank_three_unitary_of_nonfaithful_conjugation
    (G : GateLibrary) {k : ℕ} (hp : (k+1).Prime) {ε : Bool} {e : Bit}
    [Fintype (widthGroup G (k+2))]
    (hk : 4 ≤ k+1)
    (hP : ∀ g : widthGroup G (k+2), PreservesPhysicalParity (g.val.val : QubitMatrix (k+2)))
    (A : QuadraticForm (ZMod 2) (HyperbolicSpace (k+1))) (hA : IsStdSpace ε A (k+1))
    (s : System (Label (k+1)) (parityLabels (k+2) e))
    (hn : ∀ g, project (parityWidthRepresentation G (k+2) e hP g) ∈
      Subgroup.normalizer ((labelProjective s).range : Set _))
    (hO : canonicalLabelQuotient s (parityWidthRepresentation G (k+2) e hP) hn ≤
      TauCeti.QuadraticMap.orthogonalGroup A)
    (hm : FiniteMoment.fourthMoment (FiniteMomentCommutant.matrixValue
      (parityWidthRepresentation G (k+2) e hP)) = 3)
    (N : Subgroup (canonicalLabelQuotient s (parityWidthRepresentation G (k+2) e hP) hn))
    [N.Normal]
    (hI : Representation.IsIrreducible
      ((labelRepresentation (canonicalLabelQuotient s (parityWidthRepresentation G (k+2) e hP) hn)).comp N.subtype))
    (hnot : ¬ Function.Injective (MulAut.conjNormal (H := N))) :
    let Q := canonicalLabelQuotient s (parityWidthRepresentation G (k+2) e hP) hn
    ε = false ∧ ∃ (F : Type) (_ : Field F) (_ : Finite F) (_ : CharP F 2),
      Nat.card F = 4 ∧ NaturalUnitaryCore F (k+1) Q := by
  let u := parityWidthRepresentation G (k+2) e hP
  let Q := canonicalLabelQuotient s u hn
  have hminus : ε = false := by
    cases ε
    · rfl
    · have hker := canonical_conjugation_kernel_card_dvd_three (by omega) G hP s hn N hI
      exact (hnot (split_odd_rank_conjugation_faithful_of_kernel_card_dvd_three
        (by omega : 2 ≤ k+1) (hp.odd_of_ne_two (by omega)) A hA Q hO N hker)).elim
  have hU (g : widthGroup G (k+2)) :
      FiniteFormExtension.IsUnitaryMatrix (u g : Mat (parityLabels (k+2) e)) := by
    change FiniteFormExtension.IsUnitaryMatrix
      (parityWidthRepresentation G (k+2) e hP g : Mat (parityLabels (k+2) e))
    rw [← paritySectorUnitary_toUnits G hP g]
    let U := paritySectorUnitary G (k+2) e hP g
    change FiniteFormExtension.IsUnitaryMatrix U.val
    exact ⟨Matrix.mem_unitaryGroup_iff'.mp U.property,Matrix.mem_unitaryGroup_iff.mp U.property⟩
  have hT := canonical_rank_three_transitive_of_moment_three (by omega : 1 ≤ k) hA s u hn hO hU hm
  obtain ⟨g,hgs,hgRank⟩ := canonical_physical_swap_rank_two (by omega : 2 ≤ k+1) G hP s hn
  exact ⟨hminus, natural_unitary_core_of_nontrivial_conjugation_kernel
    hk A (standard_quadratic_nondegenerate (by omega : 1 ≤ k) hA)
    Q hO hT g hgs hgRank N hI hnot⟩

/-- At a sufficiently large prime width, the actual Pauli quotient
contains the literal orthogonal core or the minus-sign natural unitary
core. The simple-group catalogue is used only for faithful conjugation. -/
theorem canonical_physical_rank_three_omega_or_unitary_of_group_catalogue
    (classify : ∀ (N : Type) [Group N] [Finite N] [IsSimpleGroup N], Catalog N)
    (G : GateLibrary) {k : ℕ} (hp : (k+1).Prime) {ε : Bool} {e : Bit}
    [Fintype (widthGroup G (k+2))]
    (hodd : 994 < k+1)
    (hlarge : max sporadicProjectiveOrderBound titsProjectiveOrderBound < k+1)
    (hP : ∀ g : widthGroup G (k+2), PreservesPhysicalParity (g.val.val : QubitMatrix (k+2)))
    (A : QuadraticForm (ZMod 2) (HyperbolicSpace (k+1))) (hA : IsStdSpace ε A (k+1))
    (s : System (Label (k+1)) (parityLabels (k+2) e))
    (hn : ∀ g, project (parityWidthRepresentation G (k+2) e hP g) ∈
      Subgroup.normalizer ((labelProjective s).range : Set _))
    (hO : canonicalLabelQuotient s (parityWidthRepresentation G (k+2) e hP) hn ≤
      TauCeti.QuadraticMap.orthogonalGroup A)
    (hm : FiniteMoment.fourthMoment (FiniteMomentCommutant.matrixValue
      (parityWidthRepresentation G (k+2) e hP)) = 3) :
    let Q := canonicalLabelQuotient s (parityWidthRepresentation G (k+2) e hP) hn
    elementaryGroup A ≤ Q ∨ (ε = false ∧
      ∃ (F : Type) (_ : Field F) (_ : Finite F) (_ : CharP F 2),
        Nat.card F = 4 ∧ NaturalUnitaryCore F (k+1) Q) := by
  let u := parityWidthRepresentation G (k+2) e hP
  let Q := canonicalLabelQuotient s u hn
  let : Finite Q := Finite.of_surjective (canonicalLabelProjection s u hn)
    (canonicalLabelProjection_surjective s u hn)
  obtain ⟨N,hN,hSimple,hNC,hI⟩ :=
    canonical_rank_three_actual_simple_normal_irreducible G hp (by omega) hP A hA s hn hO hm
  let : N.Normal := hN.1
  let : IsSimpleGroup N := hSimple
  by_cases hfaith : Function.Injective (MulAut.conjNormal (H := N))
  · exact canonical_physical_rank_three_omega_or_unitary_of_catalogue
      G hp hodd hlarge hP A hA s hn hO hm N hNC hfaith (classify N)
  · exact Or.inr (canonical_physical_rank_three_unitary_of_nonfaithful_conjugation
      G hp (by omega) hP A hA s hn hO hm N hI hfaith)

end
end AdditiveDichotomyRebuild.NativePauliRankThreeCore
