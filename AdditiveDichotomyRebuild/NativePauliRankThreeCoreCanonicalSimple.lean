import AdditiveDichotomyRebuild.NativePauliRankThreeCoreActualSimple
import AdditiveDichotomyRebuild.NativePauliRankThreeCoreActualPerfectMinimal
import AdditiveDichotomyRebuild.NativeParityActualRankThree

/-! The original prime-width parity sector of fourth moment three has
an actual nonabelian simple normal subgroup on its Pauli labels. -/
namespace AdditiveDichotomyRebuild.NativePauliRankThreeCore

open GateSemantics ProjectiveTower NativePauliEvenToUnary
open NativeParitySectorWireAction NativeParityTranspositionTrace NativeParitySubdirect
open NativeBinaryGLCocycle NativeParityOrthogonalGraph
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective
open NativePauliNormalizerTrace NativeCentralFittingResidualSocle
open CFSG.HardMathSupport.Timmesfeld.OrthogonalGeneration

noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- The actual prime-width rank-three label quotient has a nonabelian
simple normal subgroup, constructed using the physical swap. -/
theorem canonical_rank_three_actual_simple_normal_irreducible
    (G : GateLibrary) {k : ℕ} (hp : (k+1).Prime) (hk : 4 ≤ k)
    {ε : Bool} {e : Bit} [Fintype (widthGroup G (k+2))]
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
    ∃ N : Subgroup Q, MinimalNormal N ∧ IsSimpleGroup N ∧ ¬ IsMulCommutative N ∧
      Representation.IsIrreducible ((labelRepresentation Q).comp N.subtype) := by
  let u := parityWidthRepresentation G (k+2) e hP
  let Q := canonicalLabelQuotient s u hn
  have hU (g : widthGroup G (k+2)) :
      FiniteFormExtension.IsUnitaryMatrix (u g : Mat (parityLabels (k+2) e)) := by
    change FiniteFormExtension.IsUnitaryMatrix
      (parityWidthRepresentation G (k+2) e hP g : Mat (parityLabels (k+2) e))
    rw [← paritySectorUnitary_toUnits G hP g]
    let U := paritySectorUnitary G (k+2) e hP g
    change FiniteFormExtension.IsUnitaryMatrix U.val
    exact ⟨Matrix.mem_unitaryGroup_iff'.mp U.property,Matrix.mem_unitaryGroup_iff.mp U.property⟩
  have hT := canonical_rank_three_transitive_of_moment_three (by omega : 1 ≤ k)
    hA s u hn hO hU hm
  obtain ⟨N,hN,hPerfect,hNC,hI⟩ :=
    canonical_rank_three_actual_perfect_minimal (by omega) hp G hP s hn A hA hO hT
  obtain ⟨g,hg,hr⟩ := canonical_physical_swap_rank_two (by omega) G hP s hn
  let : Group.IsPerfect N := hPerfect
  exact ⟨N,hN,rank_three_prime_perfect_minimal_simple
    (by omega) hp A hA Q hO hT N hN g hg hr,hNC,hI⟩

/-- The original physical prime-width quotient has a nonabelian
simple minimal normal subgroup. -/
theorem canonical_rank_three_actual_simple_normal
    (G : GateLibrary) {k : ℕ} (hp : (k+1).Prime) (hk : 4 ≤ k)
    {ε : Bool} {e : Bit} [Fintype (widthGroup G (k+2))]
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
    ∃ N : Subgroup Q, MinimalNormal N ∧ IsSimpleGroup N ∧ ¬ IsMulCommutative N := by
  obtain ⟨N,hN,hS,hNC,_⟩ :=
    canonical_rank_three_actual_simple_normal_irreducible G hp hk hP A hA s hn hO hm
  exact ⟨N,hN,hS,hNC⟩

end
end AdditiveDichotomyRebuild.NativePauliRankThreeCore
