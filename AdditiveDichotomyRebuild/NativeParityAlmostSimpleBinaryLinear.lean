import AdditiveDichotomyRebuild.NativeParityActualMomentAlternatives
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimpleBinaryLinear

/-! Exclude the binary linear almost-simple branch of the original
ordinary one-axis sectors. -/
namespace AdditiveDichotomyRebuild.NativePauliEvenToUnary

open GateSemantics ProjectiveTower NativeParityTranspositionTrace NativeParitySectorWireAction
open NativeResidualAlmostSimple NativeDihedralSocleExtraction
open NativeFiniteFourthMomentAlmostSimple CFSG.Blueprint

noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem no_binary_linear_in_actual_parity_sector
    (G : GateLibrary) {d m : ℕ} {e : Bit} [Fintype (widthGroup G (d+1))]
    (hP : ∀ g : widthGroup G (d+1), PreservesPhysicalParity (g.val.val : QubitMatrix (d+1)))
    (hd : 4 ≤ d)
    (hm : FiniteMoment.fourthMoment (fun g => (paritySectorUnitary G (d+1) e hP g).val) = 2)
    (B : AlmostSimpleMomentImage (paritySectorUnitary G (d+1) e hP).range.subtype)
    (h : LieModel B.projectiveGroup.simpleSubgroup .PSL m 2 1) : False := by
  let σ := paritySectorUnitary G (d+1) e hP
  let L := σ.range
  let : Fintype L := Fintype.ofSurjective σ.rangeRestrict σ.rangeRestrict_surjective
  have hm' := (paritySectorUnitary_range_fourthMoment (e := e) G hP).trans hm
  exact no_binary_linear_socle_of_dyadic_moment_two L.subtype Subtype.val_injective hm'
    B.projectiveGroup hd (card_parityLabels d e) h

end
end AdditiveDichotomyRebuild.NativePauliEvenToUnary
