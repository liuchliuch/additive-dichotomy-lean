import AdditiveDichotomyRebuild.ProductEstimatorCorrectness
import AdditiveDichotomyRebuild.MonomialEstimatorCorrectness
import AdditiveDichotomyRebuild.CliffordEstimatorCorrectness
import AdditiveDichotomyRebuild.MainDichotomySpecification

/-! The easy direction of the original main dichotomy, with actual finite
randomized machines for every member of the three structural classes. -/
namespace AdditiveDichotomyRebuild.StructuralUnionEstimatorCorrectness
open GateSemantics ComputationalBitModel MainDichotomySpecification

theorem structural_union_gives_additiveFBPP (G : GateLibrary) :
    InStructuralUnion G →
      AdditiveFBPP (S := nativeSignature G) Instance.modulus ∧
      AdditiveFBPP (S := nativeSignature G) Instance.probability := by
  rintro (hP | hM | hC)
  · exact ProductEstimatorCorrectness.product_condition_gives_additiveFBPP G hP
  · exact MonomialEstimatorCorrectness.monomial_condition_gives_additiveFBPP G hM
  · exact CliffordEstimatorCorrectness.clifford_condition_gives_additiveFBPP G hC

/-- For each library the easy direction proved above reduces
`MainDichotomyClaim` to the hardness statement outside the structural union. -/
theorem mainDichotomyClaim_iff_hard_direction (G : GateLibrary) :
    MainDichotomyClaim G ↔
      (¬ InStructuralUnion G →
        BQPComplete (nativeModulusGap G) ∧ BQPComplete (nativeProbabilityGap G)) :=
  ⟨And.right,fun h => ⟨structural_union_gives_additiveFBPP G,h⟩⟩

end AdditiveDichotomyRebuild.StructuralUnionEstimatorCorrectness
