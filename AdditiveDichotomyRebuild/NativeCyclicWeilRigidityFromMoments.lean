import AdditiveDichotomyRebuild.NativeCyclicWeilNonrealChargeRecognition
import AdditiveDichotomyRebuild.NativeCyclicWeilIdentityChargeRecognition

/-! The actual (C_3) residual branch of prepared finite tower rigidity,
using its local moment classification on the original finite images. -/
namespace AdditiveDichotomyRebuild.NativeCyclicWeilFusion

open GateSemantics ProjectiveTower HomogeneousRayReflection FiniteTowerPreparation
open UnarySymmetryGroups NativeFiniteTowerActualC3Reduction
open NativeFiniteLocalMomentDegreesWithPairing

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]

/-- The cyclic branch requires only the shared finite local moment
classification. Its common graph and all three Weil matches are derived. -/
theorem cubicGraphWeilSupplier_of_actual_local_moment_classification
    {cutoff : ℕ} (hc : 5 ≤ cutoff) (remaining : LocalAlmostSimpleRemainingAbove cutoff)
    (hF : Nat.card F = 4) : CubicGraphWeilSupplier hF := by
  apply cubicGraphWeilSupplier_of_moments_and_individual_recognition hc remaining hF
  refine ⟨?_,?_⟩
  · intro G n d _ he _ A M u hu hQ E w hw R hR ρ hρ hρU hAct
    exact native_moment_three_reindexed_cubic_match hF G he A M u hu hQ E w hw R hR ρ hρ hρU hAct
  · intro G n d _ he _ A M u hu a ha hQ E w hw R hR ρ hρ hρU hAct
    exact native_moment_two_reindexed_cubic_match hF G he A M u hu a ha hQ E w hw R hR ρ hρ hρU hAct

/-- The endpoint for the prepared (C_3) residual branch. -/
theorem prepared_clifford_of_actual_c3_from_local_moments
    {cutoff : ℕ} (hc : 5 ≤ cutoff) (remaining : LocalAlmostSimpleRemainingAbove cutoff)
    (hF : Nat.card F = 4)
    (G : GateLibrary) (hf : AllWidthsProjectivelyFinite G)
    (hp : ¬ SatisfiesProductCondition G) (hm : ¬ SatisfiesMonomialCondition G)
    (hno : homogeneousRaySet G = ∅) (e : K (preparedLibrary G) ≃* Multiplicative (ZMod 3)) :
    SatisfiesCliffordCondition (preparedLibrary G) :=
  prepared_clifford_of_actual_residual_c3 hF
    (cubicGraphWeilSupplier_of_actual_local_moment_classification hc remaining hF) G hf hp hm hno e

end
end AdditiveDichotomyRebuild.NativeCyclicWeilFusion
