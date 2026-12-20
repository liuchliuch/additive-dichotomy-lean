import AdditiveDichotomyRebuild.NativeFullCommutantRayCountsBell
import AdditiveDichotomyRebuild.NativeFullCommutantDimension

/-! The exact eventual second-commutant dimension with no product rays. -/

namespace AdditiveDichotomyRebuild.NativeFullCommutantRayCounts

open GateSemantics ProjectiveTower HomogeneousRayReflection
open FiniteSingularTensorCover NativeFullCommutantDimension NativeTwoReplicaBulkExclusion
open UnarySymmetryGroups Filter

theorem full_second_commutant_finrank_eq_ray_count (G : GateLibrary)
    (hf : AllWidthsProjectivelyFinite G) (hp : ¬ SatisfiesProductCondition G)
    (hm : ¬ SatisfiesMonomialCondition G) (hHK : H G = K G)
    (h : homogeneousRaySet G = ∅) :
    ∀ᶠ n in atTop, Module.finrank ℂ (nativeCompressedCommutant G n 1) =
      2 * Nat.card (K G) ^ 2 + Nat.card (bellNativeRays G) :=
  (full_second_commutant_finrank_eq_regularRays G hf hp hm h).mono fun _ hdim =>
    hdim.trans (regularNativeRays_card_eq_sum hf hp hm hHK)

/-- Source `tensor:no-ray-support`: the full second commutant eventually
has dimension (3q^2) when native Bell forms occur and (2q^2) otherwise. -/
theorem full_second_commutant_finrank_cases (G : GateLibrary)
    (hf : AllWidthsProjectivelyFinite G) (hp : ¬ SatisfiesProductCondition G)
    (hm : ¬ SatisfiesMonomialCondition G) (hHK : H G = K G)
    (h : homogeneousRaySet G = ∅) :
    ((bellNativeRays G).Nonempty ∧
       ∀ᶠ n in atTop, Module.finrank ℂ (nativeCompressedCommutant G n 1) = 3 * Nat.card (K G) ^ 2) ∨
    (bellNativeRays G = ∅ ∧
       ∀ᶠ n in atTop, Module.finrank ℂ (nativeCompressedCommutant G n 1) = 2 * Nat.card (K G) ^ 2) := by
  have hdim := full_second_commutant_finrank_eq_regularRays G hf hp hm h
  rcases regularNativeRays_card_cases hf hp hm hHK with ⟨hB, hc⟩ | ⟨hB, hc⟩
  · exact Or.inl ⟨hB, hdim.mono fun _ hn => hn.trans hc⟩
  · exact Or.inr ⟨hB, hdim.mono fun _ hn => hn.trans hc⟩

end AdditiveDichotomyRebuild.NativeFullCommutantRayCounts
