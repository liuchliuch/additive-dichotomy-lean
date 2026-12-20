import AdditiveDichotomyRebuild.NativeHRepresentativeCover
import AdditiveDichotomyRebuild.SingularTensorCover

/-!
# Exact H-character description of the native invertible ray stratum

This joins the algebraic H-pair construction to the actual matrix rays used
by the singular cover. Compatibility is proved equivalent to the native
equations in `NativeHRepresentativeCover`; it is not an extra oracle. The
result is a mathematical finite family and cardinality bound, not an
algorithm for effective enumeration of H.
-/

namespace AdditiveDichotomyRebuild.NativeHExactRayCover

open GateSemantics ReplicaTensorEquations UnarySymmetryGroups
open NativeHRepresentativeCover SingularTensorCover

noncomputable section

/-- Under the original residual hypotheses, filtering the literal H-pair
representatives by their actual characters gives exactly the genuine
invertible native matrix rays, in both directions. -/
theorem residual_compatibleHRays_eq_invertibleNativeRays {G : GateLibrary}
    (hf : ProjectiveTower.AllWidthsProjectivelyFinite G)
    (hp : ¬ SatisfiesProductCondition G) (hm : ¬ SatisfiesMonomialCondition G) :
    compatibleHRays G = invertibleNativeRays G := by
  ext L
  constructor
  · intro hL
    obtain ⟨T, hu, hn, he⟩ := compatibleHRays_representative hL
    exact ⟨T, ⟨⟨T, T.conjTranspose, hu.2, hu.1⟩, rfl⟩, hn, he⟩
  · rintro ⟨T, hu, hn, he⟩
    rw [he]
    exact residual_invertible_ray_mem_compatible hf hp hm hu hn

/-- The actual native invertible stratum has at most twice the square of
the order of the actual projective unary symmetry group. -/
theorem residual_invertibleNativeRays_card_le {G : GateLibrary}
    (hf : ProjectiveTower.AllWidthsProjectivelyFinite G)
    (hp : ¬ SatisfiesProductCondition G) (hm : ¬ SatisfiesMonomialCondition G) :
    Nat.card (invertibleNativeRays G) ≤ 2 * Nat.card (H G) ^ 2 := by
  rw [← residual_compatibleHRays_eq_invertibleNativeRays hf hp hm]
  exact residual_compatibleHRays_card_le hf hm

end
end AdditiveDichotomyRebuild.NativeHExactRayCover
