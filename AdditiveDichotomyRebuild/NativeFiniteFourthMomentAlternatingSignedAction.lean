import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlternatingSignedProjection

/-! The signed triple projection commutes with the actual permutation
action on the exterior power. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open Module Equiv
open scoped BigOperators

noncomputable section
set_option backward.isDefEq.respectTransparency false

private def pointRelabelLinear {n : ℕ} (p : Equiv.Perm (Fin n)) :
    Module.End ℂ (PointFunctions n) where
  toFun x i := x (p⁻¹ i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Literal relabeling on points. -/
def pointRelabelRepresentation (n : ℕ) :
    Representation ℂ (Equiv.Perm (Fin n)) (PointFunctions n) where
  toFun := pointRelabelLinear
  map_one' := by
    apply LinearMap.ext
    intro x
    funext i
    change x (((1 : Equiv.Perm (Fin n))⁻¹) i) = x i
    simp
  map_mul' p q := by
    apply LinearMap.ext
    intro x
    funext i
    change x ((p * q)⁻¹ i) = x (q⁻¹ (p⁻¹ i))
    rw [mul_inv_rev]
    rfl

/-- Its action on the third exterior power, the signed permutation
representation of triples. -/
def signedTripleRepresentation (n : ℕ) :
    Representation ℂ (Equiv.Perm (Fin n)) (SignedTriplesSpace n) where
  toFun p := exteriorPower.map 3 (pointRelabelRepresentation n p)
  map_one' := by rw [map_one, Module.End.one_eq_id, exteriorPower.map_id]; rfl
  map_mul' p q := by rw [map_mul, Module.End.mul_eq_comp, exteriorPower.map_comp]; rfl

private theorem pointRelabel_preserves_sum {n : ℕ} (p : Equiv.Perm (Fin n))
    (x : PointFunctions n) :
    pointFunctionSum n (pointRelabelLinear p x) = pointFunctionSum n x := by
  simp only [pointFunctionSum, LinearMap.sum_apply, LinearMap.proj_apply]
  exact Equiv.sum_comp p.symm x

private theorem pointRelabel_commutes_augmentation {n : ℕ} (p : Equiv.Perm (Fin n)) :
    (pointRelabelLinear p).comp ((AugmentationSpace n).subtype.comp (augmentationRetraction n)) =
      ((AugmentationSpace n).subtype.comp (augmentationRetraction n)).comp (pointRelabelLinear p) := by
  apply LinearMap.ext
  intro x
  funext i
  change x (p⁻¹ i) - (n : ℂ)⁻¹ * pointFunctionSum n x =
    x (p⁻¹ i) - (n : ℂ)⁻¹ * pointFunctionSum n (pointRelabelLinear p x)
  rw [pointRelabel_preserves_sum]

/-- The two ranks of the exterior projection are ranks of invariant
summands for the literal signed triple action. -/
theorem signedTripleProjection_commutes {n : ℕ} (p : Equiv.Perm (Fin n)) :
    signedTripleRepresentation n p * signedTripleProjection n =
      signedTripleProjection n * signedTripleRepresentation n p := by
  change (exteriorPower.map 3 (pointRelabelLinear p)).comp
      (exteriorPower.map 3 ((AugmentationSpace n).subtype.comp (augmentationRetraction n))) =
    (exteriorPower.map 3 ((AugmentationSpace n).subtype.comp (augmentationRetraction n))).comp
      (exteriorPower.map 3 (pointRelabelLinear p))
  rw [← exteriorPower.map_comp, ← exteriorPower.map_comp, pointRelabel_commutes_augmentation]

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
