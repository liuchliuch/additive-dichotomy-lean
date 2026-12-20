import AdditiveDichotomyRebuild.PerfectGroupNativeControl
import AdditiveDichotomyRebuild.ClosedMatrixIdentityComponentNative

/-! Positive native control families when the actual native closure has
perfect flow Lie algebra. All closed-group and restricted-density premises
of the generic construction are discharged for the original library here. -/
namespace AdditiveDichotomyRebuild.NativePerfectClosureControl

open GateSemantics PositiveWordSubstitution ClosedMatrixIdentityComponent
  NativeRestrictedWordNet NativeCompactWordNet ClosedMatrixFlowLie
  PositiveInvariantLieDecomposition NativeLocalMatrixLog NativePolynomialCleanControl
open scoped Matrix.Norms.L2Operator
attribute [local instance] LieRing.ofAssociativeRing
noncomputable section

theorem native_restrictedValues_eq_range (G : GateLibrary) (n : ℕ) :
    restrictedValues G n (nativeMatrixMonoid G n) =
      Set.range (evaluateSigned (G := G) (n := n)) := by
  ext U
  constructor
  · rintro ⟨w,rfl⟩
    exact ⟨w.val,rfl⟩
  · rintro ⟨w,rfl⟩
    exact ⟨⟨w,(evaluateSignedInClosure w).property⟩,rfl⟩

theorem native_restrictedValues_dense (G : GateLibrary) (n : ℕ) :
    (nativeMatrixMonoid G n : Set (QubitMatrix n)) ⊆
      closure (restrictedValues G n (nativeMatrixMonoid G n)) := by
  rw [native_restrictedValues_eq_range, nativeMatrixMonoid_carrier]
  exact Set.Subset.rfl

/-- The single remaining structural hypothesis is perfectness of the
actual native flow Lie algebra; approximation families are conclusions.
No word net, coordinate map, logarithm chart or inverse-gate family is an input. -/
theorem polynomial_native_of_perfect_native_closure (G : GateLibrary) (n : ℕ)
    (hperfect : derived (matrixFlowLieSubalgebra (nativeMatrixMonoid G n)
      (nativeMatrixMonoid_closed G n)) = ⊤)
    (X : QubitMatrix n)
    (hX : X ∈ matrixFlowLieSubalgebra (nativeMatrixMonoid G n) (nativeMatrixMonoid_closed G n)) :
    PolynomialNativeCleanGenerator G (matrixOperator X) :=
  PerfectGroupNativeControl.polynomial_native_flow_of_perfect_group
    (nativeMatrixMonoid G n) (nativeMatrixMonoid_closed G n)
    (nativeMatrixMonoid_unitary G n) (nativeMatrixMonoid_star G n)
    hperfect (native_restrictedValues_dense G n) X hX

end
end AdditiveDichotomyRebuild.NativePerfectClosureControl
