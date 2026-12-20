import AdditiveDichotomyRebuild.NativeDerivedControlWitness
import AdditiveDichotomyRebuild.NativeScalarSaturationLieDerived
import AdditiveDichotomyRebuild.ClosedMatrixPerfectCommutator
import AdditiveDichotomyRebuild.ClosedMatrixCommutatorClosureWords
import AdditiveDichotomyRebuild.PerfectGroupNativeControl
import AdditiveDichotomyRebuild.UnaryControlClassification

/-! Outside the common monomial class, projective infinitude gives
a positive native control of polynomial word length. Removing scalar
saturation from the derived matrices yields a closed perfect subgroup
with dense original words. The word-length bound is separate from
the runtime analysis of encoded compilation. -/
namespace AdditiveDichotomyRebuild.NativeInfinitePolynomialControl

open GateSemantics ProjectiveTower NativeCompactFlowWitness NativeDerivedControlWitness
  NativeScalarSaturationLie ClosedMatrixIdentityComponent ClosedMatrixCommutatorClosure
  ClosedMatrixPerfectCommutator ClosedMatrixFlowLie NativeLocalMatrixLog
  NativePolynomialCleanControl EncodedNativeLieControls
open scoped Matrix.Norms.L2Operator
attribute [local instance] LieRing.ofAssociativeRing
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- The hypotheses are the original library's projective infinitude and
absence of a common monomial frame. No control, perfect subgroup, density,
logarithm chart, basis, or approximation family is an input. -/
theorem exists_nonscalar_polynomial_native_control (G : GateLibrary)
    (hM : ¬ SatisfiesMonomialCondition G)
    (hinf : ∃ n, ¬ Finite (projectiveWidthGroup G n)) :
    ∃ (n : ℕ) (A : QubitMatrix n), A.conjTranspose = A ∧
      Matrix.trace A = 0 ∧ A ≠ 0 ∧
      (¬ ∃ c : ℂ, A = c • (1 : QubitMatrix n)) ∧
      PolynomialNativeCleanGenerator G (skewOperator A) := by
  obtain ⟨n,X,A,_hA,hHerm,htrace,hne,hscalar,hcancel,_hflow,_hperfect⟩ :=
    exists_nonscalar_hermitian_derived_flow G hM hinf
  obtain ⟨Y,hY,hYeq⟩ := saturated_derived_exists_native_derived G n X.val X.property
  let H := nativeMatrixMonoid G n
  let J := commutatorClosure H
  have hXJ : X.val.val ∈ matrixFlowLieSubalgebra J (commutatorClosure_closed H) := by
    rw [← hYeq]
    exact derived_mem_flowLie_commutatorClosure H (nativeMatrixMonoid_closed G n) hY
  have hp : PolynomialNativeCleanGenerator G (matrixOperator X.val.val) :=
    PerfectGroupNativeControl.polynomial_native_flow_of_perfect_group J
      (commutatorClosure_closed H)
      (commutatorClosure_unitary H (nativeMatrixMonoid_closed G n)
        (nativeMatrixMonoid_unitary G n) (nativeMatrixMonoid_star G n))
      (commutatorClosure_star H)
      (commutator_flow_perfect H (nativeMatrixMonoid_closed G n)
        (nativeMatrixMonoid_unitary G n) (nativeMatrixMonoid_star G n))
      (native_commutatorClosure_restrictedValues_dense G n) X.val.val hXJ
  refine ⟨n,A,hHerm,htrace,hne,hscalar,?_⟩
  change PolynomialNativeCleanGenerator G (matrixOperator (Complex.I • A))
  rwa [hcancel]

/-- Mathematical circuit-family form of the infinite-closure alternatives.
The hopping conclusion has actual positive native clean blocks and fixed
polynomial resource bounds, but is not an encoded bit-time compiler. -/
theorem infinite_native_control_classification (G : GateLibrary)
    (hinf : ∃ n, ¬ Finite (projectiveWidthGroup G n)) :
    SatisfiesProductCondition G ∨ SatisfiesMonomialCondition G ∨
      PolynomialNativeCleanGenerator G (skewOperator DualRailHopping.hopping) := by
  by_cases hM : SatisfiesMonomialCondition G
  · exact Or.inr (Or.inl hM)
  · obtain ⟨n,A,hHerm,_htrace,_hne,hscalar,hA⟩ :=
      exists_nonscalar_polynomial_native_control G hM hinf
    exact UnaryControlClassification.nonscalar_native_control_classification hHerm hscalar hA

end
end AdditiveDichotomyRebuild.NativeInfinitePolynomialControl
