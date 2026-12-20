import AdditiveDichotomyRebuild.NonscalarControlActivation
import AdditiveDichotomyRebuild.NativeSeededControlSoundness

/-! Actual positive native polynomial families for the complete
nonscalar-control to unary-or-hopping matrix construction. -/
namespace AdditiveDichotomyRebuild.NativeNonscalarControlActivation
open GateSemantics ComputationalSlicing NativePolynomialCleanControl EncodedNativeLieControls
open NonscalarControlActivation NativeSeededControlSoundness
noncomputable section

theorem polynomial_native_nonscalar_activation (G : GateLibrary) {n : ℕ}
    (hnonmono : ¬ SatisfiesMonomialCondition G) (A : QubitMatrix n)
    (hH : A.conjTranspose=A) (hn : ¬ IsScalar A)
    (hA : PolynomialNativeCleanGenerator G (skewOperator A)) :
    (∃ B : QubitMatrix 1, B.conjTranspose=B ∧ ¬ IsScalar B ∧
      PolynomialNativeCleanGenerator G (skewOperator B)) ∨
      PolynomialNativeCleanGenerator G (skewOperator DualRailHopping.hopping) :=
  seededUnaryOrHopping_sound hA (nonscalar_seed_activation G hnonmono A hH hn)

theorem polynomial_native_nonscalar_alternatives (G : GateLibrary) {n : ℕ}
    (A : QubitMatrix n) (hH : A.conjTranspose=A) (hn : ¬ IsScalar A)
    (hA : PolynomialNativeCleanGenerator G (skewOperator A)) :
    SatisfiesMonomialCondition G ∨
      (∃ B : QubitMatrix 1, B.conjTranspose=B ∧ ¬ IsScalar B ∧
        PolynomialNativeCleanGenerator G (skewOperator B)) ∨
      PolynomialNativeCleanGenerator G (skewOperator DualRailHopping.hopping) := by
  classical
  by_cases h : SatisfiesMonomialCondition G
  · exact Or.inl h
  · exact Or.inr (polynomial_native_nonscalar_activation G h A hH hn hA)

end
end AdditiveDichotomyRebuild.NativeNonscalarControlActivation
