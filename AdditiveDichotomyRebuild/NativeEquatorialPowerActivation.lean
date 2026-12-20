import AdditiveDichotomyRebuild.HomogeneousPowerActivationEquatorial
import AdditiveDichotomyRebuild.NativeSeededControlSoundness

/-! Arbitrary equatorial powers activate into actual polynomial native
clean families. The initial axis and its diagonal frame need not be algebraic. -/
namespace AdditiveDichotomyRebuild.NativeEquatorialPowerActivation
open GateSemantics NativePolynomialCleanControl EncodedNativeLieControls
open HomogeneousPowerActivation TransverseControlReduction ComputationalSlicing
open NativeSeededControlSoundness
noncomputable section

theorem polynomial_native_equatorial_power_activation (G : GateLibrary) {m : ℕ}
    (hm : 2 ≤ m) (P : UnaryMatrix) (hP : IsEquatorialAxis P)
    (hnonmono : ¬ SatisfiesMonomialCondition G)
    (hPower : PolynomialNativeCleanGenerator G (skewOperator (tensorPower P m))) :
    (∃ A : QubitMatrix 1, A.conjTranspose=A ∧ ¬ IsScalar A ∧
      PolynomialNativeCleanGenerator G (skewOperator A)) ∨
      PolynomialNativeCleanGenerator G (skewOperator DualRailHopping.hopping) :=
  seededUnaryOrHopping_sound hPower
    (homogeneous_equatorial_power_activation G hm P hP hnonmono)

theorem polynomial_native_equatorial_power_alternatives (G : GateLibrary) {m : ℕ}
    (hm : 2 ≤ m) (P : UnaryMatrix) (hP : IsEquatorialAxis P)
    (hPower : PolynomialNativeCleanGenerator G (skewOperator (tensorPower P m))) :
    SatisfiesMonomialCondition G ∨
      (∃ A : QubitMatrix 1, A.conjTranspose=A ∧ ¬ IsScalar A ∧
        PolynomialNativeCleanGenerator G (skewOperator A)) ∨
      PolynomialNativeCleanGenerator G (skewOperator DualRailHopping.hopping) := by
  classical
  by_cases h : SatisfiesMonomialCondition G
  · exact Or.inl h
  · exact Or.inr (polynomial_native_equatorial_power_activation G hm P hP h hPower)

end
end AdditiveDichotomyRebuild.NativeEquatorialPowerActivation
