import AdditiveDichotomyRebuild.NativePolynomialNativeConjugation
import AdditiveDichotomyRebuild.NativePolynomialOrderedCompression
import AdditiveDichotomyRebuild.HomogeneousPowerActivation

/-!
# Actual polynomial native soundness of homogeneous-power activation

Every finite control recipe is interpreted by original positive native
circuits, with complete endpoints and polynomial length and auxiliary bounds.
The only initial control premise is the given homogeneous X power.
-/
namespace AdditiveDichotomyRebuild.NativePowerActivationSoundness

open GateSemantics WeakCompressionBounds NativePolynomialCleanControl
open NativePolynomialNativeConjugation NativePolynomialOrderedCompression
open HomogeneousPowerActivation EncodedNativeLieControls
open OneSitePauliAlgebra GlobalCommonDiagonal
open ComputationalSlicing

noncomputable section

/-- Every actual finite control operation preserves the polynomial native
clean-generator predicate. In particular, native conjugation synthesizes its
adjoint with positive native words instead of assuming inverse access. -/
theorem finiteControlRecipe_sound {G : GateLibrary} {m n : ℕ}
    {A : QubitMatrix n}
    (hPower : PolynomialNativeCleanGenerator G (skewOperator (xPower m)))
    (r : FiniteControlRecipe G m A) :
    PolynomialNativeCleanGenerator G (skewOperator A) := by
  induction r with
  | power => exact hPower
  | add _ _ ihA ihB => exact polynomial_skew_add _ _ ihA ihB
  | scale c _ ih => exact polynomial_skew_scale c _ ih
  | bracket _ _ ihA ihB => exact polynomial_skew_hermitianBracket _ _ ihA ihB
  | place p _ ih => exact polynomial_skew_place p _ ih
  | nativeConjugate a _ ih => exact polynomial_skew_nativeConjugate a _ ih
  | compress s z _ ih => exact polynomial_skew_computationalSlice _ s z ih
  | orderedCompress p z _ ih => exact polynomial_skew_orderedCompression p z _ ih

/-- An activation endpoint now carries actual positive native clean
families for its nonscalar unary generator or the literal hopping matrix. -/
theorem activationEndpoint_sound {G : GateLibrary} {m : ℕ}
    (hPower : PolynomialNativeCleanGenerator G (skewOperator (xPower m)))
    (h : ActivationEndpoint G m) :
    (∃ A : QubitMatrix 1, ¬ IsScalar A ∧
      PolynomialNativeCleanGenerator G (skewOperator A)) ∨
    PolynomialNativeCleanGenerator G (skewOperator DualRailHopping.hopping) := by
  rcases h with h | h
  · obtain ⟨A, hA, ⟨r⟩⟩ := h
    exact Or.inl ⟨A, hA, finiteControlRecipe_sound hPower r⟩
  · obtain ⟨r⟩ := h
    exact Or.inr (finiteControlRecipe_sound hPower r)

/-- The homogeneous X-power activation theorem with its polynomial-native
implementation conclusion and no externally supplied recipe or inverse. -/
theorem polynomial_native_X_power_activation (G : GateLibrary) {m : ℕ}
    (hm : 2 ≤ m) (hnonmono : ¬ SatisfiesMonomialCondition G)
    (hPower : PolynomialNativeCleanGenerator G (skewOperator (xPower m))) :
    (∃ A : QubitMatrix 1, ¬ IsScalar A ∧
      PolynomialNativeCleanGenerator G (skewOperator A)) ∨
    PolynomialNativeCleanGenerator G (skewOperator DualRailHopping.hopping) :=
  activationEndpoint_sound hPower (homogeneous_X_power_activation G hm hnonmono)

/-- Source-facing alternative: a common monomial frame, or an actual
polynomial native unary/hopping family activated by the given X power. -/
theorem polynomial_native_X_power_alternatives (G : GateLibrary) {m : ℕ}
    (hm : 2 ≤ m)
    (hPower : PolynomialNativeCleanGenerator G (skewOperator (xPower m))) :
    SatisfiesMonomialCondition G ∨
      (∃ A : QubitMatrix 1, ¬ IsScalar A ∧
        PolynomialNativeCleanGenerator G (skewOperator A)) ∨
      PolynomialNativeCleanGenerator G (skewOperator DualRailHopping.hopping) := by
  rcases homogeneous_X_power_alternatives G hm with hmono | hactivate
  · exact Or.inl hmono
  · exact Or.inr (activationEndpoint_sound hPower hactivate)

end
end AdditiveDichotomyRebuild.NativePowerActivationSoundness
