import AdditiveDichotomyRebuild.SeededControlRecipe
import AdditiveDichotomyRebuild.NativePolynomialNativeConjugation
import AdditiveDichotomyRebuild.NativePolynomialOrderedCompression
import AdditiveDichotomyRebuild.NoncommutingUnaryNativeControl

/-!
# Polynomial native interpretation of arbitrary seeded control recipes

An arbitrary-width seed may be any actual polynomial native clean generator.
Scalar identities are realized by the exact empty native circuit, including
its comparison phase. Every other constructor uses the actual circuit closure
theorems, with no extra inverse, coordinate, or family premise.
-/
namespace AdditiveDichotomyRebuild.NativeSeededControlSoundness

open GateSemantics NativePolynomialCleanControl EncodedNativeLieControls
open NativePolynomialNativeConjugation NativePolynomialOrderedCompression
open NoncommutingUnaryNativeControl ComputationalSlicing

noncomputable section

theorem seededControlRecipe_sound {G : GateLibrary} {s n : ℕ}
    {S : QubitMatrix s} {A : QubitMatrix n}
    (hS : PolynomialNativeCleanGenerator G (skewOperator S))
    (r : SeededControlRecipe G S A) :
    PolynomialNativeCleanGenerator G (skewOperator A) := by
  induction r with
  | seed => exact hS
  | identity n => exact identity_native G n
  | add _ _ ihA ihB => exact polynomial_skew_add _ _ ihA ihB
  | scale c _ ih => exact polynomial_skew_scale c _ ih
  | bracket _ _ ihA ihB => exact polynomial_skew_hermitianBracket _ _ ihA ihB
  | place p _ ih => exact polynomial_skew_place p _ ih
  | nativeConjugate a _ ih => exact polynomial_skew_nativeConjugate a _ ih
  | compress t z _ ih => exact polynomial_skew_computationalSlice _ t z ih
  | orderedCompress p z _ ih => exact polynomial_skew_orderedCompression p z _ ih

/-- Every seeded unary/hopping endpoint gives the corresponding actual
positive native polynomial family, preserving its Hermitian/nonscalar facts. -/
theorem seededUnaryOrHopping_sound {G : GateLibrary} {s : ℕ} {S : QubitMatrix s}
    (hS : PolynomialNativeCleanGenerator G (skewOperator S))
    (h : SeededUnaryOrHopping G S) :
    (∃ A : QubitMatrix 1, A.conjTranspose = A ∧ ¬ IsScalar A ∧
      PolynomialNativeCleanGenerator G (skewOperator A)) ∨
    PolynomialNativeCleanGenerator G (skewOperator DualRailHopping.hopping) := by
  rcases h with h | h
  · obtain ⟨A, hH, hn, ⟨r⟩⟩ := h
    exact Or.inl ⟨A, hH, hn, seededControlRecipe_sound hS r⟩
  · obtain ⟨r⟩ := h
    exact Or.inr (seededControlRecipe_sound hS r)

end
end AdditiveDichotomyRebuild.NativeSeededControlSoundness
