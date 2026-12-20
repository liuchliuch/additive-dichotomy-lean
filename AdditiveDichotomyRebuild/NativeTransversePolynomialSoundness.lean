import AdditiveDichotomyRebuild.NativePolynomialOrderedCompression
import AdditiveDichotomyRebuild.NativeTransversePlacementCoordinates
import AdditiveDichotomyRebuild.TransverseControlReductionAssembly

/-!
# Actual polynomial native soundness of transverse matrix recipes

Each constructor is interpreted by an actual ordered native placement,
phase-aware polynomial sum or Lie bracket, complete computational compression,
or real time rescaling. All coordinate maps are constructed on physical wires.
-/
namespace AdditiveDichotomyRebuild.NativeTransversePolynomialSoundness

open GateSemantics NativeInversePlacement NativePolynomialCleanControl
open NativePolynomialOrderedCompression NativeTransversePlacementCoordinates
open TransverseControlReduction EncodedNativeLieControls
open HomogeneousPowerActivation WeakCompressionBounds NativeFreshAncillaComposition

noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- The port exchange in the matrix recipe is a literal full-width
ordered placement by the corresponding physical wire permutation. -/
theorem exchangePorts_eq_place {n : ℕ} (A : QubitMatrix n) (i j : Fin n) :
    exchangePorts A i j = place (Equiv.swap i j).toEmbedding A := by
  ext y x
  rw [place_equiv_apply]
  rfl

theorem polynomial_skew_exchangeAdd {G : GateLibrary} {n : ℕ}
    (A : QubitMatrix n) (i j : Fin n)
    (hA : PolynomialNativeCleanGenerator G (skewOperator A)) :
    PolynomialNativeCleanGenerator G (skewOperator (A + exchangePorts A i j)) := by
  apply polynomial_skew_add A _ hA
  rw [exchangePorts_eq_place]
  exact polynomial_skew_place (Equiv.swap i j).toEmbedding A hA

/-- Two ordered copies sharing their entire tail are bracketed in the
actual larger physical register and pinned at the complete tail endpoint. -/
theorem polynomial_skew_commonTail {G : GateLibrary} {n : ℕ}
    (A : QubitMatrix (n + 1)) (i : Fin (n + 1)) (s : Bits n)
    (hA : PolynomialNativeCleanGenerator G (skewOperator A)) :
    PolynomialNativeCleanGenerator G
      (skewOperator (pinTail (hermitianBracket (firstOverlap A i) (secondOverlap A i)) s)) := by
  rw [pinTail_coordinates]
  apply polynomial_skew_computationalBlock
  rw [reindex_hermitianBracket, firstOverlap_coordinates, secondOverlap_coordinates]
  exact polynomial_skew_hermitianBracket _ _
    (polynomial_skew_place (firstPorts i) A hA)
    (polynomial_skew_place (secondPorts i) A hA)

/-- The two copies sharing one head use disjoint ordered tail registers.
The head pin is a full computational endpoint, not a normalized submatrix. -/
theorem polynomial_skew_commonHead {G : GateLibrary} {n : ℕ}
    (A : QubitMatrix (n + 1)) (i : Fin (n + 1)) (b : Bit)
    (hA : PolynomialNativeCleanGenerator G (skewOperator A)) :
    PolynomialNativeCleanGenerator G
      (skewOperator (pinHeadQubits
        (hermitianBracket (firstTailOverlap A i) (secondTailOverlap A i)) b)) := by
  rw [pinHeadQubits_coordinates]
  apply polynomial_skew_orderedCompression
  rw [reindex_hermitianBracket, firstTailOverlap_coordinates, secondTailOverlap_coordinates]
  exact polynomial_skew_hermitianBracket _ _
    (polynomial_skew_place (firstTailPorts i) A hA)
    (polynomial_skew_place (secondTailPorts i) A hA)

/-- Every finite transverse matrix recipe is sound for the actual native
polynomial clean-generator predicate, with all constructors realized. -/
theorem transverseMatrixRecipe_sound {G : GateLibrary} {m n : ℕ}
    {A : QubitMatrix m} {B : QubitMatrix n}
    (hA : PolynomialNativeCleanGenerator G (skewOperator A))
    (r : TransverseMatrixRecipe A B) :
    PolynomialNativeCleanGenerator G (skewOperator B) := by
  induction r with
  | initial => exact hA
  | scale c _ ih => exact polynomial_skew_scale c _ ih
  | exchangeAdd i j _ ih => exact polynomial_skew_exchangeAdd _ i j ih
  | commonTail i s _ ih => exact polynomial_skew_commonTail _ i s ih
  | commonHead i _ ih => exact polynomial_skew_commonHead _ i 0 ih

/-- The matrix-level transverse alternative now produces a genuine
polynomial family of positive native clean hopping circuits. -/
theorem polynomial_native_transverse_alternatives {G : GateLibrary} {n : ℕ}
    {A : QubitMatrix (n + 2)}
    (hT : ComputationalSlicing.IsTransverse A) (hH : A.conjTranspose = A) (hne : A ≠ 0)
    (hA : PolynomialNativeCleanGenerator G (skewOperator A)) :
    (∃ (c : ℝ) (P : UnaryMatrix), c ≠ 0 ∧ IsEquatorialAxis P ∧
      A = (c : ℂ) • PauliSamplingCoordinates.tensor (fun _ : Fin (n + 2) => P)) ∨
      PolynomialNativeCleanGenerator G (skewOperator DualRailHopping.hopping) := by
  rcases transverse_alternatives hT hH hne with haxis | hrecipe
  · exact Or.inl haxis
  · exact Or.inr (transverseMatrixRecipe_sound hA hrecipe)

end
end AdditiveDichotomyRebuild.NativeTransversePolynomialSoundness
