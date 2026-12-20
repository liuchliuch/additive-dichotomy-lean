import AdditiveDichotomyRebuild.NativeOrderedCompressionCoordinates
import AdditiveDichotomyRebuild.NativePolynomialCleanCompression
import AdditiveDichotomyRebuild.EncodedDualRailControls

/-!
# Polynomial native clean control under arbitrary ordered compression

Every ordered retained register and every complete computational endpoint
are reduced by a constructed physical wire permutation to the contiguous
native compression theorem. No external coordinate certificate is supplied.
-/
namespace AdditiveDichotomyRebuild.NativePolynomialOrderedCompression

open GateSemantics WeakCompressionBounds NativeFreshAncillaComposition
open NativePolynomialCleanControl NativeCleanBlockPlacement NativeInversePlacement
open NativePolynomialCleanCompression NativeOrderedCompressionCoordinates
open HomogeneousPowerActivation ComputationalSlicing EncodedNativeLieControls

noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- A contiguous complete block is itself a polynomial native clean generator. -/
theorem polynomial_native_computationalBlock {G : GateLibrary} {n q : ℕ}
    (a : Bits q) (A : QubitMatrix (n + q))
    (hA : PolynomialNativeCleanGenerator G (Matrix.toEuclideanCLM (𝕜 := ℂ) A)) :
    PolynomialNativeCleanGenerator G
      (Matrix.toEuclideanCLM (𝕜 := ℂ) (computationalBlock (splitMatrix A) a)) := by
  have h := polynomialNativeCleanGenerator_compression a hA
  rwa [operatorSplitEquiv_toEuclideanCLM, compression_eq_computationalBlock] at h

/-- Contiguous compression in the actual Hermitian-to-skew convention. -/
theorem polynomial_skew_computationalBlock {G : GateLibrary} {n q : ℕ}
    (a : Bits q) (A : QubitMatrix (n + q))
    (hA : PolynomialNativeCleanGenerator G (skewOperator A)) :
    PolynomialNativeCleanGenerator G (skewOperator (computationalBlock (splitMatrix A) a)) :=
  polynomial_native_computationalBlock a (Complex.I • A) hA

/-- Polynomial clean families are closed under every actual ordered
computational compression, including empty retained or pinned registers. -/
theorem polynomial_native_orderedCompression {G : GateLibrary} {k n : ℕ}
    (p : Placement k n) (z : Bits n) (A : QubitMatrix n)
    (hA : PolynomialNativeCleanGenerator G (Matrix.toEuclideanCLM (𝕜 := ℂ) A)) :
    PolynomialNativeCleanGenerator G
      (Matrix.toEuclideanCLM (𝕜 := ℂ) (orderedCompression p z A)) := by
  have hp := polynomial_native_place (coordinateWires p).toEmbedding A hA
  have hc := polynomialNativeCleanGenerator_compression (completeEndpoint p z) hp
  rw [operatorSplitEquiv_toEuclideanCLM, compression_eq_computationalBlock] at hc
  rw [orderedCompression_eq_computationalBlock]
  exact hc

/-- The retained finite-set enumeration is an actual ordered placement. -/
theorem polynomial_native_computationalSlice {G : GateLibrary} {n : ℕ}
    (A : QubitMatrix n) (s : Finset (Fin n)) (z : Bits n)
    (hA : PolynomialNativeCleanGenerator G (Matrix.toEuclideanCLM (𝕜 := ℂ) A)) :
    PolynomialNativeCleanGenerator G
      (Matrix.toEuclideanCLM (𝕜 := ℂ) (computationalSlice A s z)) := by
  rw [computationalSlice_eq_orderedCompression]
  exact polynomial_native_orderedCompression (slicePlacement s) z A hA

/-- The same theorem in the manuscript's Hermitian-generator convention iA. -/
theorem polynomial_skew_orderedCompression {G : GateLibrary} {k n : ℕ}
    (p : Placement k n) (z : Bits n) (A : QubitMatrix n)
    (hA : PolynomialNativeCleanGenerator G (skewOperator A)) :
    PolynomialNativeCleanGenerator G (skewOperator (orderedCompression p z A)) := by
  exact polynomial_native_orderedCompression p z (Complex.I • A) hA

theorem polynomial_skew_computationalSlice {G : GateLibrary} {n : ℕ}
    (A : QubitMatrix n) (s : Finset (Fin n)) (z : Bits n)
    (hA : PolynomialNativeCleanGenerator G (skewOperator A)) :
    PolynomialNativeCleanGenerator G (skewOperator (computationalSlice A s z)) := by
  rw [computationalSlice_eq_orderedCompression]
  exact polynomial_skew_orderedCompression (slicePlacement s) z A hA

/-- Ordered native placement transports the literal Hermitian generator. -/
theorem polynomial_skew_place {G : GateLibrary} {k n : ℕ}
    (p : Placement k n) (A : QubitMatrix k)
    (hA : PolynomialNativeCleanGenerator G (skewOperator A)) :
    PolynomialNativeCleanGenerator G (skewOperator (place p A)) := by
  have h := polynomial_native_place p (Complex.I • A) hA
  simpa only [place_smul, skewOperator] using h

/-- Real scaling retains the same native circuits with rescaled time. -/
theorem polynomial_skew_scale {G : GateLibrary} {n : ℕ}
    (c : ℝ) (A : QubitMatrix n)
    (hA : PolynomialNativeCleanGenerator G (skewOperator A)) :
    PolynomialNativeCleanGenerator G (skewOperator ((c : ℂ) • A)) := by
  change PolynomialNativeCleanGenerator G (skewOperator (c • A))
  rw [skewOperator_real_smul]
  exact hA.smul c

theorem polynomial_skew_add {G : GateLibrary} {n : ℕ}
    (A B : QubitMatrix n)
    (hA : PolynomialNativeCleanGenerator G (skewOperator A))
    (hB : PolynomialNativeCleanGenerator G (skewOperator B)) :
    PolynomialNativeCleanGenerator G (skewOperator (A + B)) := by
  rw [skewOperator_add]
  exact hA.add hB

/-- The sign of the Hermitian bracket agrees exactly with the skew-operator
Lie bracket; no phase or factor is dropped. -/
theorem polynomial_skew_hermitianBracket {G : GateLibrary} {n : ℕ}
    (A B : QubitMatrix n)
    (hA : PolynomialNativeCleanGenerator G (skewOperator A))
    (hB : PolynomialNativeCleanGenerator G (skewOperator B)) :
    PolynomialNativeCleanGenerator G
      (skewOperator (TransverseControlReduction.hermitianBracket A B)) := by
  change PolynomialNativeCleanGenerator G (skewOperator (DualRailHopping.bracket A B))
  rw [skewOperator_bracket]
  exact hA.bracket hB

end
end AdditiveDichotomyRebuild.NativePolynomialOrderedCompression
