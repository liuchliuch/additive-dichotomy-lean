import AdditiveDichotomyRebuild.EncodedDualRailControls
import AdditiveDichotomyRebuild.NativeEndpointLeakage
import AdditiveDichotomyRebuild.OddYLieBasis

/-!
# Interpreting the odd-Y certificate by native six-rail controls

The concrete seed controls are derived in EncodedDualRailControls. This
module interprets Generated, applies the actual real skew basis certificate,
and derives both selected-endpoint and full-circuit approximation families.
Polynomial mathematical word counts are not classical BitPolyTime bounds.
-/
namespace AdditiveDichotomyRebuild.EncodedNativeLieControls
open GateSemantics PauliSamplingCoordinates DualRailHopping DualRailEncodedControls
  EncodedInvariantCore OddYLieGeneration WeakCompressionBounds
  NativePolynomialCleanControl NativeCleanBlockPlacement
open OneSitePauliAlgebra (pauliX pauliY pauliZ)
open scoped BigOperators Matrix
noncomputable section
set_option maxHeartbeats 1200000
variable {G : GateLibrary}

/-- The seed enumeration is the exact ordered one used by OddYLieGeneration. -/
def logicalSeed : Fin 15 → QubitMatrix 3 :=
  ![logicalY 0, logicalY 1, logicalY 2,
    logicalXY 0 1, logicalZY 0 1, logicalXY 0 2, logicalZY 0 2,
    logicalXY 1 0, logicalZY 1 0, logicalXY 1 2, logicalZY 1 2,
    logicalXY 2 0, logicalZY 2 0, logicalXY 2 1, logicalZY 2 1]

theorem logicalSeed_eq (k : Fin 15) : logicalSeed k = pauli (seedLabel k) := by
  fin_cases k <;> dsimp [logicalSeed, logicalY, logicalXY, logicalZY, pauli]
  all_goals
    congr 1
    funext j
    fin_cases j <;> rfl

/-- All fifteen seeds are derived from D, including their literal six-rail
native clean families. The logical seed family is not a synthesis premise. -/
theorem seed_realization (hD : PolynomialNativeCleanGenerator G (skewOperator hopping))
    (k : Fin 15) : ∃ P : QubitMatrix 6,
      Represents sixRailCode P (pauli (seedLabel k)) ∧
      PolynomialNativeCleanGenerator G (skewOperator P) := by
  have hY (i : Fin 3) : ∃ P : QubitMatrix 6, Represents sixRailCode P (logicalY i) ∧
      PolynomialNativeCleanGenerator G (skewOperator P) :=
    ⟨physicalY i, physicalY_represents i, native_physicalY hD i⟩
  have hZY (c t : Fin 3) (hct : c ≠ t) : ∃ P : QubitMatrix 6,
      Represents sixRailCode P (logicalZY c t) ∧
      PolynomialNativeCleanGenerator G (skewOperator P) :=
    ⟨physicalZY c t hct, physicalZY_represents c t hct, native_physicalZY hD c t hct⟩
  have hXY (c t : Fin 3) (hct : c ≠ t) : ∃ P : QubitMatrix 6,
      Represents sixRailCode P (logicalXY c t) ∧
      PolynomialNativeCleanGenerator G (skewOperator P) :=
    ⟨physicalXY c t hct, physicalXY_represents c t hct, native_physicalXY hD c t hct⟩
  rw [← logicalSeed_eq k]
  fin_cases k
  · exact hY 0
  · exact hY 1
  · exact hY 2
  · exact hXY 0 1 (by decide)
  · exact hZY 0 1 (by decide)
  · exact hXY 0 2 (by decide)
  · exact hZY 0 2 (by decide)
  · exact hXY 1 0 (by decide)
  · exact hZY 1 0 (by decide)
  · exact hXY 1 2 (by decide)
  · exact hZY 1 2 (by decide)
  · exact hXY 2 0 (by decide)
  · exact hZY 2 0 (by decide)
  · exact hXY 2 1 (by decide)
  · exact hZY 2 1 (by decide)

/-- Interpretation of the checked inductive Lie certificate by physical
six-rail matrices, preserving the code and possessing positive native words. -/
theorem generated_realization (hD : PolynomialNativeCleanGenerator G (skewOperator hopping))
    {A : QubitMatrix 3} (hA : Generated A) : ∃ P : QubitMatrix 6,
      Represents sixRailCode P A ∧ PolynomialNativeCleanGenerator G (skewOperator P) := by
  induction hA with
  | seed k => exact seed_realization hD k
  | smul r h ih =>
      obtain ⟨P, hP, hn⟩ := ih
      refine ⟨r • P, hP.real_smul r, ?_⟩
      rw [skewOperator_real_smul]
      exact hn.smul r
  | add hA hB ihA ihB =>
      obtain ⟨P, hP, hnP⟩ := ihA
      obtain ⟨Q, hQ, hnQ⟩ := ihB
      refine ⟨P + Q, hP.add hQ, ?_⟩
      rw [skewOperator_add]
      exact hnP.add hnQ
  | bracket hA hB ihA ihB =>
      obtain ⟨P, hP, hnP⟩ := ihA
      obtain ⟨Q, hQ, hnQ⟩ := ihB
      refine ⟨bracket P Q, Represents.hermitian_bracket hP hQ, ?_⟩
      rw [skewOperator_bracket]
      exact hnP.bracket hnQ

/-- Every literal real 8-by-8 skew matrix has a physical six-rail generator
with a polynomial mathematical native clean family. This is not BitPolyTime. -/
theorem every_real_skew_realization
    (hD : PolynomialNativeCleanGenerator G (skewOperator hopping))
    (A : PauliRealSkewCore.RealQubitMatrix 3) (hA : A ∈ PauliRealSkewCore.realSkew 3) :
    ∃ P : QubitMatrix 6, Represents sixRailCode P (PauliRealSkewCore.complexify A) ∧
      PolynomialNativeCleanGenerator G (Matrix.toEuclideanCLM (𝕜 := ℂ) P) := by
  obtain ⟨H, hH, hn⟩ := generated_realization hD (OddYLieBasis.every_real_skew_generated A hA)
  refine ⟨Complex.I • H, ?_, hn⟩
  convert hH.smul Complex.I using 1
  simp [smul_smul]


/-- Actual positive native endpoint blocks approximate every encoded skew
flow with polynomial gate and fresh-ancilla counts. At the specified
complete auxiliary endpoint the entire six-rail data-output error controls
out-of-code data and in-code error, with one retained phase. Other auxiliary
outputs are not bounded by this statement. The constants describe a
mathematical family and assert no classical runtime. -/
theorem every_real_skew_clean_family
    (hD : PolynomialNativeCleanGenerator G (skewOperator hopping))
    (A : PauliRealSkewCore.RealQubitMatrix 3) (hA : A ∈ PauliRealSkewCore.realSkew 3)
    (T : ℝ) (hT : 0 ≤ T) : ∃ C d : ℕ,
    ∀ t : ℝ, |t| ≤ T → ∀ k : ℕ, 0 < k →
    ∃ (u : NativeFreshAncillaComposition.NativeBlock G 6) (ζ : ℂ), ‖ζ‖ = 1 ∧
      (∀ v : Hilbert (Bits 3),
        ‖u.operator (EncodedInvariantFlow.encodingIsometry sixRailCode v) -
          ζ • EncodedInvariantFlow.encodingIsometry sixRailCode
            (NormedSpace.exp (t • Matrix.toEuclideanCLM (𝕜 := ℂ) (PauliRealSkewCore.complexify A)) v)‖ ≤
              (1 / (k : ℝ)) * ‖v‖) ∧
      u.length ≤ C * k ^ d ∧ u.auxiliary ≤ C * k ^ d := by
  obtain ⟨P, hP, hn⟩ := every_real_skew_realization hD A hA
  obtain ⟨C, d, hF⟩ := hn.2 T hT
  refine ⟨C, d, ?_⟩
  intro t ht k hk
  obtain ⟨u, hu, hl, ha⟩ := hF t ht k hk
  obtain ⟨ζ, hζ, he⟩ := EncodedInvariantFlow.encoded_endpoint_error
    sixRailCode u P (PauliRealSkewCore.complexify A) hP t (1 / (k : ℝ)) hu
  exact ⟨u, ζ, hζ, he, hl, ha⟩

/-- Stronger full-circuit realization, including every auxiliary output.
The squared endpoint precision in polynomial_full_output_family converts
the sqrt(2ε) bound to 1/k, with polynomial native-gate and auxiliary counts.
There is no postselection and the same common scalar phase is retained. -/
theorem every_real_skew_full_family
    (hD : PolynomialNativeCleanGenerator G (skewOperator hopping))
    (A : PauliRealSkewCore.RealQubitMatrix 3) (hA : A ∈ PauliRealSkewCore.realSkew 3)
    (T : ℝ) (hT : 0 ≤ T) : ∃ C d : ℕ,
    ∀ t : ℝ, |t| ≤ T → ∀ k : ℕ, 0 < k →
    ∃ (u : NativeFreshAncillaComposition.NativeBlock G 6) (ζ : ℂ), ‖ζ‖ = 1 ∧
      (∀ v : Hilbert (Bits 3),
        ‖NativeEndpointLeakage.fullOperator u
            (computationalEmbedding u.input (EncodedInvariantFlow.encodingIsometry sixRailCode v)) -
          ζ • computationalEmbedding u.output (EncodedInvariantFlow.encodingIsometry sixRailCode
            (NormedSpace.exp (t • Matrix.toEuclideanCLM (𝕜 := ℂ)
              (PauliRealSkewCore.complexify A)) v))‖ ≤ (1 / (k : ℝ)) * ‖v‖) ∧
      u.length ≤ C * k ^ d ∧ u.auxiliary ≤ C * k ^ d := by
  obtain ⟨P, hP, hn⟩ := every_real_skew_realization hD A hA
  obtain ⟨C, d, hF⟩ := NativeEndpointLeakage.polynomial_full_output_family
    (Matrix.toEuclideanCLM (𝕜 := ℂ) P) hn T hT
  refine ⟨C, d, ?_⟩
  intro t ht k hk
  obtain ⟨u, ζ, hζ, he, hl, ha⟩ := hF t ht k hk
  refine ⟨u, ζ, hζ, ?_, hl, ha⟩
  intro v
  have hflow := congrArg (fun L : Hilbert (Bits 3) →L[ℂ] Hilbert (Bits 6) => L v)
    (EncodedInvariantFlow.represented_flow hP t)
  change NormedSpace.exp (t • Matrix.toEuclideanCLM (𝕜 := ℂ) P)
      (EncodedInvariantFlow.encodingIsometry sixRailCode v) =
    EncodedInvariantFlow.encodingIsometry sixRailCode
      (NormedSpace.exp (t • Matrix.toEuclideanCLM (𝕜 := ℂ)
        (PauliRealSkewCore.complexify A)) v) at hflow
  have h := he (EncodedInvariantFlow.encodingIsometry sixRailCode v)
  rwa [hflow, (EncodedInvariantFlow.encodingIsometry sixRailCode).norm_map] at h

end
end AdditiveDichotomyRebuild.EncodedNativeLieControls
