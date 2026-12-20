import AdditiveDichotomyRebuild.EncodedNativeLieControls
import AdditiveDichotomyRebuild.NativeEffectiveCleanControlPlacement
import AdditiveDichotomyRebuild.NativeEffectiveCleanControlBracket

/-! The fixed odd-Y Lie certificate on the literal six-rail code, with
actual bit-polynomial native clean programs for its physical controls. -/
namespace AdditiveDichotomyRebuild.NativeEffectiveDualRail

open GateSemantics PauliSamplingCoordinates
open DualRailHopping NativeFreshAncillaComposition NativeCleanBlockPlacement
open EncodedNativeLieControls EncodedInvariantCore OddYLieGeneration
open NativeEffectiveCleanControl BinaryDyadicFixedPrecision

noncomputable section
set_option maxHeartbeats 1800000

variable {G : GateLibrary}

private theorem place_hopping (hD : Generator G (skewOperator hopping))
    {n : ℕ} (p : Placement 2 n) :
    Generator G (skewOperator (place p hopping)) := by
  have hp := Generator.place p hD
  change Generator G (operatorPlacement p
    (Matrix.toEuclideanCLM (𝕜 := ℂ) (Complex.I • hopping))) at hp
  rw [operatorPlacement_matrix, NativeInversePlacement.place_smul] at hp
  exact hp

private theorem negHalf : fixedValue (-1) 1 = (-1 / 2 : ℝ) := by
  norm_num [fixedValue]

private theorem negQuarter : fixedValue (-1) 2 = (-1 / 4 : ℝ) := by
  norm_num [fixedValue]

theorem effective_physicalY (hD : Generator G (skewOperator hopping)) (i : Fin 3) :
    Generator G (skewOperator (physicalY i)) := by
  rw [physicalY, skewOperator_real_smul, ← negHalf]
  exact (place_hopping hD (railPair i)).scale (-1) 1

theorem effective_physicalZY (hD : Generator G (skewOperator hopping))
    (c t : Fin 3) (hct : c ≠ t) :
    Generator G (skewOperator (physicalZY c t hct)) := by
  have hL := place_hopping hD (port12.trans (controlWires c t hct))
  have hR := place_hopping hD (port23.trans (controlWires c t hct))
  rw [physicalZY_as_bracket, skewOperator_real_smul, skewOperator_bracket, ← negQuarter]
  exact (hL.bracket hR).scale (-1) 2

theorem effective_physicalXY (hD : Generator G (skewOperator hopping))
    (c t : Fin 3) (hct : c ≠ t) :
    Generator G (skewOperator (physicalXY c t hct)) := by
  rw [physicalXY, skewOperator_real_smul, skewOperator_bracket, ← negHalf]
  exact ((effective_physicalY hD c).bracket (effective_physicalZY hD c t hct)).scale (-1) 1

/-- The seed indices and their physical realization match the existing
certificate, including the order of the XY and ZY wires. -/
theorem effective_seed_realization (hD : Generator G (skewOperator hopping))
    (k : Fin 15) : ∃ P : QubitMatrix 6,
      Represents sixRailCode P (pauli (seedLabel k)) ∧ Generator G (skewOperator P) := by
  have hY (i : Fin 3) : ∃ P : QubitMatrix 6, Represents sixRailCode P (logicalY i) ∧
      Generator G (skewOperator P) :=
    ⟨physicalY i, physicalY_represents i, effective_physicalY hD i⟩
  have hZY (c t : Fin 3) (hct : c ≠ t) : ∃ P : QubitMatrix 6,
      Represents sixRailCode P (logicalZY c t) ∧ Generator G (skewOperator P) :=
    ⟨physicalZY c t hct, physicalZY_represents c t hct, effective_physicalZY hD c t hct⟩
  have hXY (c t : Fin 3) (hct : c ≠ t) : ∃ P : QubitMatrix 6,
      Represents sixRailCode P (logicalXY c t) ∧ Generator G (skewOperator P) :=
    ⟨physicalXY c t hct, physicalXY_represents c t hct, effective_physicalXY hD c t hct⟩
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

private theorem bracketScale_dyadic (j : Fin 13) :
    ∃ s : ℤ, fixedValue s 1 = bracketScale j := by
  have hp : fixedValue 1 1 = (1 / 2 : ℝ) := by norm_num [fixedValue]
  fin_cases j <;> first | exact ⟨1, hp⟩ | exact ⟨-1, negHalf⟩

/-- Every one of the checked 28 odd-Y labels is realized by an actual
effective generator using its existing dyadic bracket recipe. -/
theorem effective_odd_realization (hD : Generator G (skewOperator hopping))
    (k : Fin 28) : ∃ P : QubitMatrix 6,
      Represents sixRailCode P (pauli (oddLabel k)) ∧ Generator G (skewOperator P) := by
  by_cases hk : k.val < 15
  · exact effective_seed_realization hD ⟨k, hk⟩
  · let j : Fin 13 := ⟨k.val - 15, by omega⟩
    have hj : remainingIndex j = k := by
      apply Fin.ext
      dsimp [remainingIndex, j]
      omega
    obtain ⟨P, hP, hGP⟩ := effective_seed_realization hD (leftWitness j)
    obtain ⟨Q, hQ, hGQ⟩ := effective_seed_realization hD (rightWitness j)
    rw [← hj, bracket_certificate]
    refine ⟨bracketScale j • bracket P Q,
      (Represents.hermitian_bracket hP hQ).real_smul _, ?_⟩
    obtain ⟨s, hs⟩ := bracketScale_dyadic j
    rw [skewOperator_real_smul, skewOperator_bracket, ← hs]
    exact (hGP.bracket hGQ).scale s 1

end
end AdditiveDichotomyRebuild.NativeEffectiveDualRail
