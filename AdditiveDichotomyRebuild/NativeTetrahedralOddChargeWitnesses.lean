import AdditiveDichotomyRebuild.NativeTetrahedralOddChargeDegrees
import AdditiveDichotomyRebuild.NativeCyclicWeilClassifiedSector

/-! The projective socles and their original ordinary moment witnesses
at common good odd physical widths. -/
namespace AdditiveDichotomyRebuild.NativeTetrahedral

open GateSemantics ProjectiveTower UnarySymmetryGroups HomogeneousRayReflection TensorSquareReduction
open NativeCyclicChargeNormalizer NativeDihedralSocleExtraction NativeBellCharacterBridge
open NativeFiniteLocalMomentDegreesWithPairing SparseDensityLimits SparseWidthSeparation Filter

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1850000

/-- One genuine odd physical charge, with its original matrix data
retained on the corresponding even logical rank. -/
structure OddChargeWeilWitness (F : Type) [Field F] (G : GateLibrary) (m : ℕ)
    (hn : Odd (m+1)) (hG : ∀ g, Fixed (G.matrix g)) (ζ : ℂ) [Fintype (widthGroup G (m+1))] where
  projectiveCore : ClassifiedSector F
    (NativeWeilFusionCapacity.projectivize
      (MultiplicityBellForms.representation (oddLogicalActualChargeUnitary G hn hG ζ))) m
  identity : ζ=1 → Nonempty (CyclicMomentThreeSocle (oddLogicalActualChargeUnitary G hn hG ζ) m)
  nonidentity : ζ≠1 →
    FiniteMoment.fourthMoment (fun g => (oddLogicalActualChargeUnitary G hn hG ζ g).val)=2 ∧
    Nonempty (CyclicMomentTwoSocle (oddLogicalActualChargeUnitary G hn hG ζ) m)
  bell : ζ=1 → Nonempty (NativeBellForm G)

/-- The actual moment witnesses at all three charges are available on
the same good odd width. -/
theorem eventually_oddCharge_weil_witnesses (G : GateLibrary) {cutoff : ℕ}
    (remaining : LocalAlmostSimpleRemainingAbove cutoff)
    {F : Type} [Field F] [Finite F] (hF : Nat.card F=4)
    (hf : AllWidthsProjectivelyFinite G) (hp : ¬ SatisfiesProductCondition G)
    (hm : ¬ SatisfiesMonomialCondition G) (hexact : HasExactUnaryCharacters G)
    (hno : homogeneousRaySet G=∅) (hG : ∀ g, Fixed (G.matrix g))
    (hA : H G≤binaryTetrahedralGroup.map projectivize) :
    HasNaturalDensityZero (cyclicDegreeExceptions ∅) ∧
      ∀ᶠ m in atTop, Even m → m∉cyclicDegreeExceptions ∅ →
        ∀ (hn : Odd (m+1)) [Fintype (widthGroup G (m+1))] (ζ : ℂ), ζ^3=1 →
          Nonempty (OddChargeWeilWitness F G m hn hG ζ) := by
  let B := max cutoff finiteMomentSocleCutoff
  have hB : 5≤B :=
    (show 5≤finiteMomentSocleCutoff by unfold finiteMomentSocleCutoff; omega).trans (le_max_right _ _)
  let hLocal := local_fourth_moment_classification_of_almostSimple hB
    (local_almostSimple_moment_classification_of_remaining remaining)
  obtain ⟨hz,hMoment⟩ := eventually_oddCharge_binary_moments G hLocal hf hp hm hexact hno hG hA
  have hLarge := (eventually_cyclic_only_binary ∅ (by simp) (B:ℝ)).2
  refine ⟨hz,?_⟩
  filter_upwards [hMoment,hLarge,eventually_ge_atTop 6] with m hM hSize hmin
  intro he hGood hn _ ζ hζ
  let σ := oddLogicalActualChargeUnitary G hn hG ζ
  have hd := oddLogicalChargeDegree_eq_cyclicDegree hn hζ
  obtain ⟨_,hAlt,hM,hForm,_⟩ := hM he hGood hn ζ hζ
  by_cases h1 : ζ=1
  · obtain ⟨hForm,hBell⟩ := hForm h1
    obtain ⟨hBound,hNoTwo⟩ := hSize hGood true
    have hDegree : (oddLogicalChargeDegree hn ζ : ℝ) = cyclicDegree true m := by
      rw [hd]
      simp only [h1, decide_true]
    obtain ⟨W⟩ := cyclic_moment_three_socle remaining hmin he hGood
      hDegree hBound hNoTwo σ hAlt hForm
    obtain ⟨C⟩ := W.classified hF
    exact ⟨⟨C,fun _ => ⟨W⟩,fun h => (h h1).elim,fun _ => hBell⟩⟩
  · obtain ⟨hBound,hNoTwo⟩ := hSize hGood false
    have hTwo : FiniteMoment.fourthMoment (fun g => (σ g).val)=2 := by simpa [h1] using hM
    obtain ⟨W⟩ := cyclic_moment_two_socle remaining hmin he hGood
      (by simpa [h1] using hd) hBound hNoTwo σ hAlt hTwo
    obtain ⟨C⟩ := W.classified hF hTwo
    exact ⟨⟨C,fun h => (h1 h).elim,fun _ => ⟨hTwo,⟨W⟩⟩,fun h => (h1 h).elim⟩⟩

end
end AdditiveDichotomyRebuild.NativeTetrahedral
