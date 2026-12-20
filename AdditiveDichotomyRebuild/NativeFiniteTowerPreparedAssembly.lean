import AdditiveDichotomyRebuild.NativeResidualBulkNumericFromMoments
import AdditiveDichotomyRebuild.NativeTrivialUnaryRankThreeCatalogue
import AdditiveDichotomyRebuild.NativeFiniteLocalMomentCatalogue
import AdditiveDichotomyRebuild.NativeFiniteTowerActualC2Reduction
import AdditiveDichotomyRebuild.NativeFiniteTowerC3ProjectiveGraph
import AdditiveDichotomyRebuild.NativeCyclicActualChargeClassification
import AdditiveDichotomyRebuild.NativeCyclicWeilRigidityFromMoments
import AdditiveDichotomyRebuild.NativeFiniteTowerActualA4Reduction
import AdditiveDichotomyRebuild.NativeTetrahedralAlignmentFromMoments
import AdditiveDichotomyRebuild.NativeFiniteTowerActualV4Reduction
import AdditiveDichotomyRebuild.NativeDihedralFromLocalMomentRemainder

/-! The prepared physical tower, the residual multiplicity argument,
and the local group-theoretic branches of the finite rigidity proof. -/
namespace AdditiveDichotomyRebuild.NativeFiniteTowerPreparedAssembly

open GateSemantics ProjectiveTower TensorSquareReduction UnarySymmetryGroups
open UnaryCharacterExactification HomogeneousRayReflection FiniteTowerPreparation
open NativeBulkMultiplicityRigidity NativeFiniteLocalMomentDegreesWithPairing
open NativeResidualBulkNumericFromMoments NativeResidualProductRayAssembly
open NativeFiniteTowerStructuralAssembly NativeFiniteTowerActualC2Reduction
open NativeFiniteTowerActualC3Reduction
open NativeCyclicActualGauge
open NativeFiniteTowerActualA4Reduction
open NativeFiniteTowerActualV4Reduction
open NativeTrivialUnaryRigidity NativeFullWidthProjectivePauli
open NativeBellCharacterBridge NativeParitySubdirect NativeDihedralSocleExtraction
open NativeFiniteFourthMomentAlmostSimple
open CFSG.Blueprint
open CFSG.LocalAnalysis.ComponentInitial (SchreierFor)

noncomputable section
set_option backward.isDefEq.respectTransparency false

local instance : DecidableEq (GaloisField 2 2) := Classical.decEq _

private theorem local_moment_remaining_at_larger_cutoff {a b : ℕ} (hab : a ≤ b)
    (C : LocalAlmostSimpleRemainingAbove a) : LocalAlmostSimpleRemainingAbove b := by
  constructor
  · intro G ι _ _ _ _ ρ hρ hd hAlt hm A H hU
    exact C.unitary ρ hρ (hab.trans hd) hAlt hm A H hU
  · intro G ι _ _ _ _ ρ hρ hd hAlt hm T hT hPr A H hU
    exact C.form ρ hρ (hab.trans hd) hAlt hm T hT hPr A H hU

/-- The remaining group classifications on the two full physical moment
images at dyadic widths. -/
structure FullWidthDesignClassifications (G : GateLibrary) where
  cutoff : ℕ
  unitary : ∀ (n : ℕ) [Fintype (widthGroup G n)], cutoff ≤ n → (∃ a : ℕ, n = 2^a) →
    FiniteMoment.fourthMoment (fun g => (widthUnitaryRepresentation G n g).val) = 2 →
    NoPhysicalUnitaryAlmostSimple G n
  formBlock : ∀ (n : ℕ) [Fintype (widthGroup G n)], cutoff ≤ n → (∃ a : ℕ, n = 2^a) →
    PhysicalOrthogonalDesign G n → PhysicalDesignCore G n
  formAmbient : ∀ (n : ℕ) [Fintype (widthGroup G n)], cutoff ≤ n → (∃ a : ℕ, n = 2^a) →
    PhysicalOrthogonalDesign G n → HasLiteralPauliSystem n (physicalUnits G n)

/-- Both fourth-moment branches use one remaining complex socle
classification. The Bell block additionally uses the actual binary
rank-three classification. -/
def FullWidthDesignClassifications.ofRemaining
    {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] (hF : Fintype.card F = 4)
    {C₀ C₁ : ℕ} (remaining : DyadicRemainingSoclesExcluded C₀) (models : FullWidthRankThreeModels F C₁)
    (G : GateLibrary) : FullWidthDesignClassifications G where
  cutoff := max (dyadicSocleCutoff C₀) C₁
  unitary n _ hn _ hm := by
    have hDy : dyadicSocleCutoff C₀ ≤ n := (le_max_left _ _).trans hn
    exact no_dyadic_ordinary_almostSimple_of_remaining remaining hDy
      (widthUnitaryRepresentation G n) (by simp [Bits,Bit])
      (fullWidthUnitary_bigWireAlternating G (wireAlternatingCutoff_le_of_dyadicSocleCutoff hDy)
        (by unfold dyadicSocleCutoff at hDy; omega)) hm
  formBlock n _ hn hp h := physicalDesignCore_of_orthogonal_design_of_remaining hF remaining models
    ((le_max_left _ _).trans hn) ((le_max_right _ _).trans hn) G hp h
  formAmbient n _ hn _ h := physical_orthogonal_design_literal_pauli_of_remaining remaining
    ((le_max_left _ _).trans hn) G h

/-- Original physical width preparation and all six branches. The
numerical conclusions use only the local classification on actual
finite moment images with their represented projective pairing. -/
private theorem finite_tower_rigidity_of_prepared_residuals
    (classify : ∀ (N : Type) [Group N] [Finite N] [IsSimpleGroup N], Catalog N)
    (schreier : SchreierFor Catalog)
    {remainingDegreeCutoff : ℕ}
    (remaining : RemainingLieMomentCasesAbove remainingDegreeCutoff)
    (cyclic : CubicGraphWeilSupplier (GaloisField.card 2 2 (by decide)))
    (tetrahedral : ∀ (G : GateLibrary), AllWidthsProjectivelyFinite G →
      ¬ SatisfiesProductCondition G → ¬ SatisfiesMonomialCondition G →
      homogeneousRaySet G = ∅ → (K (preparedLibrary G) ≃* alternatingGroup (Fin 4)) →
      SatisfiesCliffordCondition (preparedLibrary G)) :
    FiniteTowerRigidityTarget := by
  intro G hf
  by_cases hp : SatisfiesProductCondition G
  · exact Or.inl hp
  by_cases hm : SatisfiesMonomialCondition G
  · exact Or.inr (Or.inl hm)
  let J := preparedLibrary G
  let hfJ := preparedFinite G hf
  let hmJ := preparedNonmonomial G hm
  let heJ := preparedLibrary_hasExactUnaryCharacters G
  have hpJ : ¬ SatisfiesProductCondition J := by
    intro h
    exact hp ((TensorProductReflection.satisfiesProductCondition_tensorSquareLibrary_iff G).mp
      ((NativePhaseReflection.satisfiesProductCondition_normalizedLibrary_iff _).mp h))
  let κ := Real.log 2 / 2
  have hlog := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hκ0 : 0 < κ := by dsimp [κ]; linarith
  have hκ2 : κ < Real.log 2 := by dsimp [κ]; linarith
  let remainingMoments := local_almostSimple_remaining_of_catalogue classify remaining
  let degreeCutoff := max remainingDegreeCutoff finiteMomentSocleCutoff
  have hDegree : 5 ≤ degreeCutoff :=
    (show 5 ≤ finiteMomentSocleCutoff by unfold finiteMomentSocleCutoff; omega).trans (le_max_right _ _)
  have moments : LocalAlmostSimpleMomentClassificationAbove degreeCutoff :=
    local_almostSimple_moment_classification_of_remaining remainingMoments
  have hRemaining : DyadicRemainingSoclesExcluded (max degreeCutoff 4) :=
    DyadicRemainingSoclesExcluded.of_local_moment_classification moments
  obtain ⟨P,hP,hNumeric⟩ := prepared_residual_bulk_numeric_of_local_moment_classification_above
    (local_fourth_moment_classification_of_almostSimple hDegree moments) G hf hp hm κ hκ0 hκ2
  obtain ⟨hnoJ,horder⟩ := residual_invariants_of_bulk_numeric J hfJ hmJ heJ κ hκ0 hκ2
    P hP (max (degreeCutoff : ℝ) 1333) hNumeric
  have hno : homogeneousRaySet G = ∅ := (homogeneousRaySet_preparedLibrary G).symm.trans hnoJ
  apply (inStructuralUnion_preparedLibrary_iff G).mp
  refine Or.inr (Or.inr ?_)
  rcases residual_exact_unary_group_models J hfJ hmJ horder with he | hModel | hModel | hModel | hModel | hModel
  · have hF : Fintype.card (GaloisField 2 2) = 4 := by
      rw [← Nat.card_eq_fintype_card]
      exact GaloisField.card 2 2 (by decide)
    let C := FullWidthDesignClassifications.ofRemaining hF hRemaining
      (fullWidthRankThreeModels_of_catalogue hF classify) J
    exact library_clifford_of_trivial_unary_of_actual_design_classification J hfJ
      (prepared_widthGroup_finite G hf) hpJ hmJ heJ he hnoJ C.cutoff
      classify C.unitary C.formBlock C.formAmbient
  · obtain ⟨e⟩ := hModel
    have hOne : ∀ (J : GateLibrary), AllWidthsProjectivelyFinite J →
        ¬ SatisfiesProductCondition J → ¬ SatisfiesMonomialCondition J →
        HasExactUnaryCharacters J → homogeneousRaySet J = ∅ → OneAxisCommutes J →
        OneAxisSymmetries J → OneAxisResidualClassification J :=
      fun J _ _ _ _ _ _ _ =>
        (OneAxisResidualSocleExclusions.ofDyadicRemaining hRemaining J).withSchreier classify schreier
    exact clifford_of_actual_residual_c2 classify hOne J hfJ
      (prepared_widthGroup_finite G hf) hpJ hmJ heJ hnoJ e
  · obtain ⟨e⟩ := hModel
    exact prepared_clifford_of_actual_residual_c3 (GaloisField.card 2 2 (by decide)) cyclic G hf hp hm hno e
  · obtain ⟨e⟩ := hModel
    exact prepared_clifford_of_actual_residual_v4_of_remaining classify hRemaining G hf hp hm hno e
  · obtain ⟨e⟩ := hModel
    let a : K J = H G := (K_eq_H_preparedLibrary G).trans (H_preparedLibrary G)
    let e₀ : H G ≃* D3Perm := (MulEquiv.subgroupCongr a.symm).trans e
    exact (no_native_dihedral_of_local_moment_remainder remainingMoments
      (GaloisField.card 2 2 (by decide)) G hf hm hp hno e₀).elim
  · obtain ⟨e⟩ := hModel
    exact tetrahedral G hf hp hm hno e

theorem finite_tower_rigidity_of_prepared_ordinary_classifications
    (classify : ∀ (N : Type) [Group N] [Finite N] [IsSimpleGroup N], Catalog N)
    (schreier : SchreierFor Catalog)
    {remainingDegreeCutoff : ℕ} (remaining : RemainingLieMomentCasesAbove remainingDegreeCutoff)
    (cyclic : CubicGraphWeilSupplier (GaloisField.card 2 2 (by decide)))
    (tetrahedral : TetrahedralNativeWeilSupplier) :
    FiniteTowerRigidityTarget :=
  finite_tower_rigidity_of_prepared_residuals classify schreier remaining cyclic
    (prepared_clifford_of_actual_residual_a4 tetrahedral)

theorem finite_tower_rigidity_of_prepared_classifications
    (classify : ∀ (N : Type) [Group N] [Finite N] [IsSimpleGroup N], Catalog N)
    (schreier : SchreierFor Catalog)
    {remainingDegreeCutoff : ℕ} (remaining : RemainingLieMomentCasesAbove remainingDegreeCutoff)
    (cyclic : CubicProjectiveGraphWeilSupplier (GaloisField.card 2 2 (by decide)))
    (tetrahedral : TetrahedralNativeWeilSupplier) :
    FiniteTowerRigidityTarget :=
  finite_tower_rigidity_of_prepared_ordinary_classifications classify schreier remaining
    cyclic.toOrdinary tetrahedral

/-- The cyclic graph is derived inside the actual prepared tower.
The cyclic Weil input compares its three charge actions after fusion. -/
theorem finite_tower_rigidity_of_remaining_weil_comparisons
    (classify : ∀ (N : Type) [Group N] [Finite N] [IsSimpleGroup N], Catalog N)
    (schreier : SchreierFor Catalog)
    {remainingDegreeCutoff : ℕ} (remaining : RemainingLieMomentCasesAbove remainingDegreeCutoff)
    (cyclic : CubicChargeComparisonSupplier (GaloisField.card 2 2 (by decide)))
    (tetrahedral : TetrahedralNativeWeilSupplier) :
    FiniteTowerRigidityTarget := by
  let cutoff := max remainingDegreeCutoff finiteMomentSocleCutoff
  have h0 : 5 ≤ finiteMomentSocleCutoff := by
    unfold finiteMomentSocleCutoff
    exact (show 5 ≤ (2:ℕ)^78 by decide).trans ((le_max_left _ _).trans (Nat.le_succ _))
  have hc : 5 ≤ cutoff := h0.trans (le_max_right _ _)
  exact finite_tower_rigidity_of_prepared_ordinary_classifications classify schreier remaining
    (cubicGraphWeilSupplier_of_moments_and_charge_comparison hc
      (local_moment_remaining_at_larger_cutoff (le_max_left _ _)
        (local_almostSimple_remaining_of_catalogue classify remaining)) (GaloisField.card 2 2 (by decide))
      cyclic) tetrahedral

/-- The cyclic branch is supplied by the same actual local moments
used for all other residual groups. -/
theorem finite_tower_rigidity_of_remaining_tetrahedral_alignment
    (classify : ∀ (N : Type) [Group N] [Finite N] [IsSimpleGroup N], Catalog N)
    (schreier : SchreierFor Catalog)
    {remainingDegreeCutoff : ℕ} (remaining : RemainingLieMomentCasesAbove remainingDegreeCutoff)
    (tetrahedral : TetrahedralNativeWeilSupplier) :
    FiniteTowerRigidityTarget := by
  let cutoff := max remainingDegreeCutoff finiteMomentSocleCutoff
  have h0 : 5 ≤ finiteMomentSocleCutoff := by
    unfold finiteMomentSocleCutoff
    exact (show 5 ≤ (2:ℕ)^78 by decide).trans ((le_max_left _ _).trans (Nat.le_succ _))
  have hc : 5 ≤ cutoff := h0.trans (le_max_right _ _)
  exact finite_tower_rigidity_of_prepared_ordinary_classifications classify schreier remaining
    (NativeCyclicWeilFusion.cubicGraphWeilSupplier_of_actual_local_moment_classification hc
      (local_moment_remaining_at_larger_cutoff (le_max_left _ _)
        (local_almostSimple_remaining_of_catalogue classify remaining)) (GaloisField.card 2 2 (by decide)))
    tetrahedral

/-- The original finite tower, including both odd Weil alignments,
uses the same local fourth-moment classification in all six branches. -/
theorem finite_tower_rigidity_of_local_moment_classification
    (classify : ∀ (N : Type) [Group N] [Finite N] [IsSimpleGroup N], Catalog N)
    (schreier : SchreierFor Catalog)
    {remainingDegreeCutoff : ℕ} (remaining : RemainingLieMomentCasesAbove remainingDegreeCutoff) :
    FiniteTowerRigidityTarget := by
  let cutoff := max remainingDegreeCutoff finiteMomentSocleCutoff
  have h0 : 5 ≤ finiteMomentSocleCutoff := by
    unfold finiteMomentSocleCutoff
    exact (show 5 ≤ (2:ℕ)^78 by decide).trans ((le_max_left _ _).trans (Nat.le_succ _))
  have hc : 5 ≤ cutoff := h0.trans (le_max_right _ _)
  let moments := local_almostSimple_remaining_of_catalogue classify remaining
  exact finite_tower_rigidity_of_prepared_residuals classify schreier remaining
    (NativeCyclicWeilFusion.cubicGraphWeilSupplier_of_actual_local_moment_classification hc
      (local_moment_remaining_at_larger_cutoff (le_max_left _ _) moments) (GaloisField.card 2 2 (by decide)))
    (NativeTetrahedral.prepared_clifford_of_residual_a4_from_moments moments)

/-- Finite-tower rigidity from the finite simple group catalogue.
The representation exclusions use the actual physical wire subgroup. -/
theorem finite_tower_rigidity_from_catalogue
    (classify : ∀ (N : Type) [Group N] [Finite N] [IsSimpleGroup N], Catalog N)
    (schreier : SchreierFor Catalog) :
    FiniteTowerRigidityTarget :=
  finite_tower_rigidity_of_local_moment_classification classify schreier
    (remaining_lie_moment_cases_of_wire_alternating classify schreier)

end
end AdditiveDichotomyRebuild.NativeFiniteTowerPreparedAssembly
