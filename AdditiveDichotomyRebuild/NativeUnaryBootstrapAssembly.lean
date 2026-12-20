import AdditiveDichotomyRebuild.ActualUnaryBootstrap
import AdditiveDichotomyRebuild.FiniteCharacterUnaryAdapter
import AdditiveDichotomyRebuild.CanonicalNativeBulk
import AdditiveDichotomyRebuild.NativeUnaryZeroGeometry
import AdditiveDichotomyRebuild.NativeFiniteUnaryLift

/-!
# Actual native inputs for the unary bootstrap

The library's original unary equations supply covariance of the actual
finite lift at every physical width. The zero geometry is assembled from
the native classification and native projective Jacobian theorems.
-/
namespace AdditiveDichotomyRebuild.NativeUnaryBootstrapAssembly

open GateSemantics ProjectiveTower ReplicaTensorEquations
open UnarySymmetryGroups UnaryCharacterExactification TensorSquareReduction
open FiniteCharacterUnaryAdapter InvertibleUnarySolutions SingularUnarySolutions
open TensorFrameReflection ActualUnaryBootstrap RestrictedBulkCommutant
open NativeUnaryBulkExclusion NativeBulkCoordinateTransport
open ExceptionalThresholdStability CanonicalExceptionalSpace
open CoherentSphereResolution CoherentFiniteZeroCaps RankOneSchmidtNeighborhood
open BulkUnaryOverlap NativeUnaryZeroGeometry
open Filter Representation FiniteMomentCommutant MutualCommutantMultiplicity
open scoped Topology Matrix.Norms.Elementwise

noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- Exact unary characters identify the actual subgroups of PU(2). -/
theorem H_eq_K_of_exact {G : GateLibrary} (hexact : HasExactUnaryCharacters G) :
    H G = K G := by
  apply le_antisymm
  · rintro q ⟨u, hu, rfl⟩
    exact (projectivize_mem_K_iff G u).mpr (hexact (toFrame u) hu)
  · exact K_le_H G

/-- Each member of the actual lift has exact native unary equations. -/
theorem lift_exact (G : GateLibrary) (L : Subgroup UnarySymmetryGroups.U2)
    (hL : L.map projectivize = K G) (a : pullbackLift L) :
    ExactUnarySymmetry G (toFrame (unaryUnitaryEquiv a.val)) := by
  apply (projectivize_mem_K_iff G _).mp
  rw [← hL]
  exact Subgroup.mem_map.mpr ⟨unaryUnitaryEquiv a.val, a.property, rfl⟩

/-- Ordered placements and physical permutations are included by the
actual native all-width commutant theorem, rather than extra covariance data. -/
theorem lift_covariance (G : GateLibrary) (L : Subgroup UnarySymmetryGroups.U2)
    (hL : L.map projectivize = K G) (n : ℕ)
    (u : widthGroup G n) (a : pullbackLift L) :
    (u.val : QubitMatrix n) * tensorPower (FiniteCharacterAsymptotics.matrix a.val) n =
      tensorPower (FiniteCharacterAsymptotics.matrix a.val) n * (u.val : QubitMatrix n) := by
  have hn := (exactUnarySymmetry_iff_native G (toFrame (unaryUnitaryEquiv a.val))).mp
    (lift_exact G L hL a)
  have h := (commutesWithReplicatedWidthGroup_iff G n 1 _).mp
    (nativeTensorEquations_commutes_all_widths hn n) u.val u.property
  rw [replicated_one_bridge, homogeneous_one_bridge,
    ← reindex_mul, ← reindex_mul] at h
  exact reindex_injective (siteOneEquiv n) (siteOneEquiv n) h

/-- All the analytic unary-bootstrap inputs are proved from the original
native hypotheses and the actual projective-image equation of the lift. -/
def sourceHypothesesOfLift (G : GateLibrary) (hf : AllWidthsProjectivelyFinite G)
    (hm : ¬ SatisfiesMonomialCondition G) (L : Subgroup UnarySymmetryGroups.U2)
    (hL : L.map projectivize = K G) :
    ActualUnaryBootstrap.SourceHypotheses (widthRepresentation G) (pullbackLift L)
      (EquationIndex G 1) :=
  nativeSourceHypotheses G (pullbackLift L) (lift_covariance G L hL)
    (NativeUnaryZeroGeometry.lift_zero L hL)
    (NativeUnaryZeroGeometry.lift_regular hf hm L hL)
    (rankOneLegLocus (fun leg : UnaryLeg => unaryLegEquiv leg))
    (NativeUnaryZeroGeometry.sphere_zero_cover hf hm L hL) Set.Subset.rfl

/-- The concrete special-unitary lift expressed in the character-theory
wrapper. The proof parameters record why its carrier is finite. -/
def characterLift (G : GateLibrary) (_hf : AllWidthsProjectivelyFinite G)
    (_hm : ¬ SatisfiesMonomialCondition G) : Subgroup FiniteCharacterAsymptotics.U2 :=
  pullbackLift (NativeFiniteUnaryLift.lift G)

noncomputable instance characterLiftFintype (G : GateLibrary)
    (hf : AllWidthsProjectivelyFinite G) (hm : ¬ SatisfiesMonomialCondition G) :
    Fintype (characterLift G hf hm) := by
  letI : Finite (NativeFiniteUnaryLift.lift G) := NativeFiniteUnaryLift.residual_lift_finite hf hm
  letI : Fintype (NativeFiniteUnaryLift.lift G) := Fintype.ofFinite _
  exact pullbackLiftFintype (NativeFiniteUnaryLift.lift G)

/-- The actual projective denominator is |K|, not an unrelated finite group. -/
theorem characterLift_projective_card (G : GateLibrary)
    (hf : AllWidthsProjectivelyFinite G) (hm : ¬ SatisfiesMonomialCondition G)
    (hexact : HasExactUnaryCharacters G) :
    Nat.card (FiniteCharacterAsymptotics.projectiveImage (characterLift G hf hm)) = Nat.card (K G) :=
  projectiveImage_card_K G (NativeFiniteUnaryLift.lift G)
    (NativeFiniteUnaryLift.lift_projective_image_K hexact)

/-- No finite-lift, covariance, zero-cover or Jacobian input remains.
The exact-character condition is the manuscript's prepared-library condition. -/
def sourceHypotheses (G : GateLibrary) (hf : AllWidthsProjectivelyFinite G)
    (hm : ¬ SatisfiesMonomialCondition G) (hexact : HasExactUnaryCharacters G) :
    ActualUnaryBootstrap.SourceHypotheses (widthRepresentation G) (characterLift G hf hm)
      (EquationIndex G 1) :=
  sourceHypothesesOfLift G hf hm (NativeFiniteUnaryLift.lift G)
    (NativeFiniteUnaryLift.lift_projective_image_K hexact)

/-- The analytic action is the same physical action used by the canonical
second-bulk assembly, not an abstractly equivalent replacement. -/
theorem source_gamma_eq (G : GateLibrary) (hf : AllWidthsProjectivelyFinite G)
    (hm : ¬ SatisfiesMonomialCondition G) (hexact : HasExactUnaryCharacters G) (n : ℕ) :
    (sourceHypotheses G hf hm hexact).gamma n = CanonicalNativeBulk.physicalRepresentation G n := rfl

/-- The unary and two-replica constructions use exactly the same bulk. -/
theorem source_bulk_eq (G : GateLibrary) (hf : AllWidthsProjectivelyFinite G)
    (hm : ¬ SatisfiesMonomialCondition G) (hexact : HasExactUnaryCharacters G) (κ : ℝ) (n : ℕ) :
    ((sourceHypotheses G hf hm hexact).gammaBulk κ n).toSubmodule =
      CanonicalNativeBulk.bulk G κ n := rfl

/-- The original native exceptional space is subexponential, now with
all actual finite-lift and zero-geometry obligations discharged. -/
theorem native_exceptional_subexponential (G : GateLibrary)
    (hf : AllWidthsProjectivelyFinite G) (hm : ¬ SatisfiesMonomialCondition G)
    (hexact : HasExactUnaryCharacters G) (κ : ℝ) (hκpos : 0 < κ) (hκ : κ < Real.log 2) :
    Subexponential (fun n => Module.finrank ℂ
      (exceptionalAt (CanonicalNativeBulk.physicalRepresentation G) κ n).toSubmodule) :=
  (sourceHypotheses G hf hm hexact).exceptional_subexponential κ hκpos hκ

/-- Threshold stability concerns this actual canonical exceptional space. -/
theorem native_exceptional_stabilizes (G : GateLibrary)
    (hf : AllWidthsProjectivelyFinite G) (hm : ¬ SatisfiesMonomialCondition G)
    (hexact : HasExactUnaryCharacters G)
    (κ₀ κ : ℝ) (hκ : 0 < κ) (hκκ₀ : κ ≤ κ₀) (hκ₀ : κ₀ < Real.log 2) :
    ∀ᶠ n in atTop,
      exceptionalAt (CanonicalNativeBulk.physicalRepresentation G) κ₀ n =
        exceptionalAt (CanonicalNativeBulk.physicalRepresentation G) κ n :=
  (sourceHypotheses G hf hm hexact).exceptional_stabilizes κ₀ κ hκ hκκ₀ hκ₀

/-- The actual first bulk commutant is the span of the actual finite-lift
representation. No first-commutant equality is assumed in this statement. -/
theorem native_first_bulk_commutant (G : GateLibrary)
    (hf : AllWidthsProjectivelyFinite G) (hm : ¬ SatisfiesMonomialCondition G)
    (hexact : HasExactUnaryCharacters G) (κ : ℝ) (hκ : 0 < κ) :
    ∀ᶠ n in atTop,
      commutant ((sourceHypotheses G hf hm hexact).gammaBulk κ n).toRepresentation =
        actionSpan ((sourceHypotheses G hf hm hexact).liftBulk κ n).toRepresentation :=
  (sourceHypotheses G hf hm hexact).eventually_bulk_commutant_eq κ hκ

/-- The actual canonical Γ/L actions admit the dimension gap required to
stabilize the exceptional cutoff. -/
theorem native_irreducible_dimension_gap (G : GateLibrary)
    (hf : AllWidthsProjectivelyFinite G) (hm : ¬ SatisfiesMonomialCondition G)
    (hexact : HasExactUnaryCharacters G) :
    HasIrreducibleDimensionGap (CanonicalNativeBulk.physicalRepresentation G) :=
  (sourceHypotheses G hf hm hexact).irreducible_dimension_gap

end
end AdditiveDichotomyRebuild.NativeUnaryBootstrapAssembly
