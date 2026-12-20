import AdditiveDichotomyRebuild.TensorSquareReduction
import AdditiveDichotomyRebuild.FixedFieldLift
import AdditiveDichotomyRebuild.NativePhaseReflection
import AdditiveDichotomyRebuild.UnarySymmetryGroups

/-!
# Tensor squares and determinant normalization in a finite tower

Take the tensor square of each gate on disjoint blocks, then choose a
phase for each resulting gate to give it determinant one. This preserves
membership in the union of the three structural classes and makes the
projective unary symmetries commute exactly with the prepared gates.
If every original projective width group is finite, the prepared width
groups are finite matrix groups over one number field.
-/

namespace AdditiveDichotomyRebuild.FiniteTowerPreparation

open GateSemantics ProjectiveTower TensorFrameReflection TensorProjectiveReflection
open TensorSquareReduction UnaryCharacterExactification
open NativeDeterminantNormalization NativePhaseReflection
open FixedNumberField FixedFieldLift

noncomputable section

def preparedLibrary (G : GateLibrary) : GateLibrary :=
  normalizedLibrary (tensorSquareLibrary G)

/-- The preparation changes neither answer to the actual P/M/C union. -/
theorem inStructuralUnion_preparedLibrary_iff (G : GateLibrary) :
    InStructuralUnion (preparedLibrary G) ↔ InStructuralUnion G := by
  unfold preparedLibrary
  rw [inStructuralUnion_normalizedLibrary_iff,
    inStructuralUnion_tensorSquareLibrary_iff]

theorem allWidthsProjectivelyFinite_preparedLibrary_iff (G : GateLibrary) :
    AllWidthsProjectivelyFinite (preparedLibrary G) ↔ AllWidthsProjectivelyFinite G := by
  unfold preparedLibrary
  rw [allWidthsProjectivelyFinite_normalizedLibrary_iff,
    allWidthsProjectivelyFinite_tensorSquareLibrary_iff]

/-- H=K on the same unitary unary representatives. The normalization
scalar cancels under conjugation, so it does not undo square exactification. -/
theorem preparedLibrary_hasExactUnaryCharacters (G : GateLibrary) :
    HasExactUnaryCharacters (preparedLibrary G) := by
  intro A hA
  apply (exactUnarySymmetry_normalizedLibrary_iff (tensorSquareLibrary G) A).mpr
  apply hasExactUnaryCharacters_tensorSquareLibrary G A
  exact (projectiveUnarySymmetry_normalizedLibrary_iff (tensorSquareLibrary G) A).mp hA

theorem preparedLibrary_native_det_one (G : GateLibrary) (g : Fin G.size) :
    Matrix.det ((preparedLibrary G).matrix g) = 1 :=
  normalizedLibrary_det_one (tensorSquareLibrary G) g

theorem prepared_widthGroup_finite (G : GateLibrary)
    (hfinite : AllWidthsProjectivelyFinite G) (n : ℕ) :
    Finite (widthGroup (preparedLibrary G) n) := by
  apply normalized_widthGroup_finite (tensorSquareLibrary G) n
  exact ((allWidthsProjectivelyFinite_tensorSquareLibrary_iff G).mpr hfinite) n

/-- The original finite-projective-tower premise supplies a SINGLE actual
number field and actual finite unitary subgroups at every width. The field
is chosen outside both the width and subgroup quantifiers. -/
theorem prepared_tower_over_one_number_field (G : GateLibrary)
    (hfinite : AllWidthsProjectivelyFinite G) :
    ∃ F : IntermediateField ℚ ℂ, FiniteDimensional ℚ F ∧
      ∀ n : ℕ, ∃ Δ : Subgroup (FieldAmbientGroup F n), Finite Δ ∧
        Δ.map (extendUnitHom F n) = widthGroup (preparedLibrary G) n ∧
        ∀ v : Δ, IsUnitary ((extendUnitHom F n v : AmbientGroup n) :
          QubitMatrix n) := by
  obtain ⟨F, hF, hwidth⟩ := exists_one_number_field_finite_lift (tensorSquareLibrary G)
  refine ⟨F, hF, fun n => ?_⟩
  exact hwidth n (((allWidthsProjectivelyFinite_tensorSquareLibrary_iff G).mpr hfinite) n)

/-- The homogeneous product-ray set is unchanged by square preparation
and the single fixed phase choice for each native gate. -/
theorem homogeneousRaySet_preparedLibrary (G : GateLibrary) :
    HomogeneousRayReflection.homogeneousRaySet (preparedLibrary G) =
      HomogeneousRayReflection.homogeneousRaySet G := by
  unfold preparedLibrary
  rw [homogeneousRaySet_normalizedLibrary,
    HomogeneousRayReflection.homogeneousRaySet_tensorSquareLibrary]

/-- Equality in the same ambient PU(2), retaining every original unary ray. -/
theorem H_preparedLibrary (G : GateLibrary) :
    UnarySymmetryGroups.H (preparedLibrary G) = UnarySymmetryGroups.H G := by
  unfold preparedLibrary
  rw [UnarySymmetryGroups.H_normalizedLibrary, UnarySymmetryGroups.H_tensorSquareLibrary]

/-- Exact and projective unary symmetries coincide as actual subgroups of
ambient PU(2), without a finiteness assumption on either unary group. -/
theorem K_eq_H_preparedLibrary (G : GateLibrary) :
    UnarySymmetryGroups.K (preparedLibrary G) =
      UnarySymmetryGroups.H (preparedLibrary G) := by
  unfold preparedLibrary
  rw [UnarySymmetryGroups.K_normalizedLibrary, UnarySymmetryGroups.H_normalizedLibrary,
    UnarySymmetryGroups.K_eq_H_tensorSquareLibrary]

end

end AdditiveDichotomyRebuild.FiniteTowerPreparation
