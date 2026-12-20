import AdditiveDichotomyRebuild.NativeDeterminantNormalization
import AdditiveDichotomyRebuild.FixedNumberField
import AdditiveDichotomyRebuild.FiniteScalarKernel

/-!
# A finite lift over one number field

Fix determinant-normalizing phases for the native gates and form the
coefficient field of the normalized library. At each width with finite
projective image, the scalar kernel is finite. The normalized width
group therefore has a finite matrix realization over this same field,
and extending the coefficients to ℂ recovers its unitary action.
-/

namespace AdditiveDichotomyRebuild.FixedFieldLift

open GateSemantics ProjectiveTower NativeDeterminantNormalization
open FixedNumberField FiniteScalarKernel

noncomputable section

/-- The field is chosen after one phase correction per native gate. Its
definition has no register-width parameter. -/
def normalizedCoefficientField (G : GateLibrary) : IntermediateField ℚ ℂ :=
  coefficientField (normalizedLibrary G)

instance normalizedCoefficientField_finiteDimensional (G : GateLibrary) :
    FiniteDimensional ℚ (normalizedCoefficientField G) :=
  finiteDimensional_coefficientField (normalizedLibrary G)

/-- Literal finite-lift conclusion at each width, using projective
finiteness of the original library rather than an assumed ordinary lift. -/
theorem normalized_widthGroup_finite (G : GateLibrary) (n : ℕ)
    (hfinite : Finite (projectiveWidthGroup G n)) :
    Finite (widthGroup (normalizedLibrary G) n) := by
  apply widthGroup_finite_of_native_det_one (normalizedLibrary G) n
    (normalizedLibrary_det_one G)
  simpa only [projectiveWidthGroup_normalizedLibrary] using hfinite

theorem normalized_widthScalarKernel_finite (G : GateLibrary) (n : ℕ) :
    Finite (widthScalarKernel (normalizedLibrary G) n) :=
  widthScalarKernel_finite_of_native_det_one (normalizedLibrary G) n
    (normalizedLibrary_det_one G)

/-- The subgroup over the explicit, fixed field is the faithful image of
the actual normalized width group, not a fresh abstract finite group. -/
def normalizedFieldWidthGroup (G : GateLibrary) (n : ℕ) :
    Subgroup (FieldAmbientGroup (normalizedCoefficientField G) n) :=
  fieldWidthGroup (normalizedLibrary G) n

theorem normalizedFieldWidthGroup_finite (G : GateLibrary) (n : ℕ)
    (hfinite : Finite (projectiveWidthGroup G n)) :
    Finite (normalizedFieldWidthGroup G n) := by
  letI : Finite (widthGroup (normalizedLibrary G) n) :=
    normalized_widthGroup_finite G n hfinite
  exact fieldWidthGroup_finite (normalizedLibrary G) n

theorem normalizedFieldWidthGroup_map_extend (G : GateLibrary) (n : ℕ) :
    (normalizedFieldWidthGroup G n).map
      (extendUnitHom (normalizedCoefficientField G) n) =
        widthGroup (normalizedLibrary G) n :=
  fieldWidthGroup_map_extend (normalizedLibrary G) n

theorem normalizedFieldWidthGroup_unitary (G : GateLibrary) (n : ℕ)
    (v : normalizedFieldWidthGroup G n) :
    IsUnitary ((extendUnitHom (normalizedCoefficientField G) n v :
      AmbientGroup n) : QubitMatrix n) :=
  fieldWidthGroup_complex_unitary (normalizedLibrary G) n v

/-- One field works simultaneously for every width with finite projective
image. The existential is outside the width quantifier; all phase choices
are already fixed in `normalizedLibrary G`. -/
theorem exists_one_number_field_finite_lift (G : GateLibrary) :
    ∃ F : IntermediateField ℚ ℂ, FiniteDimensional ℚ F ∧
      ∀ n : ℕ, Finite (projectiveWidthGroup G n) →
        ∃ Δ : Subgroup (FieldAmbientGroup F n), Finite Δ ∧
          Δ.map (extendUnitHom F n) = widthGroup (normalizedLibrary G) n ∧
          ∀ v : Δ, IsUnitary ((extendUnitHom F n v : AmbientGroup n) :
            QubitMatrix n) := by
  refine ⟨normalizedCoefficientField G, inferInstance, ?_⟩
  intro n hn
  exact ⟨normalizedFieldWidthGroup G n, normalizedFieldWidthGroup_finite G n hn,
    normalizedFieldWidthGroup_map_extend G n,
    normalizedFieldWidthGroup_unitary G n⟩

end

end AdditiveDichotomyRebuild.FixedFieldLift
