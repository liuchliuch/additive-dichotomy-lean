import AdditiveDichotomyRebuild.CanonicalNativeBulk
import AdditiveDichotomyRebuild.NativeIrreducibleSliceCoordinates
import AdditiveDichotomyRebuild.SourceFormNormalization
import AdditiveDichotomyRebuild.SmallMomentIrreducibility
import AdditiveDichotomyRebuild.FiniteTowerPreparation

/-!
# Actual native multiplicity fourth moments and finite form normalization

The moment values are derived from the actual tensor-square commutant.
Tensor forms are inverted before using the covariant-form normalization
construction; the resulting finite faithful matrix image retains the actual
projective image and fourth moment.
-/

namespace AdditiveDichotomyRebuild.NativeMultiplicityMoments

open GateSemantics DesignCommutantGenerators FiniteMomentCommutant
open MultiplicityBellForms FormConventionBridge
open ProjectiveTower CanonicalNativeBulk NativeIrreducibleSliceCoordinates
open TensorSquareReduction Representation
open Filter
open scoped Topology

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {F m : Type*} [Group F] [Fintype m] [DecidableEq m]

/-- The literal inclusion of unitary matrices into the matrix unit group. -/
def matrixUnits (ρ : F →* Matrix.unitaryGroup m ℂ) : F →* (Matrix m m ℂ)ˣ :=
  Unitary.toUnits.comp ρ

@[simp] theorem matrixUnits_val (ρ : F →* Matrix.unitaryGroup m ℂ) (g : F) :
    (matrixUnits ρ g : Matrix m m ℂ) = (ρ g).val := rfl

theorem matrixUnits_isUnitary (ρ : F →* Matrix.unitaryGroup m ℂ) :
    FiniteMomentCommutant.IsUnitary (matrixUnits ρ) := by
  intro g
  exact (ρ g).property.1

/-- The ordinary image is a literal subgroup of matrix units and hence
its inclusion is faithful. This works without faithfulness of the source. -/
def ordinaryImage (ρ : F →* Matrix.unitaryGroup m ℂ) : Subgroup (Matrix m m ℂ)ˣ :=
  (matrixUnits ρ).range

instance ordinaryImageFintype [Fintype F] (ρ : F →* Matrix.unitaryGroup m ℂ) :
    Fintype (ordinaryImage ρ) :=
  Fintype.ofSurjective (matrixUnits ρ).rangeRestrict (matrixUnits ρ).rangeRestrict_surjective

def ordinaryImageMatrix (ρ : F →* Matrix.unitaryGroup m ℂ) (A : ordinaryImage ρ) :
    Matrix m m ℂ := (A.val : Matrix m m ℂ)

theorem ordinaryImage_faithful (ρ : F →* Matrix.unitaryGroup m ℂ) :
    Function.Injective (ordinaryImage ρ).subtype := Subtype.val_injective

theorem ordinaryImage_unitary (ρ : F →* Matrix.unitaryGroup m ℂ) (A : ordinaryImage ρ) :
    GateSemantics.IsUnitary (ordinaryImageMatrix ρ A) := by
  obtain ⟨g, hg⟩ := A.property
  change GateSemantics.IsUnitary (A.val : Matrix m m ℂ)
  rw [← hg]
  exact (ρ g).property

theorem ordinaryImage_fourthMoment [Fintype F] (ρ : F →* Matrix.unitaryGroup m ℂ) :
    FiniteMoment.fourthMoment (ordinaryImageMatrix ρ) =
      FiniteMoment.fourthMoment (fun g => (ρ g).val) := by
  let f : F →* ordinaryImage ρ := (matrixUnits ρ).rangeRestrict
  have hf : Function.Surjective f := (matrixUnits ρ).rangeRestrict_surjective
  exact (FiniteMoment.fourthMoment_surjective_hom (H := ordinaryImage ρ)
    f hf (ordinaryImageMatrix ρ)).symm

theorem ordinaryImage_projective_image (ρ : F →* Matrix.unitaryGroup m ℂ) :
    Set.range (fun A : ordinaryImage ρ => FiniteFormExtension.projectiveClass A.val) =
      Set.range (fun g : F => FiniteFormExtension.projectiveClass (matrixUnits ρ g)) := by
  ext q
  constructor
  · rintro ⟨A, rfl⟩
    obtain ⟨g, hg⟩ := A.property
    exact ⟨g, congrArg FiniteFormExtension.projectiveClass hg⟩
  · rintro ⟨g, rfl⟩
    exact ⟨⟨matrixUnits ρ g, ⟨g, rfl⟩⟩, rfl⟩

/-- Passing to the actual faithful image retains genuine irreducibility
when the derived moment is below four. -/
theorem ordinaryImage_irreducible [Fintype F] [Nonempty m]
    (ρ : F →* Matrix.unitaryGroup m ℂ)
    (h4 : FiniteMoment.fourthMoment (fun g => (ρ g).val) < 4) :
    Representation.IsIrreducible (matrixRepresentation (ordinaryImage ρ).subtype) := by
  apply SmallMomentIrreducibility.isIrreducible_of_fourthMoment_lt_four
    (ordinaryImage ρ).subtype (fun A => (ordinaryImage_unitary ρ A).1)
  exact (ordinaryImage_fourthMoment ρ).trans_lt h4

/-- The normalized isometry image is irreducible as an actual matrix
representation, as a consequence of its moment-three identity. -/
theorem normalizedImage_irreducible [Fintype F]
    (s : SourceFormNormalization.SourceData F m)
    (h3 : FiniteMoment.fourthMoment (SourceFormNormalization.imageMatrix s) = 3) :
    Representation.IsIrreducible
      (matrixRepresentation (SourceFormNormalization.imageRepresentation s)) := by
  letI : Nonempty m := SourceFormNormalization.index_nonempty s
  apply SmallMomentIrreducibility.isIrreducible_of_fourthMoment_lt_four
    (SourceFormNormalization.imageRepresentation s)
    (fun A => (SourceFormNormalization.image_unitary s A).1)
  change FiniteMoment.fourthMoment (SourceFormNormalization.imageMatrix s) < 4
  rw [h3]
  norm_num

theorem fourthMoment_of_unitarySpan [Fintype F]
    (ρ : F →* Matrix.unitaryGroup m ℂ) (hd : 2 ≤ Fintype.card m)
    (hC : pairCommutant (fun g => (ρ g).val) = unitarySpan) :
    FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2 := by
  have he := fourthMoment_eq_finrank_pairCommutant (matrixUnits ρ) (matrixUnits_isUnitary ρ)
  change FiniteMoment.fourthMoment (fun g => (ρ g).val) =
    (Module.finrank ℂ (pairCommutant (fun g => (ρ g).val)) : ℝ) at he
  rw [he, hC, finrank_unitarySpan hd]
  norm_num

theorem fourthMoment_of_formSpan [Fintype F]
    (ρ : F →* Matrix.unitaryGroup m ℂ) (hd : 3 ≤ Fintype.card m)
    (B : Matrix m m ℂ) (hB : B ≠ 0)
    (hC : pairCommutant (fun g => (ρ g).val) = formSpan (vec B)) :
    FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3 := by
  have he := fourthMoment_eq_finrank_pairCommutant (matrixUnits ρ) (matrixUnits_isUnitary ρ)
  change FiniteMoment.fourthMoment (fun g => (ρ g).val) =
    (Module.finrank ℂ (pairCommutant (fun g => (ρ g).val)) : ℝ) at he
  rw [he, hC, finrank_formSpan hd (vec B) ((vec_eq_zero_iff B).not.mpr hB)]
  norm_num

section Form
variable [Fintype F] [Nonempty m]

/-- The covariant form is the inverse of the actual tensor form. The
multiplier is retained with its original value. -/
def tensorSourceData (ρ : F →* Matrix.unitaryGroup m ℂ)
    (B : (Matrix m m ℂ)ˣ) (ξ : F →* ℂˣ)
    (hB : (B : Matrix m m ℂ) ∈ tensorSpace ρ ξ) :
    SourceFormNormalization.SourceData F m :=
  SourceFormNormalization.ofRepresentation (matrixUnits ρ)
    ((B⁻¹ : (Matrix m m ℂ)ˣ) : Matrix m m ℂ) (B⁻¹).ne_zero
    (fun g => ⟨ξ g, (ξ g).ne_zero, by
      apply (covariant_iff_tensor_inverse (matrixUnits ρ g) B⁻¹ (ξ g)).mpr
      simpa only [inv_inv, matrixUnits_val] using hB g⟩)
    (fun g => (ρ g).property)

/-- A certificate for an actual finite faithful image, retaining the
source representation's literal projective matrix classes and fourth moment. -/
def NormalizedFiniteFormImage (ρ : F →* Matrix.unitaryGroup m ℂ) : Prop :=
  ∃ s : SourceFormNormalization.SourceData F m,
    s.representation = matrixUnits ρ ∧
    FiniteMoment.IsNondegenerateForm s.form ∧
    (FiniteMoment.IsSymmetricForm s.form ∨ FiniteMoment.IsSkewSymmetricForm s.form) ∧
    Finite (SourceFormNormalization.Image s) ∧
    Function.Injective (SourceFormNormalization.imageRepresentation s) ∧
    (∀ A : SourceFormNormalization.Image s,
      FiniteFormExtension.IsUnitaryMatrix (SourceFormNormalization.imageMatrix s A) ∧
      FiniteMoment.PreservesBilinearForm s.form (SourceFormNormalization.imageMatrix s A)) ∧
    Set.range (fun A : SourceFormNormalization.Image s =>
      FiniteFormExtension.projectiveClass (SourceFormNormalization.imageRepresentation s A)) =
      Set.range (fun g : F => FiniteFormExtension.projectiveClass (matrixUnits ρ g)) ∧
    FiniteMoment.fourthMoment (SourceFormNormalization.imageMatrix s) = 3

theorem normalizedFiniteFormImage_of_tensor
    (ρ : F →* Matrix.unitaryGroup m ℂ) (B : (Matrix m m ℂ)ˣ)
    (ξ : F →* ℂˣ) (hB : (B : Matrix m m ℂ) ∈ tensorSpace ρ ξ)
    (htype : (B : Matrix m m ℂ).transpose = (B : Matrix m m ℂ) ∨
      (B : Matrix m m ℂ).transpose = -(B : Matrix m m ℂ))
    (hM : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3) :
    NormalizedFiniteFormImage ρ := by
  let s := tensorSourceData ρ B ξ hB
  refine ⟨s, rfl, ?_, ?_, SourceFormNormalization.image_finite s,
    SourceFormNormalization.imageRepresentation_injective s,
    fun A => ⟨SourceFormNormalization.image_unitary s A,
      SourceFormNormalization.image_preserves_form s A⟩,
    SourceFormNormalization.image_projective_image s, ?_⟩
  · change Matrix.det ((B⁻¹ : (Matrix m m ℂ)ˣ) : Matrix m m ℂ) ≠ 0
    exact ((Matrix.isUnit_iff_isUnit_det _).mp (B⁻¹).isUnit).ne_zero
  · rcases htype with hs | hs
    · exact Or.inl (symmetric_inverse B hs)
    · exact Or.inr (skewSymmetric_inverse B hs)
  · exact (SourceFormNormalization.image_fourthMoment s).trans hM

/-- Either commutant span yields its actual moment. The form branch also
constructs the finite faithful isometry image, with the original projective
matrix classes and no character-normalization oracle. -/
theorem moment_and_normalization_of_dichotomy
    (ρ : F →* Matrix.unitaryGroup m ℂ) (hd : 3 ≤ Fintype.card m)
    (hD : pairCommutant (fun g => (ρ g).val) = unitarySpan ∨
      ∃ ξ : F →* ℂˣ, ∃ B : Matrix m m ℂ, B ≠ 0 ∧ B ∈ tensorSpace ρ ξ ∧
        IsUnit B ∧ (B.transpose = B ∨ B.transpose = -B) ∧
        pairCommutant (fun g => (ρ g).val) = formSpan (vec B)) :
    FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2 ∨
      (FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3 ∧ NormalizedFiniteFormImage ρ) := by
  rcases hD with hu | ⟨ξ, B, hB, hT, hunit, htype, hspan⟩
  · exact Or.inl (fourthMoment_of_unitarySpan ρ (by omega) hu)
  · have hM := fourthMoment_of_formSpan ρ hd B hB hspan
    obtain ⟨b, rfl⟩ := hunit
    exact Or.inr ⟨hM, normalizedFiniteFormImage_of_tensor ρ b ξ hT htype hM⟩

end Form

/-- The literal moment dichotomy holds on sufficiently large bulk
slices of any finite exact tower, with an arbitrary fixed degree cutoff. -/
theorem actual_slice_moments_above
    (G : GateLibrary) (hf : AllWidthsProjectivelyFinite G)
    (hfinite : ∀ n, Finite (widthGroup G n))
    (hp : ¬ SatisfiesProductCondition G) (hm : ¬ SatisfiesMonomialCondition G)
    (hexact : HasExactUnaryCharacters G) (κ : ℝ) (hκ : 0 < κ) (d : ℕ) :
    ∀ᶠ n in atTop,
      letI : Finite (widthGroup G n) := hfinite n
      letI : Fintype (widthGroup G n) := Fintype.ofFinite _
      ∀ (P : Subrepresentation (physicalRepresentation G n))
        (hP : P ≤ bulkSubrepresentation G κ n) [Representation.IsIrreducible P.toRepresentation],
        max d 3 ≤ Fintype.card (SliceIndex P) ∧
        (FiniteMoment.fourthMoment (fun g => (nativeSliceRepresentation P g).val) = 2 ∨
          (FiniteMoment.fourthMoment (fun g => (nativeSliceRepresentation P g).val) = 3 ∧
            NormalizedFiniteFormImage (nativeSliceRepresentation P))) := by
  obtain ⟨N,hN⟩ := exists_nat_gt ((↑(max d 3) : ℝ) / κ)
  filter_upwards [canonical_actual_irreducible_dichotomy G hf hp hm hexact κ hκ,
    eventually_ge_atTop N] with n hM hn
  letI : Finite (widthGroup G n) := hfinite n
  letI : Fintype (widthGroup G n) := Fintype.ofFinite _
  intro P hP hI
  have hdim := nativeSlice_dimension_lower_bound G κ n P hP
  have hN' : (↑(max d 3) : ℝ) < (N : ℝ) * κ := (div_lt_iff₀ hκ).mp hN
  have hnn : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hlarge : (↑(max d 3) : ℝ) < κ * n := by nlinarith
  have hexp := Real.add_one_le_exp (κ * n)
  have hcard : ((max d 3 : ℕ) : ℝ) < Fintype.card (SliceIndex P) := by linarith
  have hd : max d 3 ≤ Fintype.card (SliceIndex P) := by exact_mod_cast hcard.le
  have hd3 := (le_max_right d 3).trans hd
  letI : Nonempty (SliceIndex P) := Fintype.card_pos_iff.mp (by omega)
  refine ⟨hd,moment_and_normalization_of_dichotomy (nativeSliceRepresentation P) hd3 ?_⟩
  obtain ⟨ξ, hu | ⟨C,hC,hT,hunit,htype,_,hspan⟩⟩ := hM P hP
  · exact Or.inl hu
  · exact Or.inr ⟨ξ,_,hC,hT,hunit,htype,hspan⟩

/-- The original residual library supplies a finite ordinary prepared
tower. Its actual irreducible bulk slices of dimension at least three have
fourth moment two, or fourth moment three and a constructed finite faithful
isometry image with the same projective matrix classes. No matrices K or J,
finite-width-group instance, commutant equality, or normalizer is an input. -/
theorem prepared_actual_slice_moment_dichotomy
    (G : GateLibrary) (hf : AllWidthsProjectivelyFinite G)
    (hp : ¬ SatisfiesProductCondition G) (hm : ¬ SatisfiesMonomialCondition G)
    (κ : ℝ) (hκ : 0 < κ) :
    ∀ᶠ n in atTop,
      letI : Finite (widthGroup (FiniteTowerPreparation.preparedLibrary G) n) :=
        FiniteTowerPreparation.prepared_widthGroup_finite G hf n
      letI : Fintype (widthGroup (FiniteTowerPreparation.preparedLibrary G) n) := Fintype.ofFinite _
      ∀ (P : Subrepresentation (physicalRepresentation (FiniteTowerPreparation.preparedLibrary G) n))
        (hP : P ≤ bulkSubrepresentation (FiniteTowerPreparation.preparedLibrary G) κ n)
        [Representation.IsIrreducible P.toRepresentation],
        3 ≤ Fintype.card (SliceIndex P) →
        FiniteMoment.fourthMoment (fun g => (nativeSliceRepresentation P g).val) = 2 ∨
        (FiniteMoment.fourthMoment (fun g => (nativeSliceRepresentation P g).val) = 3 ∧
          NormalizedFiniteFormImage (nativeSliceRepresentation P)) := by
  have hpf : AllWidthsProjectivelyFinite (FiniteTowerPreparation.preparedLibrary G) :=
    (FiniteTowerPreparation.allWidthsProjectivelyFinite_preparedLibrary_iff G).mpr hf
  have hpp : ¬ SatisfiesProductCondition (FiniteTowerPreparation.preparedLibrary G) := by
    intro h
    exact hp ((TensorProductReflection.satisfiesProductCondition_tensorSquareLibrary_iff G).mp
      ((NativePhaseReflection.satisfiesProductCondition_normalizedLibrary_iff _).mp h))
  have hpm : ¬ SatisfiesMonomialCondition (FiniteTowerPreparation.preparedLibrary G) := by
    intro h
    exact hm ((TensorFrameReflection.satisfiesMonomialCondition_tensorSquareLibrary_iff G).mp
      ((NativePhaseReflection.satisfiesMonomialCondition_normalizedLibrary_iff _).mp h))
  filter_upwards [canonical_actual_irreducible_dichotomy
    (FiniteTowerPreparation.preparedLibrary G) hpf hpp hpm
    (FiniteTowerPreparation.preparedLibrary_hasExactUnaryCharacters G) κ hκ] with n hn
  letI : Finite (widthGroup (FiniteTowerPreparation.preparedLibrary G) n) :=
    FiniteTowerPreparation.prepared_widthGroup_finite G hf n
  letI : Fintype (widthGroup (FiniteTowerPreparation.preparedLibrary G) n) := Fintype.ofFinite _
  intro P hP hIrred hd
  letI : Nonempty (SliceIndex P) := Fintype.card_pos_iff.mp (by omega)
  apply moment_and_normalization_of_dichotomy (nativeSliceRepresentation P) hd
  obtain ⟨ξ, hu | ⟨C, hC, hT, hunit, htype, _, hspan⟩⟩ := hn P hP
  · exact Or.inl hu
  · exact Or.inr ⟨ξ, _, hC, hT, hunit, htype, hspan⟩

/-- The dimension requirement is itself eventually forced by the canonical
exponential bulk cutoff. The conclusion now quantifies every actual
irreducible bulk slice with no dimension premise. -/
theorem prepared_actual_slice_moments
    (G : GateLibrary) (hf : AllWidthsProjectivelyFinite G)
    (hp : ¬ SatisfiesProductCondition G) (hm : ¬ SatisfiesMonomialCondition G)
    (κ : ℝ) (hκ : 0 < κ) :
    ∀ᶠ n in atTop,
      letI : Finite (widthGroup (FiniteTowerPreparation.preparedLibrary G) n) :=
        FiniteTowerPreparation.prepared_widthGroup_finite G hf n
      letI : Fintype (widthGroup (FiniteTowerPreparation.preparedLibrary G) n) := Fintype.ofFinite _
      ∀ (P : Subrepresentation (physicalRepresentation (FiniteTowerPreparation.preparedLibrary G) n))
        (hP : P ≤ bulkSubrepresentation (FiniteTowerPreparation.preparedLibrary G) κ n)
        [Representation.IsIrreducible P.toRepresentation],
        3 ≤ Fintype.card (SliceIndex P) ∧
        (FiniteMoment.fourthMoment (fun g => (nativeSliceRepresentation P g).val) = 2 ∨
          (FiniteMoment.fourthMoment (fun g => (nativeSliceRepresentation P g).val) = 3 ∧
            NormalizedFiniteFormImage (nativeSliceRepresentation P))) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / κ)
  filter_upwards [prepared_actual_slice_moment_dichotomy G hf hp hm κ hκ,
    eventually_ge_atTop N] with n hn hnN
  letI : Finite (widthGroup (FiniteTowerPreparation.preparedLibrary G) n) :=
    FiniteTowerPreparation.prepared_widthGroup_finite G hf n
  letI : Fintype (widthGroup (FiniteTowerPreparation.preparedLibrary G) n) := Fintype.ofFinite _
  intro P hP hIrred
  have hdim := nativeSlice_dimension_lower_bound
    (FiniteTowerPreparation.preparedLibrary G) κ n P hP
  have hN' : (2 : ℝ) < (N : ℝ) * κ := (div_lt_iff₀ hκ).mp hN
  have hnn : (N : ℝ) ≤ n := by exact_mod_cast hnN
  have hlarge : (2 : ℝ) < κ * n := by nlinarith
  have hexp := Real.add_one_le_exp (κ * n)
  have hcard : (3 : ℝ) < Fintype.card (SliceIndex P) := by linarith
  have hd : 3 ≤ Fintype.card (SliceIndex P) := by exact_mod_cast hcard.le
  exact ⟨hd, hn P hP hd⟩

end
end AdditiveDichotomyRebuild.NativeMultiplicityMoments
