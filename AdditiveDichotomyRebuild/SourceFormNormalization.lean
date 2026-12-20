import AdditiveDichotomyRebuild.FormMultiplierCharacter
import AdditiveDichotomyRebuild.FiniteFormExtension

/-!
# Normalization of finite representations preserving a form up to scale

Suppose a finite group acts by unitary matrices preserving a nonzero complex
bilinear form up to nonzero scalars. These scalars define a multiplier
character. Retaining both square roots in a central extension gives a
normalized representation that preserves the form exactly.

The normalized image is a finite matrix group. The surjection onto this
image has constant fiber size, so the uniform fourth moment is unchanged.
The projective images agree as sets in the scalar quotient defined in
`FiniteFormExtension`. For an invertible form, the inverse tensor transforms
with the same multiplier. Rescaling by square roots can enlarge the field
of matrix entries.
-/

namespace AdditiveDichotomyRebuild.SourceFormNormalization

noncomputable section

abbrev Mat (ι : Type*) := Matrix ι ι ℂ
abbrev MatUnit (ι : Type*) [Fintype ι] [DecidableEq ι] := (Mat ι)ˣ

/-- Only source data and literal source hypotheses are stored. In particular,
there is no character, chosen multiplicative square root, or moment equality
among the inputs. Nonzero does not mean nondegenerate. -/
structure SourceData (H ι : Type*) [Group H] [Fintype H]
    [Fintype ι] [DecidableEq ι] where
  representation : H →* MatUnit ι
  form : Mat ι
  form_ne_zero : form ≠ 0
  projective_form :
    FormMultiplierCharacter.PreservesFormProjectively representation form
  unitary : ∀ h, FiniteFormExtension.IsUnitaryMatrix (representation h : Mat ι)

variable {H ι : Type*} [Group H] [Fintype H] [Fintype ι] [DecidableEq ι]

/-- The nonzero form premise itself excludes the zero-dimensional case. -/
theorem index_nonempty (s : SourceData H ι) : Nonempty ι := by
  obtain ⟨i, j, hij⟩ := FormMultiplierCharacter.exists_nonzero_entry s.form_ne_zero
  exact ⟨i⟩

theorem dimension_pos (s : SourceData H ι) : 0 < Fintype.card ι :=
  Fintype.card_pos_iff.mpr (index_nonempty s)

/-- An entry point spelling out the pointwise source equation. -/
def ofRepresentation (ρ : H →* MatUnit ι) (B : Mat ι) (hB : B ≠ 0)
    (hpres : ∀ h : H, ∃ c : ℂ,
      c ≠ 0 ∧ (ρ h : Mat ι).transpose * B * (ρ h : Mat ι) = c • B)
    (hunitary : ∀ h, FiniteFormExtension.IsUnitaryMatrix (ρ h : Mat ι)) :
    SourceData H ι where
  representation := ρ
  form := B
  form_ne_zero := hB
  projective_form := hpres
  unitary := hunitary

/-- Multiplicativity follows from the representation and the nonzero form. -/
def multiplier (s : SourceData H ι) : H →* ℂˣ :=
  FormMultiplierCharacter.multiplierCharacter s.representation s.form
    s.form_ne_zero s.projective_form

theorem multiplier_equation (s : SourceData H ι) (h : H) :
    (s.representation h : Mat ι).transpose * s.form *
      (s.representation h : Mat ι) = (multiplier s h : ℂ) • s.form :=
  FormMultiplierCharacter.multiplierCharacter_equation s.representation s.form
    s.form_ne_zero s.projective_form h

theorem multiplier_norm_one (s : SourceData H ι) (h : H) :
    ‖(multiplier s h : ℂ)‖ = 1 :=
  FiniteFormExtension.finiteCharacter_norm_one (multiplier s) h

/-- The whole square-root extension of the DERIVED multiplier. -/
abbrev Extension (s : SourceData H ι) :=
  FiniteFormExtension.Extension (multiplier s)

def projection (s : SourceData H ι) : Extension s →* H :=
  FiniteFormExtension.projection (multiplier s)

theorem projection_surjective (s : SourceData H ι) :
    Function.Surjective (projection s) :=
  FiniteFormExtension.projection_surjective (multiplier s)

theorem extension_finite (s : SourceData H ι) : Finite (Extension s) := by
  infer_instance

theorem projection_fiber_card_le_two (s : SourceData H ι) (h : H) :
    Nat.card {x : Extension s // projection s x = h} ≤ 2 :=
  FiniteFormExtension.projection_fiber_card_le_two (multiplier s) h

theorem projection_fiber_card_eq_two (s : SourceData H ι) (h : H) :
    Nat.card {x : Extension s // projection s x = h} = 2 :=
  FiniteFormExtension.projection_fiber_card_eq_two (multiplier s) h

theorem extension_card (s : SourceData H ι) :
    Fintype.card (Extension s) = 2 * Fintype.card H :=
  FiniteFormExtension.extension_card (multiplier s)

theorem projection_kernel_central (s : SourceData H ι) (x : Extension s)
    (hx : projection s x = 1) (y : Extension s) : x * y = y * x :=
  FiniteFormExtension.kernel_central (multiplier s) x hx y

/-- This is a genuine representation, not separately chosen representatives. -/
def normalizedRepresentation (s : SourceData H ι) : Extension s →* MatUnit ι :=
  FiniteFormExtension.normalizedRepresentation (multiplier s) s.representation

theorem normalized_preserves_form (s : SourceData H ι) (x : Extension s) :
    FiniteMoment.PreservesBilinearForm s.form
      (normalizedRepresentation s x : Mat ι) :=
  FiniteFormExtension.normalized_preserves_form (multiplier s) s.representation
    s.form (multiplier_equation s) x

theorem normalized_unitary (s : SourceData H ι) (x : Extension s) :
    FiniteFormExtension.IsUnitaryMatrix (normalizedRepresentation s x : Mat ι) :=
  FiniteFormExtension.normalized_unitary (multiplier s) s.representation s.unitary x

theorem normalized_fourthMoment (s : SourceData H ι) :
    FiniteMoment.fourthMoment (fun x : Extension s =>
      (normalizedRepresentation s x : Mat ι)) =
      FiniteMoment.fourthMoment (fun h : H => (s.representation h : Mat ι)) :=
  FiniteFormExtension.normalized_fourthMoment (multiplier s) s.representation

theorem normalized_projective_image (s : SourceData H ι) :
    Set.range (fun x : Extension s =>
      FiniteFormExtension.projectiveClass (normalizedRepresentation s x)) =
      Set.range (fun h : H => FiniteFormExtension.projectiveClass (s.representation h)) :=
  FiniteFormExtension.normalized_projective_image (multiplier s) s.representation

/-- The actual subgroup of normalized invertible matrices. -/
def normalizedImage (s : SourceData H ι) : Subgroup (MatUnit ι) :=
  (normalizedRepresentation s).range

abbrev Image (s : SourceData H ι) := ↥(normalizedImage s)

/-- The canonical surjective group map to the actual matrix image. -/
def imageProjection (s : SourceData H ι) : Extension s →* Image s :=
  (normalizedRepresentation s).rangeRestrict

theorem imageProjection_surjective (s : SourceData H ι) :
    Function.Surjective (imageProjection s) :=
  (normalizedRepresentation s).rangeRestrict_surjective

/-- Finiteness is obtained from the finite extension, not from the ambient
matrix group (which is generally infinite). -/
instance imageFintype (s : SourceData H ι) : Fintype (Image s) := by
  classical
  exact Fintype.ofSurjective (imageProjection s) (imageProjection_surjective s)

theorem image_finite (s : SourceData H ι) : Finite (Image s) := by
  infer_instance

/-- The faithful inclusion of the image subgroup into matrix units. -/
def imageRepresentation (s : SourceData H ι) : Image s →* MatUnit ι :=
  (normalizedImage s).subtype

theorem imageRepresentation_injective (s : SourceData H ι) :
    Function.Injective (imageRepresentation s) := by
  intro A B h
  exact Subtype.ext h

@[simp] theorem imageRepresentation_imageProjection
    (s : SourceData H ι) (x : Extension s) :
    imageRepresentation s (imageProjection s x) = normalizedRepresentation s x := rfl

def imageMatrix (s : SourceData H ι) (A : Image s) : Mat ι :=
  (imageRepresentation s A : Mat ι)

@[simp] theorem imageMatrix_imageProjection (s : SourceData H ι) (x : Extension s) :
    imageMatrix s (imageProjection s x) = (normalizedRepresentation s x : Mat ι) := rfl

theorem image_preserves_form (s : SourceData H ι) (A : Image s) :
    FiniteMoment.PreservesBilinearForm s.form (imageMatrix s A) := by
  obtain ⟨x, rfl⟩ := imageProjection_surjective s A
  exact normalized_preserves_form s x

theorem image_unitary (s : SourceData H ι) (A : Image s) :
    FiniteFormExtension.IsUnitaryMatrix (imageMatrix s A) := by
  obtain ⟨x, rfl⟩ := imageProjection_surjective s A
  exact normalized_unitary s x

/-- The normalized representation need not be faithful. Its kernel is exactly
where the original matrix equals the root-coordinate scalar matrix. -/
theorem imageProjection_kernel_iff (s : SourceData H ι) (x : Extension s) :
    imageProjection s x = 1 ↔
      s.representation (projection s x) =
        FormConventionBridge.scalarMatrixUnit
          (FiniteFormExtension.rootCharacter (multiplier s) x) := by
  let c := FormConventionBridge.scalarMatrixUnit (ι := ι)
    (FiniteFormExtension.rootCharacter (multiplier s) x)
  constructor
  · intro hx
    have he : normalizedRepresentation s x = 1 := by
      simpa using congrArg (imageRepresentation s) hx
    change c⁻¹ * s.representation (projection s x) = 1 at he
    have he' : c⁻¹ * s.representation (projection s x) = c⁻¹ * c := by
      simpa using he
    exact mul_left_cancel he'
  · intro hx
    apply Subtype.ext
    change c⁻¹ * s.representation (projection s x) = 1
    change s.representation (projection s x) = c at hx
    rw [hx, inv_mul_cancel]

/-- Every scalar in the isometry image is a literal sign. Nonzero of the
form, not faithfulness of the original representation, supplies cancellation. -/
theorem scalar_image_eq_sign (s : SourceData H ι) (A : Image s) (c : ℂˣ)
    (hc : imageRepresentation s A = FormConventionBridge.scalarMatrixUnit c) :
    c = 1 ∨ c = -1 := by
  have hA : imageMatrix s A = (c : ℂ) • (1 : Mat ι) :=
    congrArg (fun u : MatUnit ι => (u : Mat ι)) hc
  have hp := image_preserves_form s A
  unfold FiniteMoment.PreservesBilinearForm at hp
  rw [hA] at hp
  simp only [Matrix.transpose_smul, Matrix.transpose_one, smul_mul_assoc,
    one_mul, mul_smul_comm, mul_one, smul_smul] at hp
  have hsq : (c : ℂ) ^ 2 = 1 := by
    apply FormMultiplierCharacter.scalar_smul_injective s.form_ne_zero
    simpa only [pow_two, one_smul] using hp
  rcases sq_eq_one_iff.mp hsq with h | h
  · exact Or.inl (Units.ext h)
  · exact Or.inr (Units.ext h)

/-- Exact description of the scalar kernel of the project's explicit quotient.
This does not identify the extension itself with its faithful matrix image. -/
theorem image_projective_scalar_kernel (s : SourceData H ι) (A : Image s) :
    FiniteFormExtension.projectiveClass (imageRepresentation s A) =
        FiniteFormExtension.projectiveClass (1 : MatUnit ι) ↔
      imageRepresentation s A = 1 ∨
        imageRepresentation s A = FormConventionBridge.scalarMatrixUnit (-1) := by
  constructor
  · intro h
    obtain ⟨c, hc⟩ := Quotient.exact h
    simp only [mul_one] at hc
    rcases scalar_image_eq_sign s A c hc with hc1 | hc1
    · left
      simpa only [hc1, FiniteFormExtension.scalarUnit_one] using hc
    · exact Or.inr (hc1 ▸ hc)
  · intro h
    apply Quotient.sound
    rcases h with h | h
    · exact ⟨1, by simpa using h⟩
    · exact ⟨-1, by simpa using h⟩

/-- Uniform averages over the extension and its actual image agree because
imageProjection is a finite surjective homomorphism. No injectivity of the
original representation, or of the normalized one, is assumed. -/
theorem extension_fourthMoment_eq_image (s : SourceData H ι) :
    FiniteMoment.fourthMoment (fun x : Extension s =>
      (normalizedRepresentation s x : Mat ι)) =
      FiniteMoment.fourthMoment (imageMatrix s) := by
  simpa only [imageMatrix_imageProjection] using
    (FiniteMoment.fourthMoment_surjective_hom (imageProjection s)
      (imageProjection_surjective s) (imageMatrix s))

theorem image_fourthMoment (s : SourceData H ι) :
    FiniteMoment.fourthMoment (imageMatrix s) =
      FiniteMoment.fourthMoment (fun h : H => (s.representation h : Mat ι)) :=
  (extension_fourthMoment_eq_image s).symm.trans (normalized_fourthMoment s)

/-- Equality of projective image SETS in the explicit scalar quotient. -/
theorem image_projective_image (s : SourceData H ι) :
    Set.range (fun A : Image s =>
      FiniteFormExtension.projectiveClass (imageRepresentation s A)) =
      Set.range (fun h : H => FiniteFormExtension.projectiveClass (s.representation h)) := by
  calc
    _ = Set.range (fun x : Extension s =>
        FiniteFormExtension.projectiveClass (normalizedRepresentation s x)) := by
      ext q
      constructor
      · rintro ⟨A, rfl⟩
        obtain ⟨x, rfl⟩ := imageProjection_surjective s A
        exact ⟨x, rfl⟩
      · rintro ⟨x, rfl⟩
        exact ⟨imageProjection s x, rfl⟩
    _ = _ := normalized_projective_image s

/-- All image conclusions assembled, with only the actual source data as input. -/
theorem normalization (s : SourceData H ι) :
    Finite (Image s) ∧
    (∀ A : Image s, FiniteFormExtension.IsUnitaryMatrix (imageMatrix s A) ∧
      FiniteMoment.PreservesBilinearForm s.form (imageMatrix s A)) ∧
    Set.range (fun A : Image s =>
      FiniteFormExtension.projectiveClass (imageRepresentation s A)) =
      Set.range (fun h : H => FiniteFormExtension.projectiveClass (s.representation h)) ∧
    FiniteMoment.fourthMoment (imageMatrix s) =
      FiniteMoment.fourthMoment (fun h : H => (s.representation h : Mat ι)) :=
  ⟨image_finite s, fun A => ⟨image_unitary s A, image_preserves_form s A⟩,
    image_projective_image s, image_fourthMoment s⟩

/-- A direct source-hypothesis entry point; no coherent multiplier is requested. -/
theorem source_form_normalization (ρ : H →* MatUnit ι) (B : Mat ι) (hB : B ≠ 0)
    (hpres : ∀ h : H, ∃ c : ℂ,
      c ≠ 0 ∧ (ρ h : Mat ι).transpose * B * (ρ h : Mat ι) = c • B)
    (hunitary : ∀ h, FiniteFormExtension.IsUnitaryMatrix (ρ h : Mat ι)) :
    let s := ofRepresentation ρ B hB hpres hunitary
    Finite (Image s) ∧
    (∀ A : Image s, FiniteFormExtension.IsUnitaryMatrix (imageMatrix s A) ∧
      FiniteMoment.PreservesBilinearForm B (imageMatrix s A)) ∧
    Set.range (fun A : Image s =>
      FiniteFormExtension.projectiveClass (imageRepresentation s A)) =
      Set.range (fun h : H => FiniteFormExtension.projectiveClass (ρ h)) ∧
    FiniteMoment.fourthMoment (imageMatrix s) =
      FiniteMoment.fourthMoment (fun h : H => (ρ h : Mat ι)) :=
  normalization (ofRepresentation ρ B hB hpres hunitary)

section InverseTensor

/-- Nondegeneracy enters only here, as an actual invertible representative of
the same form. The inverse tensor matrix has the SAME multiplier, not its inverse. -/
theorem original_tensor_inverse (s : SourceData H ι) (B : MatUnit ι)
    (hB : (B : Mat ι) = s.form) (h : H) :
    (s.representation h : Mat ι) * ((B⁻¹ : MatUnit ι) : Mat ι) *
      (s.representation h : Mat ι).transpose =
      (multiplier s h : ℂ) • ((B⁻¹ : MatUnit ι) : Mat ι) := by
  exact FiniteFormExtension.original_tensor_inverse (multiplier s) s.representation B
    (fun g => by simpa only [hB] using multiplier_equation s g) h

theorem normalized_preserves_inverse_tensor (s : SourceData H ι) (B : MatUnit ι)
    (hB : (B : Mat ι) = s.form) (x : Extension s) :
    (normalizedRepresentation s x : Mat ι) * ((B⁻¹ : MatUnit ι) : Mat ι) *
      (normalizedRepresentation s x : Mat ι).transpose = ((B⁻¹ : MatUnit ι) : Mat ι) := by
  exact FiniteFormExtension.normalized_preserves_inverse_tensor
    (multiplier s) s.representation B
    (fun g => by simpa only [hB] using multiplier_equation s g) x

theorem image_preserves_inverse_tensor (s : SourceData H ι) (B : MatUnit ι)
    (hB : (B : Mat ι) = s.form) (A : Image s) :
    imageMatrix s A * ((B⁻¹ : MatUnit ι) : Mat ι) * (imageMatrix s A).transpose =
      ((B⁻¹ : MatUnit ι) : Mat ι) := by
  obtain ⟨x, rfl⟩ := imageProjection_surjective s A
  exact normalized_preserves_inverse_tensor s B hB x

end InverseTensor

end

end AdditiveDichotomyRebuild.SourceFormNormalization
