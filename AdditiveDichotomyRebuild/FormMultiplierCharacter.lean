import AdditiveDichotomyRebuild.FiniteMoment

/-!
# The multiplier character of a bilinear form

If a matrix representation preserves a nonzero bilinear form B up to
a nonzero scalar at each group element, the scalar is unique.
The representation law then makes these scalars a character, which
defines the finite square-root extension when the group is finite.
-/

namespace AdditiveDichotomyRebuild.FormMultiplierCharacter

noncomputable section

variable {ι H : Type*} [Fintype ι] [DecidableEq ι] [Group H]

abbrev Mat := Matrix ι ι ℂ

/-- A nonzero matrix has a nonzero entry; no basis coordinate is preselected. -/
theorem exists_nonzero_entry {B : Mat (ι := ι)} (hB : B ≠ 0) :
    ∃ i j, B i j ≠ 0 := by
  classical
  by_contra h
  push Not at h
  apply hB
  ext i j
  exact h i j

/-- Uniqueness of the scalar on a nonzero form matrix. -/
theorem scalar_smul_injective {B : Mat (ι := ι)} (hB : B ≠ 0) :
    Function.Injective (fun c : ℂ => c • B) := by
  intro c d h
  obtain ⟨i, j, hij⟩ := exists_nonzero_entry hB
  have he : c * B i j = d * B i j := congrArg (fun M : Mat (ι := ι) => M i j) h
  exact mul_right_cancel₀ hij he

/-- The source-level premise only supplies a scalar separately at each group
member, with no coherence or character assumed. -/
def PreservesFormProjectively (ρ : H →* (Mat (ι := ι))ˣ) (B : Mat (ι := ι)) : Prop :=
  ∀ h : H, ∃ c : ℂ,
    FiniteMoment.PreservesBilinearFormUpToScalar B (ρ h : Mat (ι := ι)) c

/-- Pointwise chosen scalars, before proving their coherence. -/
def chosenMultiplier (ρ : H →* (Mat (ι := ι))ˣ) (B : Mat (ι := ι))
    (hpres : PreservesFormProjectively ρ B) (h : H) : ℂˣ :=
  Units.mk0 (Classical.choose (hpres h)) (Classical.choose_spec (hpres h)).1

theorem chosenMultiplier_equation
    (ρ : H →* (Mat (ι := ι))ˣ) (B : Mat (ι := ι))
    (hpres : PreservesFormProjectively ρ B) (h : H) :
    (ρ h : Mat (ι := ι)).transpose * B * (ρ h : Mat (ι := ι)) =
      (chosenMultiplier ρ B hpres h : ℂ) • B :=
  (Classical.choose_spec (hpres h)).2

theorem chosenMultiplier_one
    (ρ : H →* (Mat (ι := ι))ˣ) (B : Mat (ι := ι))
    (hB : B ≠ 0) (hpres : PreservesFormProjectively ρ B) :
    chosenMultiplier ρ B hpres 1 = 1 := by
  apply Units.ext
  apply scalar_smul_injective hB
  have hp := chosenMultiplier_equation ρ B hpres 1
  simpa using hp.symm

theorem chosenMultiplier_mul
    (ρ : H →* (Mat (ι := ι))ˣ) (B : Mat (ι := ι))
    (hB : B ≠ 0) (hpres : PreservesFormProjectively ρ B) (g h : H) :
    chosenMultiplier ρ B hpres (g * h) =
      chosenMultiplier ρ B hpres g * chosenMultiplier ρ B hpres h := by
  apply Units.ext
  change (chosenMultiplier ρ B hpres (g * h) : ℂ) =
    (chosenMultiplier ρ B hpres g : ℂ) * (chosenMultiplier ρ B hpres h : ℂ)
  apply scalar_smul_injective hB
  calc
    (chosenMultiplier ρ B hpres (g * h) : ℂ) • B =
        (ρ (g * h) : Mat (ι := ι)).transpose * B * (ρ (g * h) : Mat (ι := ι)) :=
      (chosenMultiplier_equation ρ B hpres (g * h)).symm
    _ = (ρ h : Mat (ι := ι)).transpose *
        ((ρ g : Mat (ι := ι)).transpose * B * (ρ g : Mat (ι := ι))) * (ρ h : Mat (ι := ι)) := by
      simp only [map_mul, Units.val_mul, Matrix.transpose_mul, mul_assoc]
    _ = (ρ h : Mat (ι := ι)).transpose *
        ((chosenMultiplier ρ B hpres g : ℂ) • B) * (ρ h : Mat (ι := ι)) := by
      rw [chosenMultiplier_equation ρ B hpres g]
    _ = (chosenMultiplier ρ B hpres g : ℂ) •
        ((ρ h : Mat (ι := ι)).transpose * B * (ρ h : Mat (ι := ι))) := by
      simp only [mul_smul_comm, smul_mul_assoc]
    _ = (chosenMultiplier ρ B hpres g : ℂ) •
        ((chosenMultiplier ρ B hpres h : ℂ) • B) := by
      rw [chosenMultiplier_equation ρ B hpres h]
    _ = ((chosenMultiplier ρ B hpres g : ℂ) *
        (chosenMultiplier ρ B hpres h : ℂ)) • B := by rw [smul_smul]

/-- The unique multiplier character of the form. A pointwise choice
of square roots of its values need not be multiplicative. -/
def multiplierCharacter
    (ρ : H →* (Mat (ι := ι))ˣ) (B : Mat (ι := ι))
    (hB : B ≠ 0) (hpres : PreservesFormProjectively ρ B) : H →* ℂˣ where
  toFun := chosenMultiplier ρ B hpres
  map_one' := chosenMultiplier_one ρ B hB hpres
  map_mul' := chosenMultiplier_mul ρ B hB hpres

theorem multiplierCharacter_equation
    (ρ : H →* (Mat (ι := ι))ˣ) (B : Mat (ι := ι))
    (hB : B ≠ 0) (hpres : PreservesFormProjectively ρ B) (h : H) :
    (ρ h : Mat (ι := ι)).transpose * B * (ρ h : Mat (ι := ι)) =
      (multiplierCharacter ρ B hB hpres h : ℂ) • B :=
  chosenMultiplier_equation ρ B hpres h

/-- The character is uniquely determined by the actual representation/form,
not by the pointwise choice used in constructing it. -/
theorem multiplierCharacter_unique
    (ρ : H →* (Mat (ι := ι))ˣ) (B : Mat (ι := ι))
    (hB : B ≠ 0) (hpres : PreservesFormProjectively ρ B)
    (χ : H →* ℂˣ)
    (hχ : ∀ h, (ρ h : Mat (ι := ι)).transpose * B * (ρ h : Mat (ι := ι)) = (χ h : ℂ) • B) :
    multiplierCharacter ρ B hB hpres = χ := by
  apply MonoidHom.ext
  intro h
  apply Units.ext
  apply scalar_smul_injective hB
  exact (multiplierCharacter_equation ρ B hB hpres h).symm.trans (hχ h)

end

end AdditiveDichotomyRebuild.FormMultiplierCharacter
