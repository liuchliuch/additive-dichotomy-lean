import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimpleDegree

/-! A form-preserving matrix representation has an ordinary linear
adjoint involution commuting with literal conjugation. A subgroup
average is fixed by this involution. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open FiniteMomentCommutant NativePauliMomentOrbits NativeExtraspecialOperatorBasis
open NativeClassTwoOperatorSystemRepresentatives Representation Module
open scoped Matrix BigOperators
noncomputable section
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

variable {G ι : Type*} [Group G] [Fintype ι] [DecidableEq ι]

private theorem formUnits_mul_inv (B : MatUnit ι) : (B : Mat ι) * (↑B⁻¹ : Mat ι) = 1 := B.val_inv

private theorem formUnits_inv_mul (B : MatUnit ι) : (↑B⁻¹ : Mat ι) * (B : Mat ι) = 1 := B.inv_val

/-- The adjoint relative to the actual invertible invariant tensor. -/
def formAdjoint (B : MatUnit ι) : Module.End ℂ (Mat ι) where
  toFun M := (B : Mat ι) * M.transpose * (↑B⁻¹ : Mat ι)
  map_add' X Y := by
    simp only [Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by
    simp only [RingHom.id_apply, Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul]

theorem formAdjoint_apply (B : MatUnit ι) (M : Mat ι) :
    formAdjoint B M = (B : Mat ι) * M.transpose * (↑B⁻¹ : Mat ι) := rfl

theorem formAdjoint_one (B : MatUnit ι) : formAdjoint B 1 = 1 := by
  rw [formAdjoint_apply, Matrix.transpose_one, Matrix.mul_one, formUnits_mul_inv B]

theorem formAdjoint_trace (B : MatUnit ι) (M : Mat ι) :
    Matrix.trace (formAdjoint B M) = Matrix.trace M := by
  rw [formAdjoint_apply, Matrix.trace_mul_comm, ← mul_assoc, formUnits_inv_mul B, Matrix.one_mul,
    Matrix.trace_transpose]

theorem formAdjoint_involutive (B : MatUnit ι) {s : ℂ} (hs : s ^ 2 = 1)
    (hB : (B : Mat ι).transpose = s • (B : Mat ι)) :
    Function.Involutive (formAdjoint B) := by
  have hright : (B : Mat ι).transpose * (↑B⁻¹ : Mat ι) = s • (1 : Mat ι) := by
    rw [hB, Matrix.smul_mul, formUnits_mul_inv B]
  have hleft0 : s • ((B : Mat ι) * (↑B⁻¹ : Mat ι).transpose) = 1 := by
    have h := congrArg Matrix.transpose (formUnits_inv_mul B)
    simpa only [Matrix.transpose_mul, hB, Matrix.smul_mul, Matrix.transpose_one] using h
  have hleft : (B : Mat ι) * (↑B⁻¹ : Mat ι).transpose = s • (1 : Mat ι) := by
    have h := congrArg (s • ·) hleft0
    rwa [smul_smul, ← pow_two, hs, one_smul] at h
  intro M
  simp only [formAdjoint_apply, Matrix.transpose_mul, Matrix.transpose_transpose]
  calc
    _ = ((B : Mat ι) * (↑B⁻¹ : Mat ι).transpose) * M *
          ((B : Mat ι).transpose * (↑B⁻¹ : Mat ι)) := by simp [mul_assoc]
    _ = M := by
      rw [hleft, hright, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one,
        smul_smul, ← pow_two, hs, one_smul]

private theorem unit_form_intertwining (u : G →* MatUnit ι) (B : MatUnit ι)
    (hB : ∀ g, (u g : Mat ι) * (B : Mat ι) * (u g : Mat ι).transpose = (B : Mat ι))
    (g : G) : (u g : Mat ι) * (B : Mat ι) = (B : Mat ι) * (↑(u g)⁻¹ : Mat ι).transpose := by
  have hInv : (u g : Mat ι).transpose * (↑(u g)⁻¹ : Mat ι).transpose = 1 := by
    rw [← Matrix.transpose_mul, formUnits_inv_mul (u g), Matrix.transpose_one]
  calc
    _ = ((u g : Mat ι) * (B : Mat ι) * (u g : Mat ι).transpose) *
          (↑(u g)⁻¹ : Mat ι).transpose := by rw [mul_assoc _ ((u g : Mat ι).transpose), hInv, mul_one]
    _ = _ := by rw [hB]

theorem formAdjoint_representation (u : G →* MatUnit ι) (B : MatUnit ι)
    (hB : ∀ g, (u g : Mat ι) * (B : Mat ι) * (u g : Mat ι).transpose = (B : Mat ι))
    (g : G) : formAdjoint B (u g : Mat ι) = (u g⁻¹ : Mat ι) := by
  have hg := unit_form_intertwining u B hB g⁻¹
  rw [map_inv, inv_inv] at hg
  rw [formAdjoint_apply, ← hg, mul_assoc, formUnits_mul_inv B, mul_one, map_inv]

theorem formAdjoint_conjugation (u : G →* MatUnit ι) (B : MatUnit ι)
    (hB : ∀ g, (u g : Mat ι) * (B : Mat ι) * (u g : Mat ι).transpose = (B : Mat ι))
    (g : G) (M : Mat ι) :
    formAdjoint B (conjugationRepresentation u g M) =
      conjugationRepresentation u g (formAdjoint B M) := by
  have hl := (unit_form_intertwining u B hB g).symm
  have hr : (u g : Mat ι).transpose * (↑B⁻¹ : Mat ι) =
      (↑B⁻¹ : Mat ι) * (↑(u g)⁻¹ : Mat ι) := by
    have he := unit_form_intertwining u B hB g⁻¹
    rw [map_inv, inv_inv] at he
    calc
      _ = (↑B⁻¹ : Mat ι) * ((B : Mat ι) * (u g : Mat ι).transpose) * (↑B⁻¹ : Mat ι) := by
        rw [← mul_assoc, formUnits_inv_mul B, Matrix.one_mul]

      _ = (↑B⁻¹ : Mat ι) * ((↑(u g)⁻¹ : Mat ι) * ((B : Mat ι) * (↑B⁻¹ : Mat ι))) := by
        rw [← he]
        simp [mul_assoc]
      _ = _ := by rw [formUnits_mul_inv B, Matrix.mul_one]
  change (B : Mat ι) * ((u g : Mat ι) * M * (↑(u g)⁻¹ : Mat ι)).transpose * (↑B⁻¹ : Mat ι) =
    (u g : Mat ι) * ((B : Mat ι) * M.transpose * (↑B⁻¹ : Mat ι)) * (↑(u g)⁻¹ : Mat ι)
  rw [Matrix.transpose_mul, Matrix.transpose_mul]
  calc
    _ = ((B : Mat ι) * (↑(u g)⁻¹ : Mat ι).transpose) * M.transpose *
          ((u g : Mat ι).transpose * (↑B⁻¹ : Mat ι)) := by simp [mul_assoc]
    _ = _ := by rw [hl, hr]; simp [mul_assoc]

variable [Fintype G]

/-- The literal invariant tensor supplied with the moment-three source
is invertible and has a symmetric or alternating transpose sign. -/
theorem moment_three_actual_form_unit_and_sign (ρ : G →* Matrix.unitaryGroup ι ℂ)
    (hd : 2 ≤ Fintype.card ι) (B : Mat ι) (hB0 : B ≠ 0)
    (hB : ∀ g, (ρ g).val * B * (ρ g).val.transpose = B)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3) :
    IsUnit B ∧ (B.transpose = B ∨ B.transpose = -B) := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  let u := matrixUnitHom ρ
  have hu (g : G) : ((u g : Mat ι)).conjTranspose * (u g : Mat ι) = 1 := (ρ g).property.1
  have hirr : IsIrreducible (MultiplicityBellForms.representation ρ) :=
    SmallMomentIrreducibility.isIrreducible_of_fourthMoment_lt_four u hu (by
      change FiniteMoment.fourthMoment (fun g => (ρ g).val) < 4
      rw [hm]
      norm_num)
  have hT : B ∈ MultiplicityBellForms.tensorSpace ρ 1 := by
    intro g
    simpa using hB g
  exact ⟨MultiplicityBellForms.tensor_isUnit ρ 1 hT hB0,
    MultiplicityBellForms.tensor_transpose_eq_or_neg ρ 1 hT hB0⟩

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
