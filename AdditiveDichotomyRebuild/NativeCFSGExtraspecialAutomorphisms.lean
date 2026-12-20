import CFSG.FeitThompson.Representations.ExtraspecialCentralCharacterUniqueness
import CFSG.FeitThompson.Representations.ExtraspecialAbelianNormalSqrtIndex
import AdditiveDichotomyRebuild.NativeClassTwoOperatorSystemDimension
import AdditiveDichotomyRebuild.NativePrimitiveNormalRestrictionTypes
import AdditiveDichotomyRebuild.NativeTensorAlgebraNormalizerBlocks
import AdditiveDichotomyRebuild.NativeExtraspecialProjectiveCentralizer

/-! CFSG's extraspecial central-character uniqueness applied to the original
faithful irreducible matrix representation.  The polarization and central
character are constructed internally.  Center-fixing group automorphisms
therefore have actual matrix implementers, unique after quotienting scalars.
-/
namespace AdditiveDichotomyRebuild.NativeCFSGExtraspecialAutomorphisms
open Representation NativeClassTwoOperatorSystemDimension
open NativeExtraspecialOperatorBasis
noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

variable {P ι : Type*} [Group P] [Fintype P] [DecidableEq P]
  [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- Automorphisms fixing every element of the actual center. -/
def centerFixingAut (P : Type*) [Group P] : Subgroup (MulAut P) where
  carrier := {a | ∀ z : Subgroup.center P, a (z : P) = z}
  one_mem' := by intro z; rfl
  mul_mem' := by
    intro a b ha hb z
    change a (b (z : P)) = z
    rw [hb z, ha z]
  inv_mem' := by
    intro a ha z
    apply a.injective
    simpa only [MulAut.apply_inv_self] using (ha z).symm

variable (ρ : P →* Matrix.unitaryGroup ι ℂ)
  [IsIrreducible (MultiplicityBellForms.representation ρ)]

/-- Faithfulness makes the Schur character nontrivial; this is a conclusion,
not an additional central-character certificate supplied to the theorem. -/
theorem centerScalar_ne_one {p : ℕ} (hP : CFSG.FeitThompson.IsExtraspecial p P)
    (hf : Function.Injective ρ) : centerScalar ρ ≠ 1 := by
  have : Nontrivial (Subgroup.center P) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by
      simpa only [← Nat.card_eq_fintype_card, hP.card_center] using hP.prime.one_lt)
  obtain ⟨z, hz⟩ := exists_ne (1 : Subgroup.center P)
  intro h
  apply hz
  apply centerScalar_injective ρ hf
  simp [h]

private theorem centerScalar_action (z : Subgroup.center P) (x : ι → ℂ) :
    MultiplicityBellForms.representation ρ (z : P) x = (centerScalar ρ z : ℂ) • x := by
  change Matrix.toLin' (ρ (z : P)).val x = _
  rw [centerScalar_spec]
  simp

/-- Actual intertwining equivalence with the twist by a center-fixing
automorphism, obtained from CFSG's polarization and uniqueness theorems. -/
theorem exists_twist_intertwiner {p : ℕ} (hP : CFSG.FeitThompson.IsExtraspecial p P)
    (hf : Function.Injective ρ) (a : centerFixingAut P) :
    ∃ f : (ι → ℂ) ≃ₗ[ℂ] (ι → ℂ), ∀ (g : P) (x : ι → ℂ),
      f (MultiplicityBellForms.representation ρ g x) =
        MultiplicityBellForms.representation ρ (a.val g) (f x) := by
  obtain ⟨n, B, _, _, _, hZB, _, hPB, hBZ, hCB⟩ :=
    hP.exists_abelian_normal_polarization
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hP.prime.ne_zero
  exact CFSG.FeitThompson.ExtraspecialWeight.exists_linearEquiv_comm_of_centerChar
    (ρ₁ := MultiplicityBellForms.representation ρ)
    (ρ₂ := (MultiplicityBellForms.representation ρ).comp a.val.toMonoidHom)
    hP hZB hCB hPB hBZ hp inferInstance inferInstance (centerScalar ρ)
    (centerScalar_ne_one ρ hP hf) (centerScalar_action ρ) (by
      intro z x
      change MultiplicityBellForms.representation ρ (a.val (z : P)) x = _
      rw [a.property z]
      exact centerScalar_action ρ z x)

/-- A literal invertible matrix implements the given group automorphism. -/
def Implements (a : MulAut P) (A : (Matrix ι ι ℂ)ˣ) : Prop :=
  ∀ g : P, (A : Matrix ι ι ℂ) * (ρ g).val = (ρ (a g)).val * (A : Matrix ι ι ℂ)

/-- No matrix implementer is assumed: CFSG constructs one from the original
faithful irreducible extraspecial action. -/
theorem exists_implementer {p : ℕ} (hP : CFSG.FeitThompson.IsExtraspecial p P)
    (hf : Function.Injective ρ) (a : centerFixingAut P) :
    ∃ A : (Matrix ι ι ℂ)ˣ, Implements ρ a.val A := by
  obtain ⟨f, hf⟩ := exists_twist_intertwiner ρ hP hf a
  let A : (Matrix ι ι ℂ)ˣ :=
    Units.map (LinearMap.toMatrixAlgEquiv' :
      Module.End ℂ (ι → ℂ) ≃ₐ[ℂ] Matrix ι ι ℂ).toMonoidHom
      (LinearMap.GeneralLinearGroup.ofLinearEquiv f)
  refine ⟨A, fun g => ?_⟩
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_mul, Matrix.toLin'_mul]
  have hA : Matrix.toLin' (A : Matrix ι ι ℂ) = (f : Module.End ℂ (ι → ℂ)) :=
    Matrix.toLin'_toMatrix' _
  rw [hA]
  apply LinearMap.ext
  intro x
  exact hf g x

theorem implements_one : Implements ρ 1 1 := by
  intro g
  simp

theorem Implements.mul {a b : MulAut P} {A B : (Matrix ι ι ℂ)ˣ}
    (hA : Implements ρ a A) (hB : Implements ρ b B) :
    Implements ρ (a * b) (A * B) := by
  intro g
  change (A : Matrix ι ι ℂ) * (B : Matrix ι ι ℂ) * (ρ g).val =
    (ρ (a (b g))).val * ((A : Matrix ι ι ℂ) * (B : Matrix ι ι ℂ))
  rw [mul_assoc, hB, ← mul_assoc, hA, mul_assoc]

/-- Schur's lemma removes every implementer choice in the scalar quotient. -/
theorem implementers_project_eq {a : MulAut P} {A B : (Matrix ι ι ℂ)ˣ}
    (hA : Implements ρ a A) (hB : Implements ρ a B) : project A = project B := by
  let τ := Unitary.toUnits.comp ρ
  let σ := τ.comp a.toMonoidHom
  have : IsIrreducible (FiniteMomentCommutant.matrixRepresentation τ) :=
    (inferInstance : IsIrreducible (MultiplicityBellForms.representation ρ))
  obtain ⟨c, hc⟩ := NativeTensorAlgebraNormalizerBlocks.intertwiner_scalar_multiple
    τ σ A (B : Matrix ι ι ℂ) hA hB
  have hcn : c ≠ 0 := by
    intro hz
    simp [hz] at hc
  symm
  apply (project_eq_iff _ _).mpr
  refine ⟨Units.mk0 c hcn, ?_⟩
  apply Units.ext
  simpa only [Units.val_mul, scalarHom_val, Units.val_mk0,
    smul_mul_assoc, one_mul] using hc

variable {p : ℕ} (hP : CFSG.FeitThompson.IsExtraspecial p P) (hf : Function.Injective ρ)

/-- A chosen actual implementer; its projective image is independent of this
choice by `implementers_project_eq`. -/
def implementer (a : centerFixingAut P) : (Matrix ι ι ℂ)ˣ :=
  Classical.choose (exists_implementer ρ hP hf a)

theorem implementer_spec (a : centerFixingAut P) :
    Implements ρ a.val (implementer ρ hP hf a) :=
  Classical.choose_spec (exists_implementer ρ hP hf a)

/-- The actual projective action of all center-fixing automorphisms on the
original representation.  Neither a lift nor multiplicativity of lifts is
assumed; both are proved from CFSG uniqueness and Schur's lemma. -/
def projectiveAction : centerFixingAut P →* ProjectiveMatrixGroup ι where
  toFun a := project (implementer ρ hP hf a)
  map_one' := by
    simpa only [map_one] using
      implementers_project_eq ρ (implementer_spec ρ hP hf 1) (implements_one ρ)
  map_mul' a b := by
    rw [← map_mul]
    exact implementers_project_eq ρ (implementer_spec ρ hP hf (a * b))
      ((implementer_spec ρ hP hf a).mul ρ (implementer_spec ρ hP hf b))

/-- Every automorphism in the constructed action is realized by literal
conjugation on every original represented group element. -/
theorem implementer_conjugation (a : centerFixingAut P) (g : P) :
    (implementer ρ hP hf a : Matrix ι ι ℂ) * (ρ g).val *
      (↑((implementer ρ hP hf a)⁻¹) : Matrix ι ι ℂ) = (ρ (a.val g)).val := by
  have he : implementer ρ hP hf a * Unitary.toUnits (ρ g) =
      Unitary.toUnits (ρ (a.val g)) * implementer ρ hP hf a :=
    Units.ext (implementer_spec ρ hP hf a g)
  have he' : implementer ρ hP hf a * Unitary.toUnits (ρ g) *
      (implementer ρ hP hf a)⁻¹ = Unitary.toUnits (ρ (a.val g)) := by
    rw [he]
    simp only [mul_assoc, mul_inv_cancel, mul_one]
  simpa only [Units.val_mul, Matrix.coe_units_inv, Unitary.val_toUnits_apply]
    using congrArg Units.val he'

theorem projectiveAction_conjugation (a : centerFixingAut P) (g : P) :
    projectiveAction ρ hP hf a * project (Unitary.toUnits (ρ g)) *
      (projectiveAction ρ hP hf a)⁻¹ = project (Unitary.toUnits (ρ (a.val g))) := by
  change project (implementer ρ hP hf a) * project (Unitary.toUnits (ρ g)) *
      (project (implementer ρ hP hf a))⁻¹ = _
  rw [← map_inv, ← map_mul, ← map_mul]
  congr 1
  apply Units.ext
  exact implementer_conjugation ρ hP hf a g

/-- Faithfulness of the original representation makes this projective action
faithful as well.  Scalar matrices induce only the identity automorphism. -/
theorem projectiveAction_injective : Function.Injective (projectiveAction ρ hP hf) := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply le_antisymm ?_ bot_le
  intro a ha
  change a = 1
  change project (implementer ρ hP hf a) = 1 at ha
  obtain ⟨c, hc⟩ := (project_eq_iff (implementer ρ hP hf a) 1).mp
    (by simpa only [map_one] using ha)
  have hscalar : implementer ρ hP hf a = scalarHom c := by simpa using hc
  apply Subtype.ext
  apply MulEquiv.ext
  intro g
  apply hf
  apply Subtype.ext
  have he : implementer ρ hP hf a * Unitary.toUnits (ρ g) =
      Unitary.toUnits (ρ (a.val g)) * implementer ρ hP hf a :=
    Units.ext (implementer_spec ρ hP hf a g)
  rw [hscalar] at he
  have hr : Unitary.toUnits (ρ (a.val g)) = Unitary.toUnits (ρ g) :=
    mul_right_cancel (he.symm.trans
      (FormConventionBridge.scalarMatrixUnit_commute c (Unitary.toUnits (ρ g))))
  exact congrArg Units.val hr

end
end AdditiveDichotomyRebuild.NativeCFSGExtraspecialAutomorphisms
