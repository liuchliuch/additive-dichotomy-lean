import AdditiveDichotomyRebuild.NativeClassTwoOperatorSystemPairing

/-! Actual unitary matrix lifts of the central quotient, with their literal
scalar conjugation equations.  No operator-basis or cardinality data are
used in choosing these representatives. -/
namespace AdditiveDichotomyRebuild.NativeClassTwoOperatorSystemRepresentatives
open NativeClassTwoOperatorSystemPairing NativeExtraspecialOperatorBasis
open scoped commutatorElement
noncomputable section

variable {P ι : Type*} [Group P] [Fintype ι] [DecidableEq ι]

/-- The original unitary representation regarded as invertible matrices. -/
def matrixUnitHom (ρ : P →* Matrix.unitaryGroup ι ℂ) : P →* (Matrix ι ι ℂ)ˣ :=
  Unitary.toUnits.comp ρ

@[simp] theorem matrixUnitHom_val (ρ : P →* Matrix.unitaryGroup ι ℂ) (a : P) :
    (matrixUnitHom ρ a : Matrix ι ι ℂ) = (ρ a).val := rfl

/-- Each representative is the image of an actual group element. -/
def representative (ρ : P →* Matrix.unitaryGroup ι ℂ) (q : CentralQuotient P) :
    (Matrix ι ι ℂ)ˣ := matrixUnitHom ρ (representativeElement q)

theorem representative_unitary (ρ : P →* Matrix.unitaryGroup ι ℂ)
    (q : CentralQuotient P) :
    FiniteFormExtension.IsUnitaryMatrix (representative ρ q : Matrix ι ι ℂ) :=
  ⟨(ρ (representativeElement q)).property.1,(ρ (representativeElement q)).property.2⟩

theorem matrixUnitHom_center_scalar (ρ : P →* Matrix.unitaryGroup ι ℂ)
    (χ : Subgroup.center P →* ℂˣ)
    (hχ : ∀ z : Subgroup.center P,
      (ρ z.val).val = (χ z : ℂ) • (1 : Matrix ι ι ℂ)) (z : Subgroup.center P) :
    matrixUnitHom ρ z.val = scalarHom (χ z) := by
  apply Units.ext
  exact hχ z

/-- Literal conjugation by an actual lift is multiplication by the
commutator pairing, with the orientation required by `System`. -/
theorem representative_conjugation
    (ρ : P →* Matrix.unitaryGroup ι ℂ)
    (hc : ∀ a b : P, ⁅a,b⁆ ∈ Subgroup.center P)
    (χ : Subgroup.center P →* ℂˣ)
    (hχ : ∀ z : Subgroup.center P,
      (ρ z.val).val = (χ z : ℂ) • (1 : Matrix ι ι ℂ))
    (g q : CentralQuotient P) :
    representative ρ g * representative ρ q * (representative ρ g)⁻¹ =
      scalarHom (pairing hc χ q g) * representative ρ q := by
  rw [pairing_representatives]
  let a := representativeElement g
  let b := representativeElement q
  change matrixUnitHom ρ a * matrixUnitHom ρ b * (matrixUnitHom ρ a)⁻¹ =
    scalarHom (χ (centralCommutator hc a b)) * matrixUnitHom ρ b
  calc
    _ = matrixUnitHom ρ (a*b*a⁻¹) := by rw [map_mul,map_mul,map_inv]
    _ = matrixUnitHom ρ (⁅a,b⁆*b) := by
      congr 1
      simp [commutatorElement_def,mul_assoc]
    _ = matrixUnitHom ρ ⁅a,b⁆ * matrixUnitHom ρ b := map_mul _ _ _
    _ = _ := congrArg (fun u => u * matrixUnitHom ρ b)
      (matrixUnitHom_center_scalar ρ χ hχ (centralCommutator hc a b))

end
end AdditiveDichotomyRebuild.NativeClassTwoOperatorSystemRepresentatives
