import AdditiveDichotomyRebuild.NativeClassTwoOperatorSystemDimension
import AdditiveDichotomyRebuild.NativeClassTwoOperatorSystemRepresentatives

/-! A faithful irreducible finite unitary representation of a literal
class-two group produces the existing actual operator-basis `System`.
The scalar character, nondegenerate commutator pairing, representatives,
and dimension equality are all constructed from the representation. -/
namespace AdditiveDichotomyRebuild.NativeClassTwoOperatorSystem
open NativeClassTwoOperatorSystemPairing NativeClassTwoOperatorSystemRepresentatives
open NativeClassTwoOperatorSystemDimension
open scoped commutatorElement
noncomputable section

variable {P ι : Type*} [Group P] [Fintype P] [DecidableEq P]
  [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- The actual central quotient supplies every field of `System`; in
particular its cardinality and nondegenerate pairing are conclusions. -/
def operatorSystem (ρ : P →* Matrix.unitaryGroup ι ℂ)
    [Representation.IsIrreducible (MultiplicityBellForms.representation ρ)]
    (hf : Function.Injective ρ)
    (hc : ∀ a b : P, ⁅a,b⁆ ∈ Subgroup.center P) :
    letI := quotientCommGroup hc
    NativeExtraspecialOperatorBasis.System (CentralQuotient P) ι := by
  letI := quotientCommGroup hc
  exact {
    representative := representative ρ
    unitary := representative_unitary ρ
    pairing := pairing hc (centerScalar ρ)
    pairing_injective := pairing_injective hc (centerScalar ρ) (centerScalar_injective ρ hf)
    conjugation := representative_conjugation ρ hc (centerScalar ρ) (centerScalar_spec ρ)
    cardinality := quotient_center_card_eq_sq ρ hf hc }

/-- The resulting basis consists of images of actual representatives of
P/Z(P), inside the original matrix space and in the original coordinates. -/
def operatorBasis (ρ : P →* Matrix.unitaryGroup ι ℂ)
    [Representation.IsIrreducible (MultiplicityBellForms.representation ρ)]
    (hf : Function.Injective ρ)
    (hc : ∀ a b : P, ⁅a,b⁆ ∈ Subgroup.center P) :
    Module.Basis (CentralQuotient P) ℂ (Matrix ι ι ℂ) :=
  letI := quotientCommGroup hc
  NativeExtraspecialOperatorBasis.operatorBasis (operatorSystem ρ hf hc)

@[simp] theorem operatorBasis_apply (ρ : P →* Matrix.unitaryGroup ι ℂ)
    [Representation.IsIrreducible (MultiplicityBellForms.representation ρ)]
    (hf : Function.Injective ρ)
    (hc : ∀ a b : P, ⁅a,b⁆ ∈ Subgroup.center P) (q : CentralQuotient P) :
    operatorBasis ρ hf hc q = (ρ (representativeElement q)).val := by
  let _ := quotientCommGroup hc
  exact NativeExtraspecialOperatorBasis.operatorBasis_apply (operatorSystem ρ hf hc) q

/-- The basis gives literal Hilbert--Schmidt orthogonality of the selected
actual group matrices, with the usual dimension normalization. -/
theorem representatives_hilbertSchmidt_orthogonality
    (ρ : P →* Matrix.unitaryGroup ι ℂ)
    [Representation.IsIrreducible (MultiplicityBellForms.representation ρ)]
    (hf : Function.Injective ρ)
    (hc : ∀ a b : P, ⁅a,b⁆ ∈ Subgroup.center P) (q r : CentralQuotient P) :
    Matrix.trace ((ρ (representativeElement q)).val.conjTranspose *
      (ρ (representativeElement r)).val) =
      if q = r then (Fintype.card ι : ℂ) else 0 := by
  let _ := quotientCommGroup hc
  exact NativeExtraspecialOperatorBasis.hilbertSchmidt_orthogonality
    (operatorSystem ρ hf hc) q r

/-- Spanning of the complete matrix algebra follows from the derived
cardinality and orthogonality, rather than an operator-basis hypothesis. -/
theorem representatives_span
    (ρ : P →* Matrix.unitaryGroup ι ℂ)
    [Representation.IsIrreducible (MultiplicityBellForms.representation ρ)]
    (hf : Function.Injective ρ)
    (hc : ∀ a b : P, ⁅a,b⁆ ∈ Subgroup.center P) :
    Submodule.span ℂ (Set.range (fun q : CentralQuotient P =>
      (ρ (representativeElement q)).val)) = ⊤ := by
  let _ := quotientCommGroup hc
  exact NativeExtraspecialOperatorBasis.representatives_span (operatorSystem ρ hf hc)

end
end AdditiveDichotomyRebuild.NativeClassTwoOperatorSystem
