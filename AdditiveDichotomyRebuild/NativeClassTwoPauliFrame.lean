import AdditiveDichotomyRebuild.NativeClassTwoOperatorSystem
import AdditiveDichotomyRebuild.NativeExtraspecialPauliFrame

/-! # A standard physical Pauli frame for actual finite class-two representations

A faithful irreducible finite unitary representation, literal central
commutators and central squares suffice. The central quotient, binary
symplectic structure, normalized generators and physical unitary frame are
all constructed. The final matrix equation holds for every original group
element, rather than only the chosen central-quotient representatives.
-/
namespace AdditiveDichotomyRebuild.NativeClassTwoPauliFrame
open NativeClassTwoOperatorSystemPairing NativeClassTwoOperatorSystemRepresentatives
  NativeClassTwoOperatorSystemDimension NativeClassTwoOperatorSystem
  NativeExtraspecialPauliFrame NativeCanonicalPauliFrame GateSemantics PauliNormalForm
open scoped commutatorElement
noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

variable {P : Type*} [Group P] [Fintype P] [DecidableEq P] {n : ℕ}

omit [Fintype P] [DecidableEq P] in
/-- Central squares force exponent two in the actual central quotient. -/
theorem quotient_exponent_two (hsquare : ∀ a : P, a * a ∈ Subgroup.center P) :
    ∀ q : CentralQuotient P, q * q = 1 := by
  intro q
  induction q using QuotientGroup.induction_on with
  | H a =>
      change QuotientGroup.mk' (Subgroup.center P) a *
        QuotientGroup.mk' (Subgroup.center P) a = 1
      rw [← map_mul]
      exact (QuotientGroup.eq_one_iff _).mpr (hsquare a)

omit [DecidableEq P] in
/-- Every original group matrix differs from its chosen quotient
representative by the internally derived central scalar character. -/
theorem matrix_eq_phase_representative
    (ρ : P →* Matrix.unitaryGroup (Bits n) ℂ)
    [Representation.IsIrreducible (MultiplicityBellForms.representation ρ)] (g : P) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ (ρ g).val =
      c • (ρ (representativeElement (QuotientGroup.mk g : CentralQuotient P))).val := by
  let q : CentralQuotient P := QuotientGroup.mk g
  let a := representativeElement q
  have hz : g / a ∈ Subgroup.center P := by
    apply (QuotientGroup.eq_iff_div_mem).mp
    exact (representativeElement_spec q).symm
  let z : Subgroup.center P := ⟨g / a, hz⟩
  refine ⟨centerScalar ρ z, centerScalar_norm ρ z, ?_⟩
  have hg : g = z.val * a := by simp [z]
  change (ρ g).val = (centerScalar ρ z : ℂ) • (ρ a).val
  rw [hg, map_mul, Matrix.UnitaryGroup.mul_val, centerScalar_spec,
    smul_mul_assoc, one_mul]

/-- Complete source-level endpoint: a single physical unitary and an actual
central-quotient group isomorphism describe every original represented element.
No operator basis, scalar character, symplectic basis or frame is an input. -/
theorem faithful_irreducible_class_two_standard_frame
    (ρ : P →* Matrix.unitaryGroup (Bits n) ℂ)
    [Representation.IsIrreducible (MultiplicityBellForms.representation ρ)]
    (hf : Function.Injective ρ)
    (hc : ∀ a b : P, ⁅a,b⁆ ∈ Subgroup.center P)
    (hsquare : ∀ a : P, a * a ∈ Subgroup.center P) :
    ∃ W : Matrix.unitaryGroup (Bits n) ℂ, ∃ e : CentralQuotient P ≃* BinaryLabel n,
      ∀ g : P, ∃ c : ℂ, ‖c‖ = 1 ∧
        (ρ g).val = c • (W.val *
          normalMatrix 1 (e (QuotientGroup.mk g)).1.bits (e (QuotientGroup.mk g)).2.bits *
          W.val.conjTranspose) := by
  classical
  let := quotientCommGroup hc
  obtain ⟨W, e, hW⟩ := extraspecial_standard_frame (operatorSystem ρ hf hc)
    (quotient_exponent_two hsquare)
  refine ⟨W, e, fun g => ?_⟩
  obtain ⟨c, hc1, hcg⟩ := matrix_eq_phase_representative ρ g
  obtain ⟨d, hd1, hdg⟩ := hW (QuotientGroup.mk g)
  change (ρ (representativeElement (QuotientGroup.mk g : CentralQuotient P))).val =
    d • (W.val * normalMatrix 1 (e (QuotientGroup.mk g)).1.bits
      (e (QuotientGroup.mk g)).2.bits * W.val.conjTranspose) at hdg
  refine ⟨c * d, ?_, ?_⟩
  · rw [norm_mul, hc1, hd1, one_mul]
  · rw [hcg, hdg, smul_smul]

end
end AdditiveDichotomyRebuild.NativeClassTwoPauliFrame
