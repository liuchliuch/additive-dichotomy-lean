import CFSG.LocalAnalysis.ComponentClassification.BFailureOddIrreducible

/-! Arbitrary-characteristic irreducible sections of the original action.
The section is selected by CFSG's perfect-group theorem, without a
semisimplicity assumption or a caller-supplied composition factor. -/
namespace AdditiveDichotomyRebuild.NativeCFSGModularSections
open Representation
open CFSG.ComponentClassification.BFailureOdd
noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

variable {k P V : Type*} [Field k] [Group P] [AddCommGroup V] [Module k V]
  [FiniteDimensional k V]

/-- All spaces are actual submodules of the original module. -/
structure IrreducibleSectionData (ρ : Representation k P V) where
  lower : Submodule k V
  upper : Submodule k V
  lower_invariant : ∀ g : P, lower ≤ lower.comap (ρ g)
  upper_invariant : ∀ g : P, upper ≤ upper.comap (ρ g)
  proper : lower < upper
  irreducible : (sectionRepresentation ρ lower upper lower_invariant upper_invariant).IsIrreducible
  nontrivial : ¬ (sectionRepresentation ρ lower upper lower_invariant upper_invariant).IsTrivial
  dimension_ge_two : 2 ≤ Module.finrank k (upper ⧸ lower.comap upper.subtype)
  dimension_le : Module.finrank k (upper ⧸ lower.comap upper.subtype) ≤ Module.finrank k V
  central_kernel_if_quasisimple : CFSG.IsQuasisimple P →
    CFSG.IsQuasisimple
      (sectionRepresentation ρ lower upper lower_invariant upper_invariant).asGroupHom.range ∧
      (sectionRepresentation ρ lower upper lower_invariant upper_invariant).asGroupHom.ker ≤
        Subgroup.center P

abbrev IrreducibleSectionData.action {ρ : Representation k P V} (D : IrreducibleSectionData ρ) :=
  sectionRepresentation ρ D.lower D.upper D.lower_invariant D.upper_invariant

/-- A nontrivial action of a perfect group has an internally selected
nontrivial irreducible subquotient, in every characteristic. -/
theorem perfect_nontrivial_action_has_irreducible_section [Group.IsPerfect P]
    (ρ : Representation k P V) (hρ : ¬ ρ.IsTrivial) :
    Nonempty (IrreducibleSectionData ρ) := by
  obtain ⟨hW,hWne,hcomm,U,hU,hUW,hi,hnt,hd,hq⟩ :=
    perfect_linear_action_nontrivial_irreducible_section ρ hρ
  exact ⟨
    { lower := U
      upper := Submodule.span k {y | ∃ (g : P) (v : V), ρ g v - v = y}
      lower_invariant := hU
      upper_invariant := hW
      proper := hUW
      irreducible := hi
      nontrivial := hnt
      dimension_ge_two := hd
      dimension_le := (Submodule.finrank_quotient_le _).trans (Submodule.finrank_le _)
      central_kernel_if_quasisimple := hq }⟩

/-- The section of an actual quasisimple core still has quasisimple
image and central kernel; it is not an arbitrary unrelated irreducible. -/
theorem quasisimple_nontrivial_action_has_irreducible_section
    (hP : CFSG.IsQuasisimple P) (ρ : Representation k P V) (hρ : ¬ ρ.IsTrivial) :
    ∃ D : IrreducibleSectionData ρ,
      CFSG.IsQuasisimple D.action.asGroupHom.range ∧
        D.action.asGroupHom.ker ≤ Subgroup.center P := by
  have := hP.1
  obtain ⟨D⟩ := perfect_nontrivial_action_has_irreducible_section ρ hρ
  exact ⟨D,D.central_kernel_if_quasisimple hP⟩

end
end AdditiveDichotomyRebuild.NativeCFSGModularSections
