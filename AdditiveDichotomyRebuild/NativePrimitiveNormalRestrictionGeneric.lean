import AdditiveDichotomyRebuild.NativePrimitiveNormalRestriction

/-! Generic Clifford isotypy from ordinary primitivity. Primitivity means
that no ordinary basis admits a nontrivial partition of coordinates whose
subspaces are permuted by the actual represented group. -/
namespace AdditiveDichotomyRebuild.NativePrimitiveNormalRestrictionGeneric
open Representation FiniteMultiplicityEvaluation NativeFiniteIrreducibleTypes
open NativePrimitiveNormalRestrictionTypes NativePrimitiveNormalRestrictionBlocks
open NativePrimitiveNormalRestrictionLabels NativePrimitiveNormalRestrictionHomogeneity
open NativeNormalPRestrictionCoordinates NativeDesignPrimitivity
open scoped MonoidAlgebra
noncomputable section
universe u v
variable {G : Type u} [Group G] {V : Type v} [AddCommGroup V] [Module ℂ V]
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

/-- Ordinary primitivity quantified over actual finite bases and partitions.
This definition contains no restriction or isotypy assertion. -/
def IsPrimitive (ρ : Representation ℂ G V) : Prop :=
  ∀ (I : Type) (β : Type u) [Fintype I] [DecidableEq I] [DecidableEq β],
    ∀ (b : Module.Basis I ℂ V) (label : I → β),
      ¬ HasBlockSystem (FiniteMomentCommutant.matrixValue (coordinateMatrices ρ b)) label

/-- Generic Clifford isotypy: a finite normal subgroup restricts to one
actual irreducible type in an ordinary primitive representation. -/
theorem restriction_isotypic_of_primitive [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (hp : IsPrimitive ρ)
    (P : Subgroup G) [P.Normal] [Fintype P] :
    IsIsotypic ℂ[P] (Representation.asModule (ρ.comp P.subtype)) := by
  classical
  have : NeZero (Nat.card P : ℂ) := ⟨by exact_mod_cast (Nat.card_pos (α := P)).ne'⟩
  obtain ⟨d,A,hA,⟨E⟩⟩ := exists_simple_pi_equiv (ρ.comp P.subtype)
  let (i : Fin d) : IsIrreducible (A i).toRepresentation := hA i
  let τ := fun i => (A i).toRepresentation
  have hlabels := type_labels_constant_of_no_blocks P ρ τ E
    (hp (CoordinateIndex (W := fun i => (A i).toSubmodule)) (TypeIndex P)
      (decompositionBasis P ρ τ E) (coordinateLabel P τ))
  exact isIsotypic_of_type_labels (ρ.comp P.subtype) τ E hlabels

section Source
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Fintype G]

/-- Original moment two supplies generic ordinary primitivity, including
all nonunitary changes of finite basis. -/
theorem moment_two_primitive
    (ρ : G →* Matrix.unitaryGroup ι ℂ)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2) :
    IsPrimitive (MultiplicityBellForms.representation ρ) := by
  intro I β _ _ _ b label
  exact NativeDesignGLPrimitivity.moment_two_primitive_of_equiv ρ
    (coordinateMatrices (MultiplicityBellForms.representation ρ) b)
    (basisCoordinateEquiv (MultiplicityBellForms.representation ρ) b) hm label

/-- The actual preserved-form moment-three condition likewise supplies
ordinary primitivity without an orthonormal-coordinate hypothesis. -/
theorem moment_three_primitive
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hd : 3 ≤ Fintype.card ι)
    (B : Matrix ι ι ℂ) (hBn : B ≠ 0)
    (hB : ∀ g, (ρ g).val * B * (ρ g).val.transpose = B)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3) :
    IsPrimitive (MultiplicityBellForms.representation ρ) := by
  intro I β _ _ _ b label
  exact NativeDesignGLPrimitivity.moment_three_primitive_of_equiv ρ
    (coordinateMatrices (MultiplicityBellForms.representation ρ) b)
    (basisCoordinateEquiv (MultiplicityBellForms.representation ρ) b) hd B hBn hB hm label

end Source
end
end AdditiveDichotomyRebuild.NativePrimitiveNormalRestrictionGeneric
