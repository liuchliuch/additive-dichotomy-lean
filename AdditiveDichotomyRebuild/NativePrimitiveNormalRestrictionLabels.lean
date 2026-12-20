import AdditiveDichotomyRebuild.NativePrimitiveNormalRestrictionBlocks
import AdditiveDichotomyRebuild.NativeDesignGLPrimitivityCoordinates

/-! Primitivity forces all actual irreducible labels in a semisimple
normal restriction to coincide. Original moment hypotheses supply the
primitivity theorem in the internally chosen ordinary coordinates. -/
namespace AdditiveDichotomyRebuild.NativePrimitiveNormalRestrictionLabels
open Representation FiniteMultiplicityEvaluation NativeFiniteIrreducibleTypes
open NativePrimitiveNormalRestrictionTypes NativePrimitiveNormalRestrictionBlocks
open NativeDesignPrimitivity
open scoped MonoidAlgebra
noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
variable {G V J : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
variable (P : Subgroup G) [P.Normal] [Fintype P]
variable [Fintype J] [DecidableEq J] {W : J → Type*}
  [∀ j, AddCommGroup (W j)] [∀ j, Module ℂ (W j)] [∀ j, FiniteDimensional ℂ (W j)]
variable (ρ : Representation ℂ G V) (τ : ∀ j, Representation ℂ P (W j))
variable [∀ j, IsIrreducible (τ j)]
variable (E : Representation.Equiv (ρ.comp P.subtype) (piRepresentation τ))
local instance : DecidableEq (TypeIndex P) := Classical.decEq _

/-- Different actual simple types would give two occupied coordinate
blocks, since every irreducible carrier has positive dimension. -/
theorem type_labels_constant_of_no_blocks
    (hp : ¬ HasBlockSystem
      (FiniteMomentCommutant.matrixValue (ambientMatrices P ρ τ E)) (coordinateLabel P τ)) :
    ∀ i j, typeOf (τ i) = typeOf (τ j) := by
  intro i j
  by_contra hne
  have pos (k : J) : 0 < Module.finrank ℂ (W k) := by
    have : Nontrivial (τ k).asModule := IsSimpleModule.nontrivial ℂ[P] (τ k).asModule
    have : Nontrivial (W k) := (τ k).asModuleEquiv.symm.toEquiv.nontrivial
    exact Module.finrank_pos
  apply hp
  refine ⟨⟨⟨i,0,pos i⟩,⟨j,0,pos j⟩,hne⟩,?_⟩
  intro g
  exact ⟨typePermutation (normalTwist P g),maps_type_blocks P ρ τ E g⟩

section Source
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Fintype G]

/-- The moment-two condition removes multiple irreducible restriction
classes in any actual semisimple decomposition. -/
theorem moment_two_type_labels
    (u : G →* Matrix.unitaryGroup ι ℂ)
    (hm : FiniteMoment.fourthMoment (fun g => (u g).val) = 2)
    (E : Representation.Equiv ((MultiplicityBellForms.representation u).comp P.subtype)
      (piRepresentation τ)) : ∀ i j, typeOf (τ i) = typeOf (τ j) := by
  apply type_labels_constant_of_no_blocks P (MultiplicityBellForms.representation u) τ E
  exact NativeDesignGLPrimitivity.moment_two_primitive_of_equiv u
    (ambientMatrices P (MultiplicityBellForms.representation u) τ E)
    (ambientCoordinateEquiv P (MultiplicityBellForms.representation u) τ E) hm
    (coordinateLabel P τ)

/-- The actual form/moment-three branch gives the same single-type
conclusion, with no unitary-coordinate premise. -/
theorem moment_three_type_labels
    (u : G →* Matrix.unitaryGroup ι ℂ) (hd : 3 ≤ Fintype.card ι)
    (B : Matrix ι ι ℂ) (hBn : B ≠ 0)
    (hB : ∀ g, (u g).val * B * (u g).val.transpose = B)
    (hm : FiniteMoment.fourthMoment (fun g => (u g).val) = 3)
    (E : Representation.Equiv ((MultiplicityBellForms.representation u).comp P.subtype)
      (piRepresentation τ)) : ∀ i j, typeOf (τ i) = typeOf (τ j) := by
  apply type_labels_constant_of_no_blocks P (MultiplicityBellForms.representation u) τ E
  exact NativeDesignGLPrimitivity.moment_three_primitive_of_equiv u
    (ambientMatrices P (MultiplicityBellForms.representation u) τ E)
    (ambientCoordinateEquiv P (MultiplicityBellForms.representation u) τ E) hd B hBn hB hm
    (coordinateLabel P τ)

end Source
end
end AdditiveDichotomyRebuild.NativePrimitiveNormalRestrictionLabels
