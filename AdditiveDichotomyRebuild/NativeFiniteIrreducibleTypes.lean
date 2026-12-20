import AdditiveDichotomyRebuild.CompleteMultiplicityTypes
import Mathlib.RepresentationTheory.Maschke
import Mathlib.RingTheory.SimpleModule.Isotypic

/-!
# A finite complete family of irreducible complex types for a finite group

The indices are the isotypic components of the regular representation.
A simple submodule is selected inside each component once, independently of
any physical width. Completeness follows from Maschke and the realization
of every simple module as a left ideal in the group algebra.
-/
namespace AdditiveDichotomyRebuild.NativeFiniteIrreducibleTypes

open Representation CompleteMultiplicityTypes
open scoped MonoidAlgebra

noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- Transfer an actual group-algebra equivalence to the original actions. -/
def representationEquivOfAsModuleEquiv
    {L X Y : Type*} [Group L] [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y]
    {ρ : Representation ℂ L X} {σ : Representation ℂ L Y}
    (e : ρ.asModule ≃ₗ[ℂ[L]] σ.asModule) : Representation.Equiv ρ σ :=
  ((IntertwiningMap.equivLinearMapAsModule ρ σ).symm e.toLinearMap).ofBijective e.bijective

/-- The group-algebra equivalence underlying an actual representation equivalence. -/
def asModuleEquivOfRepresentationEquiv
    {L X Y : Type*} [Group L] [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y]
    {ρ : Representation ℂ L X} {σ : Representation ℂ L Y}
    (e : Representation.Equiv ρ σ) : ρ.asModule ≃ₗ[ℂ[L]] σ.asModule where
  toFun := e
  invFun := e.symm
  left_inv := e.toLinearEquiv.left_inv
  right_inv := e.toLinearEquiv.right_inv
  map_add' := e.toLinearEquiv.map_add
  map_smul' := (IntertwiningMap.equivLinearMapAsModule ρ σ e.toIntertwiningMap).map_smul

variable (L : Type*) [Group L] [Fintype L]

/-- The literal left regular action. -/
abbrev regularRepresentation : Representation ℂ L ℂ[L] :=
  Representation.ofMulAction ℂ L L

/-- The index is intrinsic to the finite group and does not depend on width. -/
abbrev TypeIndex := isotypicComponents ℂ[L] (regularRepresentation L).asModule

instance typeIndexFinite : Finite (TypeIndex L) := by
  have : IsNoetherian ℂ[L] (regularRepresentation L).asModule :=
    isNoetherian_of_tower ℂ inferInstance
  infer_instance

noncomputable instance typeIndexFintype : Fintype (TypeIndex L) := Fintype.ofFinite _

/-- One actual simple regular submodule is selected per isotypic component. -/
def typeSubmodule (i : TypeIndex L) : Submodule ℂ[L] (regularRepresentation L).asModule :=
  Classical.choose i.property

instance typeSubmoduleSimple (i : TypeIndex L) : IsSimpleModule ℂ[L] (typeSubmodule L i) :=
  (Classical.choose_spec i.property).1

omit [Fintype L] in
theorem component_eq (i : TypeIndex L) :
    i.val = isotypicComponent ℂ[L] (regularRepresentation L).asModule (typeSubmodule L i) :=
  (Classical.choose_spec i.property).2

omit [Fintype L] in
theorem typeSubmodule_le_component (i : TypeIndex L) : typeSubmodule L i ≤ i.val := by
  rw [component_eq]
  exact Submodule.le_isotypicComponent _

/-- The actual complex carrier of the chosen simple type. -/
abbrev Carrier (i : TypeIndex L) :=
  (Subrepresentation.ofSubmodule' (typeSubmodule L i)).toSubmodule

abbrev typeRepresentation (i : TypeIndex L) : Representation ℂ L (Carrier L i) :=
  (Subrepresentation.ofSubmodule' (typeSubmodule L i)).toRepresentation

instance carrierFiniteDimensional (i : TypeIndex L) : FiniteDimensional ℂ (Carrier L i) := by
  infer_instance

instance typeRepresentationIrreducible (i : TypeIndex L) :
    Representation.IsIrreducible (typeRepresentation L i) :=
  irreducible_of_simple_submodule (regularRepresentation L) (typeSubmodule L i)

/-- Compatibility of the chosen type with its original regular submodule. -/
def typeAsModuleEquiv (i : TypeIndex L) :
    (typeRepresentation L i).asModule ≃ₗ[ℂ[L]] typeSubmodule L i :=
  subrepresentationModuleEquiv (regularRepresentation L)
    (Subrepresentation.ofSubmodule' (typeSubmodule L i))

omit [Fintype L] in
/-- Different indices represent different complex irreducible types. -/
theorem typeRepresentation_injective (i j : TypeIndex L)
    (e : Representation.Equiv (typeRepresentation L i) (typeRepresentation L j)) : i = j := by
  let E := ((typeAsModuleEquiv L i).symm.trans
    (asModuleEquivOfRepresentationEquiv e)).trans (typeAsModuleEquiv L j)
  apply Subtype.ext
  rw [component_eq, component_eq]
  exact E.isotypicComponent_eq

omit [Fintype L] in
theorem pairwise_inequivalent :
    Pairwise (fun i j : TypeIndex L =>
      ¬ Nonempty (Representation.Equiv (typeRepresentation L i) (typeRepresentation L j))) := by
  intro i j hij ⟨e⟩
  exact hij (typeRepresentation_injective L i j e)

/-- Every irreducible complex representation occurs exactly once in this
fixed finite family. Finite dimensionality is derived from the regular
representation rather than required for completeness. -/
theorem typeRepresentation_complete
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (σ : Representation ℂ L V) [Representation.IsIrreducible σ] :
    ∃ i : TypeIndex L, Nonempty (Representation.Equiv (typeRepresentation L i) σ) := by
  have : NeZero (Nat.card L : ℂ) := ⟨by exact_mod_cast (Nat.card_pos (α := L)).ne'⟩
  have : IsSemisimpleRing ℂ[L] := inferInstance
  obtain ⟨I, ⟨eI⟩⟩ := IsSemisimpleRing.exists_linearEquiv_ideal_of_isSimpleModule ℂ[L] σ.asModule
  let E : (regularRepresentation L).asModule ≃ₗ[ℂ[L]] ℂ[L] :=
    Representation.ofMulActionSelfAsModuleEquiv (k := ℂ) (G := L)
  let T : Submodule ℂ[L] (regularRepresentation L).asModule :=
    Submodule.map E.symm.toLinearMap I
  let eT : σ.asModule ≃ₗ[ℂ[L]] T :=
    eI.trans (I.equivMapOfInjective E.symm.toLinearMap E.symm.injective)
  have : IsSimpleModule ℂ[L] T := IsSimpleModule.congr eT.symm
  let i : TypeIndex L := ⟨isotypicComponent ℂ[L] (regularRepresentation L).asModule T,
    T, inferInstance, rfl⟩
  have hle : typeSubmodule L i ≤ isotypicComponent ℂ[L] (regularRepresentation L).asModule T :=
    typeSubmodule_le_component L i
  obtain ⟨e⟩ := isIsotypicOfType_submodule_iff.mp
    (IsIsotypicOfType.isotypicComponent ℂ[L] (regularRepresentation L).asModule T)
    (typeSubmodule L i) hle
  exact ⟨i, ⟨representationEquivOfAsModuleEquiv
    ((typeAsModuleEquiv L i).trans (e.trans eT.symm))⟩⟩

/-- The completeness witness has a unique index. -/
theorem typeRepresentation_existsUnique
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (σ : Representation ℂ L V) [Representation.IsIrreducible σ] :
    ∃! i : TypeIndex L, Nonempty (Representation.Equiv (typeRepresentation L i) σ) := by
  obtain ⟨i, ⟨ei⟩⟩ := typeRepresentation_complete L σ
  refine ⟨i, ⟨ei⟩, ?_⟩
  intro j ⟨ej⟩
  exact typeRepresentation_injective L j i (ej.trans ei.symm)

end
end AdditiveDichotomyRebuild.NativeFiniteIrreducibleTypes
