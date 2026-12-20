import AdditiveDichotomyRebuild.NativePrimitiveNormalRestrictionTypes
import AdditiveDichotomyRebuild.NativeNormalPRestrictionIsotypic

/-! A homogeneous actual finite simple-factor decomposition is intrinsically
isotypic. Every actual simple subspace is detected by a nonzero coordinate
projection intertwiner; Schur's lemma supplies its equivalence to a factor. -/
namespace AdditiveDichotomyRebuild.NativePrimitiveNormalRestrictionHomogeneity
open Representation CompleteMultiplicityTypes FiniteMultiplicityEvaluation
open NativePrimitiveNormalRestrictionTypes NativeNormalPRestrictionIsotypic
open scoped MonoidAlgebra TensorProduct
noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

variable {P V J : Type*} [Group P] [Fintype P]
  [AddCommGroup V] [Module ℂ V]
  [Fintype J] {W : J → Type*} [∀ j, AddCommGroup (W j)] [∀ j, Module ℂ (W j)]
variable (σ : Representation ℂ P V) (τ : ∀ j, Representation ℂ P (W j))
  [∀ j, IsIrreducible (τ j)]
  (E : Representation.Equiv σ (piRepresentation τ))

omit [Fintype P] in
include E in
/-- The original inclusion followed by the actual decomposition and a genuine
coordinate projection detects every actual irreducible subspace. -/
theorem constituent_equiv_some_factor (S : Subrepresentation σ)
    (hS : IsIrreducible S.toRepresentation) :
    ∃ j, Nonempty (Representation.Equiv S.toRepresentation (τ j)) := by
  classical
  let := hS
  have : Nontrivial S.toRepresentation.asModule :=
    IsSimpleModule.nontrivial ℂ[P] S.toRepresentation.asModule
  have : Nontrivial S.toSubmodule := S.toRepresentation.asModuleEquiv.symm.toEquiv.nontrivial
  obtain ⟨x, hx⟩ := exists_ne (0 : S.toSubmodule)
  have hcoordinate : ∃ j, E x.val j ≠ 0 := by
    by_contra! hzero
    have he : E x.val = 0 := funext hzero
    have hxv : x.val = 0 := E.injective (by simpa using he)
    exact hx (Subtype.ext hxv)
  obtain ⟨j, hj⟩ := hcoordinate
  let F := E.toIntertwiningMap.comp (inclusion σ S)
  let f := homPiEquiv S.toRepresentation τ F j
  have hf : f ≠ 0 := by
    intro hf
    apply hj
    exact congrArg (fun k : IntertwiningMap S.toRepresentation (τ j) => k x) hf
  exact ⟨j, ⟨f.ofBijective ((IsIrreducible.bijective_or_eq_zero f).resolve_right hf)⟩⟩

omit [Fintype J] in
/-- Equality of actual finite type labels gives an actual ordinary
representation equivalence, not merely a character equality. -/
theorem factors_equiv_of_type_labels
    (hlabels : ∀ i j, typeOf (τ i) = typeOf (τ j)) (i j : J) :
    Nonempty (Representation.Equiv (τ i) (τ j)) := by
  let ei := (typeEquiv (τ i)).symm
  let ej := typeEquiv (τ j)
  exact ⟨ei.trans (hlabels i j ▸ ej)⟩

include E in
/-- All actual irreducible invariant subspaces are equivalent once the
internally supplied decomposition has only one occupied simple type. -/
theorem constituents_equiv_of_type_labels
    (hlabels : ∀ i j, typeOf (τ i) = typeOf (τ j))
    (S T : Subrepresentation σ) (hS : IsIrreducible S.toRepresentation)
    (hT : IsIrreducible T.toRepresentation) :
    Nonempty (Representation.Equiv S.toRepresentation T.toRepresentation) := by
  obtain ⟨i, ⟨ei⟩⟩ := constituent_equiv_some_factor σ τ E S hS
  obtain ⟨j, ⟨ej⟩⟩ := constituent_equiv_some_factor σ τ E T hT
  obtain ⟨eij⟩ := factors_equiv_of_type_labels τ hlabels i j
  exact ⟨(ei.trans eij).trans ej.symm⟩

include E in
/-- Intrinsic group-algebra isotypy follows for the original representation. -/
theorem isIsotypic_of_type_labels
    (hlabels : ∀ i j, typeOf (τ i) = typeOf (τ j)) :
    IsIsotypic ℂ[P] σ.asModule :=
  isIsotypic_of_constituents_equiv σ (constituents_equiv_of_type_labels σ τ E hlabels)

include E in
/-- For a faithful nonzero action, choose an actual faithful simple factor and
its full multiplicity tensor internally from homogeneous type coordinates. -/
theorem exists_faithful_tensor_of_type_labels [FiniteDimensional ℂ V] [Nontrivial V]
    (hlabels : ∀ i j, typeOf (τ i) = typeOf (τ j)) (hf : Function.Injective σ) :
    ∃ S : Subrepresentation σ, IsIrreducible S.toRepresentation ∧
      Function.Injective S.toRepresentation ∧
      Nonempty (Representation.Equiv
        (S.toRepresentation.tprod (Representation.trivial ℂ P
          (IntertwiningMap S.toRepresentation σ))) σ) := by
  have : NeZero (Nat.card P : ℂ) := ⟨by exact_mod_cast (Nat.card_pos (α := P)).ne'⟩
  exact exists_faithful_tensor_decomposition σ hf
    (constituents_equiv_of_type_labels σ τ E hlabels)

end
end AdditiveDichotomyRebuild.NativePrimitiveNormalRestrictionHomogeneity
