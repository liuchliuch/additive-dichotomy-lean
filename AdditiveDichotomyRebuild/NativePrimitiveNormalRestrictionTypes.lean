import AdditiveDichotomyRebuild.NativeFiniteIrreducibleTypes
import AdditiveDichotomyRebuild.FiniteMultiplicityEvaluation

/-! Actual irreducible type labels and their permutation by automorphisms
of the restricted group. All equivalences come from the proved finite
complete family and Schur's lemma. -/
namespace AdditiveDichotomyRebuild.NativePrimitiveNormalRestrictionTypes
open Representation NativeFiniteIrreducibleTypes
noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
variable {P : Type*} [Group P]
variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- Precomposition by a group automorphism preserves the actual invariant
subspace lattice. -/
def twistSubrepresentation (τ : Representation ℂ P V) (a : P ≃* P) :
    Subrepresentation (τ.comp a.toMonoidHom) ≃o Subrepresentation τ where
  toFun S :=
    { toSubmodule := S.toSubmodule
      apply_mem_toSubmodule p v hv := by
        simpa only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
          MulEquiv.apply_symm_apply] using S.apply_mem_toSubmodule (a.symm p) hv }
  invFun S :=
    { toSubmodule := S.toSubmodule
      apply_mem_toSubmodule p v hv := S.apply_mem_toSubmodule (a p) hv }
  left_inv S := by ext v; rfl
  right_inv S := by ext v; rfl
  map_rel_iff' := by rfl

instance twist_irreducible (τ : Representation ℂ P V) [IsIrreducible τ] (a : P ≃* P) :
    IsIrreducible (τ.comp a.toMonoidHom) := (twistSubrepresentation τ a).isSimpleOrder

def twistEquiv {τ : Representation ℂ P V} {υ : Representation ℂ P W}
    (E : Representation.Equiv τ υ) (a : P ≃* P) :
    Representation.Equiv (τ.comp a.toMonoidHom) (υ.comp a.toMonoidHom) where
  toLinearEquiv := E.toLinearEquiv
  isIntertwining' p := E.isIntertwining' (a p)

def untwistEquiv {τ : Representation ℂ P V} {υ : Representation ℂ P W}
    (a : P ≃* P)
    (E : Representation.Equiv (τ.comp a.toMonoidHom) (υ.comp a.toMonoidHom)) :
    Representation.Equiv τ υ where
  toLinearEquiv := E.toLinearEquiv
  isIntertwining' p := by
    simpa only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      MulEquiv.apply_symm_apply] using E.isIntertwining' (a.symm p)

variable [Fintype P]

/-- Intrinsic finite type of a genuine irreducible representation. -/
def typeOf (τ : Representation ℂ P V) [IsIrreducible τ] : TypeIndex P :=
  Classical.choose (typeRepresentation_complete P τ)

def typeEquiv (τ : Representation ℂ P V) [IsIrreducible τ] :
    Representation.Equiv (typeRepresentation P (typeOf τ)) τ :=
  Classical.choice (Classical.choose_spec (typeRepresentation_complete P τ))

theorem typeOf_eq_of_equiv {τ : Representation ℂ P V} {υ : Representation ℂ P W}
    [IsIrreducible τ] [IsIrreducible υ] (E : Representation.Equiv τ υ) : typeOf τ = typeOf υ :=
  typeRepresentation_injective P _ _ (((typeEquiv τ).trans E).trans (typeEquiv υ).symm)

/-- The actual type produced by twisting an actual chosen irreducible. -/
def twistType (a : P ≃* P) (i : TypeIndex P) : TypeIndex P :=
  typeOf ((typeRepresentation P i).comp a.toMonoidHom)

theorem twistType_injective (a : P ≃* P) : Function.Injective (twistType a) := by
  intro i j hij
  let E := (typeEquiv ((typeRepresentation P i).comp a.toMonoidHom)).symm
  let F := typeEquiv ((typeRepresentation P j).comp a.toMonoidHom)
  have h : Nonempty (Representation.Equiv
      ((typeRepresentation P i).comp a.toMonoidHom)
      ((typeRepresentation P j).comp a.toMonoidHom)) := by
    change typeOf ((typeRepresentation P i).comp a.toMonoidHom) =
      typeOf ((typeRepresentation P j).comp a.toMonoidHom) at hij
    exact ⟨E.trans (hij ▸ F)⟩
  exact typeRepresentation_injective P i j (untwistEquiv a (Classical.choice h))

/-- Finiteness and injectivity make this an actual permutation of all types. -/
def typePermutation (a : P ≃* P) : Equiv.Perm (TypeIndex P) :=
  Equiv.ofBijective (twistType a)
    ⟨twistType_injective a,Finite.surjective_of_injective (twistType_injective a)⟩

/-- A nonzero actual block intertwiner has exactly the predicted type
label under twisting; this is the Schur detection used by the matrix blocks. -/
theorem type_eq_of_nonzero_twisted_intertwiner
    (τ : Representation ℂ P V) (υ : Representation ℂ P W)
    [IsIrreducible τ] [IsIrreducible υ] (a : P ≃* P)
    (f : IntertwiningMap (τ.comp a.toMonoidHom) υ) (hf : f ≠ 0) :
    typeOf υ = typePermutation a (typeOf τ) := by
  let ef := f.ofBijective ((IsIrreducible.bijective_or_eq_zero f).resolve_right hf)
  let e₀ := typeEquiv ((typeRepresentation P (typeOf τ)).comp a.toMonoidHom)
  have e := ((e₀.trans (twistEquiv (typeEquiv τ) a)).trans ef).trans (typeEquiv υ).symm
  exact (typeRepresentation_injective P _ _ e).symm

end
end AdditiveDichotomyRebuild.NativePrimitiveNormalRestrictionTypes
