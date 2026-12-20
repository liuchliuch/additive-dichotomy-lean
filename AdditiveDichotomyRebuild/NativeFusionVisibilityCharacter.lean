import AdditiveDichotomyRebuild.NativeFusionVisibility
import AdditiveDichotomyRebuild.CompleteMultiplicityTypes
import Mathlib.RepresentationTheory.Maschke
import Mathlib.RepresentationTheory.Rep.Basic

/-!
Fusion visibility for powers of a finite-group representation with a
complete central character. We use Maschke's theorem and the internal Hom
adjunction to obtain the nonzero intertwiner used by the multiplicity
embedding.
-/

namespace AdditiveDichotomyRebuild.NativeFusionVisibility

open CategoryTheory MonoidalCategory
open Representation Representation.IntertwiningMap CompleteMultiplicityTypes
open scoped MonoidAlgebra TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {L F : Type*} [Group L] [Group F]
variable {H U V W : Type}
variable [AddCommGroup H] [Module ℂ H] [AddCommGroup U] [Module ℂ U]
variable [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
variable {Z : Subgroup L} {χ ψ : Z →* ℂˣ}
variable {ρ : Representation ℂ L H} {τ : Representation ℂ L U}
variable {α : Representation ℂ L V} {rest : Representation ℂ L W}

/-- The specified subgroup acts by the given character. -/
def HasCharacter (Z : Subgroup L) (χ : Z →* ℂˣ) (ρ : Representation ℂ L H) : Prop :=
  ∀ z : Z, ρ z = (χ z : ℂ) • 1

/-- Every irreducible representation with the specified character occurs
by an actual nonzero intertwiner. -/
def ContainsAll (Z : Subgroup L) (χ : Z →* ℂˣ) (ρ : Representation ℂ L H) : Prop :=
  ∀ {X : Type} [AddCommGroup X] [Module ℂ X] (σ : Representation ℂ L X)
    [σ.IsIrreducible], HasCharacter Z χ σ → ∃ f : σ.IntertwiningMap ρ, f ≠ 0

theorem hasCharacter_of_occurrence [τ.IsIrreducible] (hρ : HasCharacter Z χ ρ)
    (f : τ.IntertwiningMap ρ) (hf : f ≠ 0) :
    HasCharacter Z χ τ := by
  intro z
  apply LinearMap.ext
  intro x
  apply (IsIrreducible.injective_or_eq_zero f).resolve_right hf
  have he := IntertwiningMap.isIntertwining τ ρ f (z : L) x
  rw [hρ z] at he
  exact he.trans (f.toLinearMap.map_smul (χ z : ℂ) x).symm

theorem hasCharacter_tprod (hρ : HasCharacter Z χ ρ) (hrest : HasCharacter Z ψ rest) :
    HasCharacter Z (χ * ψ) (ρ.tprod rest) := by
  intro z
  rw [Representation.tprod_apply, hρ z, hrest z]
  apply TensorProduct.ext'
  intro x y
  change ((χ z : ℂ) • x) ⊗ₜ[ℂ] ((ψ z : ℂ) • y) =
    ((χ * ψ) z : ℂ) • (x ⊗ₜ[ℂ] y)
  rw [TensorProduct.smul_tmul_smul]
  rfl

theorem hasCharacter_linHom (hα : HasCharacter Z χ α)
    (hτ : HasCharacter Z (χ * ψ) τ) :
    HasCharacter Z ψ (Representation.linHom α τ) := by
  intro z
  apply LinearMap.ext
  intro f
  apply LinearMap.ext
  intro x
  change τ (z : L) (f (α ((z : L)⁻¹) x)) = (ψ z : ℂ) • f x
  have hi := hα z⁻¹
  change α ((z : L)⁻¹) = (χ z⁻¹ : ℂ) • 1 at hi
  rw [hτ z, hi]
  change ((χ * ψ) z : ℂ) • f ((χ z⁻¹ : ℂ) • x) = (ψ z : ℂ) • f x
  rw [map_smul, smul_smul]
  congr 1
  change (((χ z * ψ z) * χ z⁻¹ : ℂˣ) : ℂ) = (ψ z : ℂ)
  rw [map_inv, mul_comm (χ z) (ψ z), mul_assoc, mul_inv_cancel, mul_one]

/-- For a complete second factor, each target of the correct character
occurs after tensoring with any given simple first factor. -/
theorem fusion_occurrence [Finite L] [α.IsIrreducible] [τ.IsIrreducible]
    (hα : HasCharacter Z χ α) (hrest : ContainsAll Z ψ rest)
    (hτ : HasCharacter Z (χ * ψ) τ) :
    ∃ g : τ.IntertwiningMap (α.tprod rest), g ≠ 0 := by
  let : NeZero (Nat.card L : ℂ) := ⟨by exact_mod_cast (Nat.card_pos (α := L)).ne'⟩
  let : Nontrivial V := IsSimpleModule.nontrivial ℂ[L] α.asModule
  let hU := IsSimpleModule.nontrivial ℂ[L] τ.asModule
  let : Nontrivial τ.asModule := hU
  let : Nontrivial U := hU
  let σ := Representation.linHom α τ
  let : Nontrivial σ.asModule := inferInstanceAs (Nontrivial (V →ₗ[ℂ] U))
  obtain ⟨Q, hQ⟩ := IsSemisimpleModule.exists_simple_submodule ℂ[L] σ.asModule
  let S := Subrepresentation.ofSubmodule' Q
  let : S.toRepresentation.IsIrreducible := irreducible_of_simple_submodule σ Q
  let i := inclusion σ S
  have hi : i ≠ 0 := by
    apply DFunLike.ne_iff.mpr
    have : Nontrivial S.toSubmodule :=
      IsSimpleModule.nontrivial ℂ[L] S.toRepresentation.asModule
    obtain ⟨x, hx⟩ := exists_ne (0 : S.toSubmodule)
    exact ⟨x, fun h => hx (Subtype.ext h)⟩
  have hcS := hasCharacter_of_occurrence (hasCharacter_linHom hα hτ) i hi
  obtain ⟨f, hf⟩ := hrest S.toRepresentation hcS
  let E := IntertwiningMap.equivLinearMapAsModule S.toRepresentation rest
  have hf' : Function.Injective (E f) :=
    (IsIrreducible.injective_or_eq_zero f).resolve_right hf
  have hker : LinearMap.ker (E f) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    change E f x = 0 at hx
    apply hf'
    rw [hx, map_zero]
  obtain ⟨r, hr⟩ := MonoidAlgebra.exists_leftInverse_of_injective (k := ℂ) (G := L)
    (V := S.toRepresentation.asModule) (W := rest.asModule) (E f) hker
  let j := (IntertwiningMap.equivLinearMapAsModule rest S.toRepresentation).symm r
  let q := i.comp j
  have hj (x : S.toSubmodule) : j (f x) = x :=
    congrArg (fun k : Module.End ℂ[L] S.toRepresentation.asModule => k x) hr
  have hqi : q.comp f = i := by
    apply IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    change i (j (f x)) = i x
    rw [hj]
  have hq : q ≠ 0 := by
    intro h
    exact hi (by simpa [h] using hqi.symm)
  let e := Rep.tensorHomEquiv (Rep.of α) (Rep.of rest) (Rep.of τ)
  let p : (α.tprod rest).IntertwiningMap τ := (e.symm (Rep.ofHom q)).hom
  have hp : p ≠ 0 := by
    intro h
    apply hq
    apply IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    exact congrArg (fun k : (α.tprod rest).IntertwiningMap τ => k (y ⊗ₜ[ℂ] x)) h
  let P := IntertwiningMap.equivLinearMapAsModule (α.tprod rest) τ
  have hp' : P p ≠ 0 := P.map_ne_zero_iff.mpr hp
  obtain ⟨N, ⟨k⟩⟩ := LinearMap.linearEquiv_of_ne_zero hp'
  let s := N.subtype.comp k.toLinearMap
  have hs : s ≠ 0 := LinearMap.ne_zero_of_injective (N.subtype_injective.comp k.injective)
  refine ⟨(IntertwiningMap.equivLinearMapAsModule τ (α.tprod rest)).symm s, ?_⟩
  exact (IntertwiningMap.equivLinearMapAsModule τ (α.tprod rest)).symm.map_ne_zero_iff.mpr hs

/-- A known simple constituent suffices to propagate completeness across a
tensor product with a complete second factor. -/
theorem containsAll_tprod [Finite L] [α.IsIrreducible]
    (hα : HasCharacter Z χ α) (f : α.IntertwiningMap ρ) (hf : f ≠ 0)
    (hrest : ContainsAll Z ψ rest) :
    ContainsAll Z (χ * ψ) (ρ.tprod rest) := by
  intro X _ _ σ _ hσ
  obtain ⟨g, hg⟩ := fusion_occurrence hα hrest hσ
  refine ⟨multiplicityEmbedding g f, ?_⟩
  intro h
  apply hf
  apply multiplicityEmbedding_injective g hg
  simpa using h

/-- The index counts additional factors after the first one. -/
def positiveTensorPower (A : Rep.{0} ℂ L) : ℕ → Rep.{0} ℂ L
  | 0 => A
  | n + 1 => A ⊗ positiveTensorPower A n

theorem hasCharacter_positiveTensorPower (hρ : HasCharacter Z χ ρ) (n : ℕ) :
    HasCharacter Z (χ ^ (n + 1)) (positiveTensorPower (Rep.of ρ) n).ρ := by
  induction n with
  | zero =>
    change HasCharacter Z (χ ^ (1 : ℕ)) ρ
    rw [pow_one χ]
    exact hρ
  | succ n ih =>
    change HasCharacter Z (χ ^ ((n + 1) + 1)) (ρ.tprod (positiveTensorPower (Rep.of ρ) n).ρ)
    rw [pow_succ' χ (n + 1)]
    exact hasCharacter_tprod hρ ih

theorem containsAll_positiveTensorPower [Finite L] [α.IsIrreducible]
    (hρ : ContainsAll Z χ ρ) (hα : HasCharacter Z χ α)
    (f : α.IntertwiningMap ρ) (hf : f ≠ 0) (n : ℕ) :
    ContainsAll Z (χ ^ (n + 1)) (positiveTensorPower (Rep.of ρ) n).ρ := by
  induction n with
  | zero =>
    change ContainsAll Z (χ ^ (1 : ℕ)) ρ
    rw [pow_one χ]
    exact hρ
  | succ n ih =>
    change ContainsAll Z (χ ^ ((n + 1) + 1)) (ρ.tprod (positiveTensorPower (Rep.of ρ) n).ρ)
    rw [pow_succ' χ (n + 1)]
    exact containsAll_tprod hα f hf ih

/-- Fusion visibility. A nontrivial commuting perfect action on the first
factor of a power of at least two factors is nonscalar on every occurring
irreducible multiplicity. -/
theorem fusion_visibility [Finite L] [Group.IsPerfect F] [τ.IsIrreducible]
    (hρ : HasCharacter Z χ ρ) (hcomplete : ContainsAll Z χ ρ)
    (η : Representation ℂ F H) (hcomm : ∀ a l, Commute (η a) (ρ l))
    (hnontriv : ∃ a : F, η a ≠ 1) (n : ℕ)
    (fτ : τ.IntertwiningMap (ρ.tprod (positiveTensorPower (Rep.of ρ) n).ρ))
    (hfτ : fτ ≠ 0) :
    ∃ a : F, ∀ z : ℂ,
      multiplicityAction (firstFactorAction (commutingAction η hcomm)
        (positiveTensorPower (Rep.of ρ) n).ρ) τ a ≠ z • 1 := by
  let : NeZero (Nat.card L : ℂ) := ⟨by exact_mod_cast (Nat.card_pos (α := L)).ne'⟩
  obtain ⟨a, ha⟩ := hnontriv
  obtain ⟨T, hT, x, hx⟩ := exists_simple_nonzero ρ (η a - 1) (sub_ne_zero.mpr ha)
  let S := Subrepresentation.ofSubmodule' T
  let : S.toRepresentation.IsIrreducible := irreducible_of_simple_submodule ρ T
  let i := inclusion ρ S
  have hi : i ≠ 0 := by
    intro h
    have hz := congrArg (fun q : S.toRepresentation.IntertwiningMap ρ => q x) h
    apply hx
    change (η a - 1) (i x) = 0
    rw [hz]
    exact map_zero _
  have hα := hasCharacter_of_occurrence hρ i hi
  have hsource : ∃ b : F, multiplicityAction (commutingAction η hcomm) S.toRepresentation b ≠ 1 := by
    refine ⟨a, ?_⟩
    intro h
    have he := congrArg (fun q : Module.End ℂ (S.toRepresentation.IntertwiningMap ρ) =>
      q i x) h
    exact hx (sub_eq_zero.mpr he)
  have hpow := hasCharacter_positiveTensorPower hρ n
  have hct : ContainsAll Z (χ ^ (n + 1)) (positiveTensorPower (Rep.of ρ) n).ρ :=
    containsAll_positiveTensorPower hcomplete hα i hi n
  have hτ := hasCharacter_of_occurrence (hasCharacter_tprod hρ hpow) fτ hfτ
  obtain ⟨g, hg⟩ := fusion_occurrence hα hct hτ
  exact projectively_nontrivial_of_fusion (commutingAction η hcomm) g hg hsource

end

end AdditiveDichotomyRebuild.NativeFusionVisibility
