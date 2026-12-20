import Mathlib.GroupTheory.IsPerfect
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.RingTheory.Flat.Basic
import Mathlib.Basic.Complex.Basic

/-!
A constituent in a tensor product gives a linear injection between actual
multiplicity spaces. The injection respects the action on the first factor,
so perfectness excludes a scalar action on the larger multiplicity.
-/

namespace AdditiveDichotomyRebuild.NativeFusionVisibility

open Representation Representation.IntertwiningMap
open scoped TensorProduct

noncomputable section

variable {L F U V W H : Type*} [Group L] [Group F]
variable [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
variable [AddCommGroup W] [Module ℂ W] [AddCommGroup H] [Module ℂ H]
variable {α : Representation ℂ L V} {τ : Representation ℂ L U}
variable {ρ : Representation ℂ L H} {rest : Representation ℂ L W}

/-- Send a copy of the source constituent to the target multiplicity by
tensoring with the other factor and restricting to the target constituent. -/
def multiplicityEmbedding (g : τ.IntertwiningMap (α.tprod rest)) :
    α.IntertwiningMap ρ →ₗ[ℂ] τ.IntertwiningMap (ρ.tprod rest) where
  toFun f := (f.rTensor rest).comp g
  map_add' f h := by simp only [rTensor_add, add_comp]
  map_smul' z f := by simp only [rTensor_smul, smul_comp, RingHom.id_apply]

@[simp]
theorem multiplicityEmbedding_apply (g : τ.IntertwiningMap (α.tprod rest))
    (f : α.IntertwiningMap ρ) :
    multiplicityEmbedding g f = (f.rTensor rest).comp g := rfl

/-- Every nonzero intertwiner out of the simple constituent remains
injective after tensoring with the identity. -/
theorem multiplicityEmbedding_injective [α.IsIrreducible]
    (g : τ.IntertwiningMap (α.tprod rest)) (hg : g ≠ 0) :
    Function.Injective (multiplicityEmbedding (ρ := ρ) g) := by
  apply (LinearMap.ker_eq_bot).mp
  rw [Submodule.eq_bot_iff]
  intro f hf
  rw [LinearMap.mem_ker, multiplicityEmbedding_apply] at hf
  by_contra hne
  have hfinj := (IsIrreducible.injective_or_eq_zero f).resolve_right hne
  have hinj : Function.Injective (f.rTensor rest) := by
    change Function.Injective (f.toLinearMap.rTensor W)
    exact Module.Flat.rTensor_preserves_injective_linearMap _ hfinj
  apply hg
  apply IntertwiningMap.ext
  ext x
  apply hinj
  have hz := congrArg (fun q : τ.IntertwiningMap (ρ.tprod rest) => q x) hf
  simpa using hz

/-- A commuting representation gives endomorphisms in the commutant of
the original representation. -/
def commutingAction (η : Representation ℂ F H)
    (hcomm : ∀ a l, Commute (η a) (ρ l)) :
    F →* ρ.IntertwiningMap ρ where
  toFun a := ⟨η a, fun l => hcomm a l⟩
  map_one' := IntertwiningMap.ext (η.map_one)
  map_mul' a b := IntertwiningMap.ext (η.map_mul a b)

/-- The action on the first factor, leaving the second factor fixed. -/
def firstFactorAction (η : F →* ρ.IntertwiningMap ρ) (rest : Representation ℂ L W) :
    F →* (ρ.tprod rest).IntertwiningMap (ρ.tprod rest) where
  toFun a := (η a).rTensor rest
  map_one' := by rw [η.map_one]; exact rTensor_id
  map_mul' a b := by
    rw [η.map_mul]
    apply IntertwiningMap.ext
    exact TensorProduct.ext' fun x y => rfl

/-- The action that postcomposes a multiplicity intertwiner with a
commuting endomorphism. -/
def multiplicityAction {σ : Representation ℂ L V}
    (η : F →* σ.IntertwiningMap σ) (τ : Representation ℂ L U) :
    Representation ℂ F (τ.IntertwiningMap σ) where
  toFun a := IntertwiningMap.llcomp τ σ σ (η a)
  map_one' := by
    ext f x
    change (η 1) (f x) = f x
    rw [η.map_one]
    rfl
  map_mul' a b := by
    ext f x
    change (η (a * b)) (f x) = η a (η b (f x))
    rw [η.map_mul]
    rfl

@[simp]
theorem multiplicityAction_apply {σ : Representation ℂ L V}
    (η : F →* σ.IntertwiningMap σ) (τ : Representation ℂ L U)
    (a : F) (f : τ.IntertwiningMap σ) :
    multiplicityAction η τ a f = (η a).comp f := rfl

theorem multiplicityEmbedding_equivariant (η : F →* ρ.IntertwiningMap ρ)
    (g : τ.IntertwiningMap (α.tprod rest)) (a : F) (f : α.IntertwiningMap ρ) :
    multiplicityEmbedding g (multiplicityAction η α a f) =
      multiplicityAction (firstFactorAction η rest) τ a (multiplicityEmbedding g f) := by
  have ht : (((η a).comp f).rTensor rest) =
      ((η a).rTensor rest).comp (f.rTensor rest) := by
    apply IntertwiningMap.ext
    exact TensorProduct.ext' fun x y => rfl
  simp only [multiplicityEmbedding_apply, multiplicityAction_apply, ht]
  apply IntertwiningMap.ext
  rfl

open scoped IsMulCommutative in
/-- A representation of a perfect group by scalar endomorphisms is
trivial, since its actual image in the units is commutative. -/
theorem perfect_action_eq_one_of_scalar [Group.IsPerfect F]
    (η : Representation ℂ F H) (hs : ∀ a : F, ∃ z : ℂ, η a = z • 1) :
    ∀ a, η a = 1 := by
  let φ := η.toHomUnits
  let : Group.IsPerfect φ.range := Group.IsPerfect.range φ
  let : IsMulCommutative φ.range := IsMulCommutative.of_comm (by
    rintro ⟨_, a, rfl⟩ ⟨_, b, rfl⟩
    apply Subtype.ext
    apply Units.ext
    change η a * η b = η b * η a
    obtain ⟨z, hz⟩ := hs a
    obtain ⟨w, hw⟩ := hs b
    rw [hz, hw]
    ext x
    change z • (w • x) = w • (z • x)
    rw [smul_smul, smul_smul, mul_comm])
  intro a
  have ha : φ.rangeRestrict a = 1 := Subsingleton.elim _ _
  exact congrArg (fun b : φ.range => (b.val : Module.End ℂ H)) ha

/-- If the first factor is visible on a simple source constituent, it
acts projectively nontrivially on every target reached by fusion. -/
theorem projectively_nontrivial_of_fusion [Group.IsPerfect F] [α.IsIrreducible]
    (η : F →* ρ.IntertwiningMap ρ) (g : τ.IntertwiningMap (α.tprod rest)) (hg : g ≠ 0)
    (hsource : ∃ a : F, multiplicityAction η α a ≠ 1) :
    ∃ a : F, ∀ z : ℂ, multiplicityAction (firstFactorAction η rest) τ a ≠ z • 1 := by
  by_contra! hscalar
  obtain ⟨a, ha⟩ := hsource
  apply ha
  apply LinearMap.ext
  intro f
  apply multiplicityEmbedding_injective g hg
  rw [multiplicityEmbedding_equivariant]
  have ht := perfect_action_eq_one_of_scalar
    (multiplicityAction (firstFactorAction η rest) τ) hscalar a
  rw [ht]
  rfl

end

end AdditiveDichotomyRebuild.NativeFusionVisibility
