import AdditiveDichotomyRebuild.NativeWeilFusionCapacityCenterless
import AdditiveDichotomyRebuild.CompleteMultiplicityTypes

/-! The common projective kernel on the actual gauge multiplicities
is central in the physical width group. -/
namespace AdditiveDichotomyRebuild.NativeDihedralSocleExtraction

open Representation NativeFusionVisibility NativeWeilFusionCapacity CompleteMultiplicityTypes
open scoped MonoidAlgebra

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {L P I H : Type} [Group L] [Finite L] [Group P]
variable [AddCommGroup H] [Module ℂ H]
variable {V : I → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]

/-- A family of types lists the simple constituents occurring on the
actual physical space. -/
def ListsConstituents (ρ : Representation ℂ L H) (τ : ∀ i, Representation ℂ L (V i)) : Prop :=
  ∀ {W : Type} [AddCommGroup W] [Module ℂ W]
    (σ : Representation ℂ L W) [σ.IsIrreducible]
    (f : σ.IntertwiningMap ρ), f ≠ 0 → ∃ i, Nonempty (Representation.Equiv σ (τ i))

/-- The actual projective action on a single gauge multiplicity. -/
def sectorProjection {ρ : Representation ℂ L H} (η : Representation ℂ P H)
    (hcomm : ∀ a l, Commute (η a) (ρ l)) {U : Type} [AddCommGroup U] [Module ℂ U]
    (τ : Representation ℂ L U) : P →* MultiplicityProjective (τ.IntertwiningMap ρ) :=
  projectivize (multiplicityAction (commutingAction η hcomm) τ)

theorem operator_eq_smul_of_projectivize_eq_one {U : Type}
    [AddCommGroup U] [Module ℂ U] (η : Representation ℂ P U) (w : P)
    (hw : projectivize η w = 1) : ∃ z : ℂ, η w = z • 1 := by
  by_contra! hs
  exact projectivize_ne_one η w hs hw

/-- The action of a projectively trivial element on every simple
multiplicity commutes with the entire physical action. Faithfulness
then places the element in the actual center of the width group. -/
theorem mem_center_of_sectorProjections_eq_one (ρ : Representation ℂ L H)
    (η : Representation ℂ P H) (hη : Function.Injective η)
    (hcomm : ∀ a l, Commute (η a) (ρ l)) (τ : ∀ i, Representation ℂ L (V i))
    (hτ : ListsConstituents ρ τ) (w : P)
    (hw : ∀ i, sectorProjection η hcomm (τ i) w = 1) :
    w ∈ Subgroup.center P := by
  let : NeZero (Nat.card L : ℂ) := ⟨by exact_mod_cast (Nat.card_pos (α := L)).ne'⟩
  apply Subgroup.mem_center_iff.mpr
  intro y
  apply hη
  rw [map_mul, map_mul]
  apply sub_eq_zero.mp
  by_contra hp
  let A := η y * η w - η w * η y
  obtain ⟨T, hT, x, hx⟩ := exists_simple_nonzero ρ A hp
  let S := Subrepresentation.ofSubmodule' T
  let : S.toRepresentation.IsIrreducible := irreducible_of_simple_submodule ρ T
  let i := inclusion ρ S
  have hi : i ≠ 0 := by
    intro h
    have hz := congrArg (fun q : S.toRepresentation.IntertwiningMap ρ => q x) h
    apply hx
    change A (i x) = 0
    rw [hz]
    exact map_zero _
  obtain ⟨j, ⟨e⟩⟩ := hτ S.toRepresentation i hi
  let f := i.comp e.symm.toIntertwiningMap
  let v := e x
  have hf : f v = x.val := by
    change i (e.symm (e x)) = x.val
    rw [Representation.Equiv.symm_apply_apply]
    rfl
  let c := commutingAction η hcomm
  obtain ⟨z, hz⟩ := operator_eq_smul_of_projectivize_eq_one
    (multiplicityAction c (τ j)) w (hw j)
  have ht (p : (τ j).IntertwiningMap ρ) (u : V j) : η w (p u) = z • p u :=
    congrArg (fun q : Module.End ℂ ((τ j).IntertwiningMap ρ) => q p u) hz
  have he : η y (η w (f v)) = η w (η y (f v)) := by
    calc
      _ = z • η y (f v) := by rw [ht f v, map_smul]
      _ = _ := (ht ((c y).comp f) v).symm
  apply hx
  change η y (η w x.val) - η w (η y x.val) = 0
  rw [← hf, he, sub_self]

end

end AdditiveDichotomyRebuild.NativeDihedralSocleExtraction
