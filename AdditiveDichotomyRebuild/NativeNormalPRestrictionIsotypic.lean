import AdditiveDichotomyRebuild.NativeNormalPRestrictionCharacter
import AdditiveDichotomyRebuild.NativeNormalPRestrictionTensor
import AdditiveDichotomyRebuild.NativeFiniteFittingSymplectic

/-! Actual restrictions to normal p-subgroups are isotypic under the
faithful moment-two/three hypotheses.  A genuine simple constituent and
its tensor evaluation decomposition are selected internally. -/
namespace AdditiveDichotomyRebuild.NativeNormalPRestrictionIsotypic
open Representation CompleteMultiplicityTypes NativeFiniteIrreducibleTypes
open NativeNormalPRestrictionCharacter NativeNormalPRestrictionTensor
open NativeFiniteFittingScalars NativeFiniteFittingSymplectic
open scoped MonoidAlgebra TensorProduct commutatorElement
noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

section General
variable {P H : Type*} [Group P] [Fintype P]
  [AddCommGroup H] [Module ℂ H] [FiniteDimensional ℂ H]

omit [Fintype P] [FiniteDimensional ℂ H] in
/-- The actual scalar center action restricts to every invariant subspace. -/
theorem subrepresentation_center_scalar (σ : Representation ℂ P H)
    (χ : Subgroup.center P →* ℂˣ)
    (hs : ∀ z : Subgroup.center P, σ z.val = (χ z : ℂ) • 1)
    (S : Subrepresentation σ) (z : Subgroup.center P) :
    S.toRepresentation z.val = (χ z : ℂ) • 1 := by
  ext x
  change σ z.val x.val = (χ z : ℂ) • x.val
  rw [hs z]
  rfl

/-- A common faithful central character makes all actual simple
constituents equivalent, by the proved class-two character calculation. -/
theorem constituents_equiv_of_scalar_center (σ : Representation ℂ P H)
    (χ : Subgroup.center P →* ℂˣ) (hi : Function.Injective χ)
    (hs : ∀ z : Subgroup.center P, σ z.val = (χ z : ℂ) • 1)
    (hc : ∀ a b : P, ⁅a,b⁆ ∈ Subgroup.center P)
    (S T : Subrepresentation σ) (hS : IsIrreducible S.toRepresentation)
    (hT : IsIrreducible T.toRepresentation) :
    Nonempty (Representation.Equiv S.toRepresentation T.toRepresentation) := by
  have := hS
  have := hT
  exact equiv_of_faithful_central_character S.toRepresentation T.toRepresentation χ hi
    (subrepresentation_center_scalar σ χ hs S)
    (subrepresentation_center_scalar σ χ hs T) hc

omit [Fintype P] [FiniteDimensional ℂ H] in
/-- The conclusion is also Mathlib's intrinsic group-algebra isotypy. -/
theorem isIsotypic_of_constituents_equiv (σ : Representation ℂ P H)
    (he : ∀ S T : Subrepresentation σ, IsIrreducible S.toRepresentation →
      IsIrreducible T.toRepresentation →
      Nonempty (Representation.Equiv S.toRepresentation T.toRepresentation)) :
    IsIsotypic ℂ[P] σ.asModule := by
  intro T hT S hS
  let T' := Subrepresentation.ofSubmodule' T
  let S' := Subrepresentation.ofSubmodule' S
  obtain ⟨e⟩ := he S' T' (irreducible_of_simple_submodule σ S)
    (irreducible_of_simple_submodule σ T)
  exact ⟨(subrepresentationModuleEquiv σ S').symm.trans
    ((asModuleEquivOfRepresentationEquiv e).trans (subrepresentationModuleEquiv σ T'))⟩

omit [Fintype P] in
/-- The simple type and faithful tensor factor are chosen from actual
simple submodules; no choice of an irreducible restriction is an input. -/
theorem exists_faithful_tensor_decomposition
    (σ : Representation ℂ P H) [IsSemisimpleModule ℂ[P] σ.asModule] [Nontrivial H]
    (hf : Function.Injective σ)
    (he : ∀ S T : Subrepresentation σ, IsIrreducible S.toRepresentation →
      IsIrreducible T.toRepresentation →
      Nonempty (Representation.Equiv S.toRepresentation T.toRepresentation)) :
    ∃ S : Subrepresentation σ, IsIrreducible S.toRepresentation ∧
      Function.Injective S.toRepresentation ∧
      Nonempty (Representation.Equiv
        (S.toRepresentation.tprod (Representation.trivial ℂ P
          (IntertwiningMap S.toRepresentation σ))) σ) := by
  have : Nontrivial σ.asModule := σ.asModuleEquiv.symm.injective.nontrivial
  obtain ⟨T,hT⟩ := IsSemisimpleModule.exists_simple_submodule ℂ[P] σ.asModule
  have := hT
  let S := Subrepresentation.ofSubmodule' T
  have hS : IsIrreducible S.toRepresentation := irreducible_of_simple_submodule σ T
  have := hS
  let e := tensorEvaluationEquiv S.toRepresentation σ (fun Q hQ => he S Q hS hQ)
  exact ⟨S,hS,faithful_type_of_tensor_equiv S.toRepresentation σ hf e,⟨e⟩⟩

end General

section Source
variable {G ι : Type*} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]

/-- The restriction is the original coordinate action of the actual subgroup. -/
abbrev restriction (ρ : G →* Matrix.unitaryGroup ι ℂ) (P : Subgroup G) :
    Representation ℂ P (ι → ℂ) := MultiplicityBellForms.representation (ρ.comp P.subtype)

omit [Fintype G] in
theorem restriction_injective (ρ : G →* Matrix.unitaryGroup ι ℂ)
    (hf : Function.Injective ρ) (P : Subgroup G) : Function.Injective (restriction ρ P) := by
  intro a b h
  apply Subtype.ext
  apply hf
  apply Subtype.ext
  exact Matrix.toLin'.injective h

omit [Fintype G] in
private theorem restriction_scalar_of_matrix_scalar
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (P : Subgroup G) (χ : Subgroup.center P →* ℂ)
    (hs : ∀ z : Subgroup.center P, (ρ z.val.val).val = χ z • (1 : Matrix ι ι ℂ))
    (z : Subgroup.center P) :
    restriction ρ P z.val = (χ.toHomUnits z : ℂ) • 1 := by
  change Matrix.toLin' (ρ z.val.val).val = χ z • 1
  rw [hs z]
  simp [Module.End.one_eq_id]

/-- The center character for the actual restriction is derived internally
from the original moment-two representation and is faithful. -/
theorem moment_two_center_character
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hf : Function.Injective ρ)
    (hd : 2 ≤ Fintype.card ι)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2)
    (P : Subgroup G) [P.Normal] :
    ∃ χ : Subgroup.center P →* ℂˣ, Function.Injective χ ∧
      ∀ z : Subgroup.center P, restriction ρ P z.val = (χ z : ℂ) • 1 := by
  obtain ⟨χ,hi,hs,_,_⟩ := moment_two_normal_center ρ hf hd hm P
  refine ⟨χ.toHomUnits,?_,restriction_scalar_of_matrix_scalar ρ P χ hs⟩
  intro z w h
  exact hi (congrArg Units.val h)

theorem moment_three_center_character
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hf : Function.Injective ρ)
    (hd : 3 ≤ Fintype.card ι) (B : Matrix ι ι ℂ) (hBn : B ≠ 0)
    (hB : ∀ g, (ρ g).val * B * (ρ g).val.transpose = B)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3)
    (P : Subgroup G) [P.Normal] :
    ∃ χ : Subgroup.center P →* ℂˣ, Function.Injective χ ∧
      ∀ z : Subgroup.center P, restriction ρ P z.val = (χ z : ℂ) • 1 := by
  obtain ⟨χ,hi,hs,_,_⟩ := moment_three_normal_center ρ hf hd B hBn hB hm P
  refine ⟨χ.toHomUnits,?_,restriction_scalar_of_matrix_scalar ρ P χ hs⟩
  intro z w h
  exact hi (congrArg Units.val h)

theorem moment_two_constituents_equiv {p : ℕ} [Fact p.Prime]
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hf : Function.Injective ρ)
    (hd : 2 ≤ Fintype.card ι)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2)
    (P : Subgroup G) [P.Normal] (hP : IsPGroup p P)
    (S T : Subrepresentation (restriction ρ P))
    (hS : IsIrreducible S.toRepresentation) (hT : IsIrreducible T.toRepresentation) :
    Nonempty (Representation.Equiv S.toRepresentation T.toRepresentation) := by
  classical
  obtain ⟨χ,hi,hs⟩ := moment_two_center_character ρ hf hd hm P
  exact constituents_equiv_of_scalar_center (restriction ρ P) χ hi hs
    (moment_two_normal_p_class_two ρ hf hd hm P hP) S T hS hT

theorem moment_three_constituents_equiv {p : ℕ} [Fact p.Prime]
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hf : Function.Injective ρ)
    (hd : 3 ≤ Fintype.card ι) (B : Matrix ι ι ℂ) (hBn : B ≠ 0)
    (hB : ∀ g, (ρ g).val * B * (ρ g).val.transpose = B)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3)
    (P : Subgroup G) [P.Normal] (hP : IsPGroup p P)
    (S T : Subrepresentation (restriction ρ P))
    (hS : IsIrreducible S.toRepresentation) (hT : IsIrreducible T.toRepresentation) :
    Nonempty (Representation.Equiv S.toRepresentation T.toRepresentation) := by
  classical
  obtain ⟨χ,hi,hs⟩ := moment_three_center_character ρ hf hd B hBn hB hm P
  exact constituents_equiv_of_scalar_center (restriction ρ P) χ hi hs
    (moment_three_normal_p_class_two ρ hf hd B hBn hB hm P hP) S T hS hT

theorem moment_two_restriction_isotypic {p : ℕ} [Fact p.Prime]
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hf : Function.Injective ρ)
    (hd : 2 ≤ Fintype.card ι)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2)
    (P : Subgroup G) [P.Normal] (hP : IsPGroup p P) :
    IsIsotypic ℂ[P] (restriction ρ P).asModule := by
  classical
  exact isIsotypic_of_constituents_equiv (restriction ρ P)
    (moment_two_constituents_equiv ρ hf hd hm P hP)

theorem moment_three_restriction_isotypic {p : ℕ} [Fact p.Prime]
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hf : Function.Injective ρ)
    (hd : 3 ≤ Fintype.card ι) (B : Matrix ι ι ℂ) (hBn : B ≠ 0)
    (hB : ∀ g, (ρ g).val * B * (ρ g).val.transpose = B)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3)
    (P : Subgroup G) [P.Normal] (hP : IsPGroup p P) :
    IsIsotypic ℂ[P] (restriction ρ P).asModule := by
  classical
  exact isIsotypic_of_constituents_equiv (restriction ρ P)
    (moment_three_constituents_equiv ρ hf hd B hBn hB hm P hP)

/-- A genuine faithful simple P-type and its actual multiplicity tensor
are obtained from the source moment hypotheses. -/
theorem moment_two_exists_faithful_tensor {p : ℕ} [Fact p.Prime]
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hf : Function.Injective ρ)
    (hd : 2 ≤ Fintype.card ι)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2)
    (P : Subgroup G) [P.Normal] (hP : IsPGroup p P) :
    ∃ S : Subrepresentation (restriction ρ P), IsIrreducible S.toRepresentation ∧
      Function.Injective S.toRepresentation ∧
      Nonempty (Representation.Equiv (S.toRepresentation.tprod (Representation.trivial ℂ P
        (IntertwiningMap S.toRepresentation (restriction ρ P)))) (restriction ρ P)) := by
  classical
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have : NeZero (Nat.card P : ℂ) := ⟨by exact_mod_cast (Nat.card_pos (α := P)).ne'⟩
  exact exists_faithful_tensor_decomposition (restriction ρ P) (restriction_injective ρ hf P)
    (moment_two_constituents_equiv ρ hf hd hm P hP)

theorem moment_three_exists_faithful_tensor {p : ℕ} [Fact p.Prime]
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hf : Function.Injective ρ)
    (hd : 3 ≤ Fintype.card ι) (B : Matrix ι ι ℂ) (hBn : B ≠ 0)
    (hB : ∀ g, (ρ g).val * B * (ρ g).val.transpose = B)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3)
    (P : Subgroup G) [P.Normal] (hP : IsPGroup p P) :
    ∃ S : Subrepresentation (restriction ρ P), IsIrreducible S.toRepresentation ∧
      Function.Injective S.toRepresentation ∧
      Nonempty (Representation.Equiv (S.toRepresentation.tprod (Representation.trivial ℂ P
        (IntertwiningMap S.toRepresentation (restriction ρ P)))) (restriction ρ P)) := by
  classical
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have : NeZero (Nat.card P : ℂ) := ⟨by exact_mod_cast (Nat.card_pos (α := P)).ne'⟩
  exact exists_faithful_tensor_decomposition (restriction ρ P) (restriction_injective ρ hf P)
    (moment_three_constituents_equiv ρ hf hd B hBn hB hm P hP)

end Source
end
end AdditiveDichotomyRebuild.NativeNormalPRestrictionIsotypic
