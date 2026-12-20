import Mathlib.Data.Complex.Basic
import Mathlib.GroupTheory.SpecificGroups.Alternating.KleinFour
import TauCeti.RepresentationTheory.Augmentation.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

/-! The literal deleted complex permutation representation of `A₄`, using
TauCeti's augmentation subrepresentation of the four-point action. -/
namespace AdditiveDichotomyRebuild.NativeUnaryAlternatingFourCharacter

open Module Representation
open scoped BigOperators

noncomputable section

abbrev A4 := alternatingGroup (Fin 4)
abbrev Full := MonoidAlgebra ℂ (Fin 4)

private abbrev augmentation := TauCeti.augmentationSubrepresentation ℂ A4 (Fin 4)

/-- The deleted space consists of the four coefficients with sum zero. -/
abbrev Deleted : Type := ↥augmentation.toSubmodule

/-- The actual permutation action on the sum-zero subrepresentation. -/
abbrev deletedRepresentation : Representation ℂ A4 Deleted := augmentation.toRepresentation

/-- The deleted representation has dimension three. -/
theorem finrank_deleted : finrank ℂ Deleted = 3 := by
  simpa only [TauCeti.finrank_augmentationSubrepresentation,Fintype.card_fin]

private theorem deleted_coefficient (g : A4) (v : Deleted) (i : Fin 4) :
    (deletedRepresentation g v).val.coeff i = v.val.coeff (g.val.symm i) := by
  change (Representation.ofMulAction ℂ A4 (Fin 4) g v.val).coeff i = _
  rw [Representation.coeff_ofMulAction] <;> rfl

/-- The number of fixed letters in the literal permutation. -/
def fixedCount (g : A4) : ℕ := (Finset.univ.filter fun i : Fin 4 => g.val i = i).card

private theorem character_permutation (g : A4) :
    (Representation.ofMulAction ℂ A4 (Fin 4)).character g = (fixedCount g : ℂ) := by
  classical
  have h : (Representation.ofMulAction ℂ A4 (Fin 4)).character g =
      (Fintype.card {i : Fin 4 // g.val i = i} : ℂ) := by
    rw [Representation.character,
      LinearMap.trace_eq_matrix_trace ℂ (MonoidAlgebra.basis (Fin 4) ℂ), Matrix.trace]
    simp [LinearMap.toMatrix_apply,MonoidAlgebra.basis,Finsupp.single_apply,
      Fintype.card_subtype,Subgroup.smul_def,Equiv.Perm.smul_def]
  simpa only [Fintype.card_subtype,fixedCount] using h

/-- Removing the constant line lowers the character by one. -/
theorem deleted_character_add_one (g : A4) :
    deletedRepresentation.character g + 1 = (fixedCount g : ℂ) := by
  rw [TauCeti.character_augmentationSubrepresentation, character_permutation, sub_add_cancel]

private theorem a4_fixed_count_cases : ∀ g : A4,
    g = 1 ∨ (g ≠ 1 ∧ g^2 = 1 ∧ fixedCount g = 0) ∨
      (g ≠ 1 ∧ g^3 = 1 ∧ fixedCount g = 1) := by decide

/-- The orders of elements of the actual alternating group on four letters. -/
theorem order_cases (g : A4) : orderOf g = 1 ∨ orderOf g = 2 ∨ orderOf g = 3 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rcases a4_fixed_count_cases g with h | ⟨hne,hpow,_⟩ | ⟨hne,hpow,_⟩
  · left
    simp [h]
  · exact Or.inr (Or.inl (orderOf_eq_prime hpow hne))
  · exact Or.inr (Or.inr (orderOf_eq_prime hpow hne))

/-- The actual deleted character takes the values `3`, `−1`, and `0` on
elements of orders one, two, and three respectively. -/
theorem deleted_character_by_order (g : A4) : deletedRepresentation.character g =
    if orderOf g = 1 then 3 else if orderOf g = 2 then -1 else 0 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rcases a4_fixed_count_cases g with h | ⟨hne,hpow,hfix⟩ | ⟨hne,hpow,hfix⟩
  · subst g
    simp [Representation.char_one,finrank_deleted]
  · have ho : orderOf g = 2 := orderOf_eq_prime hpow hne
    have ht : deletedRepresentation.character g + 1 = 0 := by
      simpa [hfix] using deleted_character_add_one g
    have hc : deletedRepresentation.character g = 0 - 1 := eq_sub_iff_add_eq.mpr ht
    simpa [ho] using hc
  · have ho : orderOf g = 3 := orderOf_eq_prime hpow hne
    have ht : deletedRepresentation.character g + 1 = 1 := by
      simpa [hfix] using deleted_character_add_one g
    have hc : deletedRepresentation.character g = 1 - 1 := eq_sub_iff_add_eq.mpr ht
    simpa [ho] using hc

/-- Every cyclic subgroup fixes a nonzero vector in the deleted module.
Projecting the indicator of a proper orbit onto the augmentation summand
constructs the fixed vector. -/
theorem exists_nonzero_fixed_of_cyclic (C : Subgroup A4) [IsCyclic C] :
    ∃ v : Deleted, v ≠ 0 ∧ ∀ g ∈ C, deletedRepresentation g v = v := by
  classical
  have hcard : Nat.card C ≤ 3 := by
    obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α := C)
    rw [← orderOf_eq_card_of_forall_mem_zpowers hg, ← Subgroup.orderOf_coe]
    rcases order_cases g.val with h | h | h <;> omega
  let S : Set (Fin 4) := {i | ∃ g : C, g.val.val 0 = i}
  let f : C → S := fun g => ⟨g.val.val 0,⟨g,rfl⟩⟩
  have hf : Function.Surjective f := by
    rintro ⟨i,⟨g,rfl⟩⟩
    exact ⟨g,rfl⟩
  have hS := (Nat.card_le_card_of_surjective f hf).trans hcard
  obtain ⟨j,hj⟩ : ∃ j : Fin 4, j ∉ S := by
    by_contra! hall
    have he : S = Set.univ := Set.eq_univ_of_forall hall
    rw [he,Nat.card_congr (Equiv.Set.univ (Fin 4)),Nat.card_fin] at hS
    omega
  have h0 : (0 : Fin 4) ∈ S := ⟨1,rfl⟩
  let indicator (i : Fin 4) : ℂ := if i ∈ S then 1 else 0
  let y : Full := MonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm indicator)
  have hy (i : Fin 4) : y.coeff i = indicator i :=
    congrFun (Finsupp.equivFunOnFinite.apply_symm_apply indicator) i
  have hunit : IsUnit (Fintype.card (Fin 4) : ℂ) := isUnit_iff_ne_zero.mpr (by norm_num)
  let e := TauCeti.ofMulActionEquivProdAugmentation ℂ A4 (Fin 4) hunit
  let v : Deleted := (e y).2
  let c := (MonoidAlgebra.basis (Fin 4) ℂ).sumCoords y * Ring.inverse (Fintype.card (Fin 4) : ℂ)
  have hval : v.val = y - c • TauCeti.permutationSum ℂ (Fin 4) :=
    TauCeti.coe_ofMulActionEquivProdAugmentation_apply_snd ℂ A4 (Fin 4) hunit y
  have hcoeff (i : Fin 4) : v.val.coeff i = indicator i - c := by
    rw [hval]
    simp [hy,TauCeti.coeff_permutationSum,Finsupp.sub_apply,Finsupp.smul_apply]
  have hv : v ≠ 0 := by
    intro he
    have hh := congrArg (fun u : Deleted => u.val.coeff 0 - u.val.coeff j) he
    change v.val.coeff 0 - v.val.coeff j = (0 : ℂ) - 0 at hh
    rw [hcoeff,hcoeff,show indicator 0 = 1 from if_pos h0,show indicator j = 0 from if_neg hj] at hh
    have hz : (1 : ℂ) - c - (0 - c) = 1 := by abel
    rw [hz,sub_zero] at hh
    exact one_ne_zero hh
  refine ⟨v,hv,fun g hg => ?_⟩
  let a : C := ⟨g,hg⟩
  have hm (i : Fin 4) : g.val.symm i ∈ S ↔ i ∈ S := by
    constructor
    · rintro ⟨b,hb⟩
      refine ⟨a*b,?_⟩
      change g.val (b.val.val 0) = i
      rw [hb,Equiv.apply_symm_apply]
    · rintro ⟨b,hb⟩
      refine ⟨a⁻¹*b,?_⟩
      change g.val.symm (b.val.val 0) = g.val.symm i
      rw [hb]
  apply Subtype.ext
  rw [← MonoidAlgebra.coeff_inj]
  ext i
  rw [deleted_coefficient,hcoeff,hcoeff]
  simp only [indicator,hm]

private theorem permutation_transitive_from_zero : ∀ i : Fin 4, ∃ g : A4, g.val 0 = i := by decide

/-- The full alternating group has no fixed vector on the deleted space. -/
theorem deleted_invariants_eq_bot : deletedRepresentation.invariants = ⊥ := by
  apply eq_bot_iff.mpr
  intro v hv
  have hconst (i : Fin 4) : v.val.coeff i = v.val.coeff 0 := by
    obtain ⟨g,hg⟩ := permutation_transitive_from_zero i
    have hh := congrArg (fun w : Deleted => w.val.coeff i) ((Representation.mem_invariants _ _).mp hv g)
    have hgi : g.val.symm i = 0 := by rw [← hg,Equiv.symm_apply_apply]
    rw [deleted_coefficient,hgi] at hh
    exact hh.symm
  have hs : (MonoidAlgebra.basis (Fin 4) ℂ).sumCoords v.val = 0 :=
    TauCeti.mem_augmentationSubrepresentation_iff.mp v.property
  have hsum : (∑ i : Fin 4, v.val.coeff i) = 0 := by simpa using hs
  have hp : (4 : ℂ) * v.val.coeff 0 = 0 := by
    simpa [hconst,nsmul_eq_mul] using hsum
  have hz : v.val.coeff 0 = 0 := (mul_eq_zero.mp hp).resolve_left (by norm_num)
  rw [Submodule.mem_bot]
  apply Subtype.ext
  rw [← MonoidAlgebra.coeff_inj]
  ext i
  simp [hconst,hz]

end
end AdditiveDichotomyRebuild.NativeUnaryAlternatingFourCharacter
