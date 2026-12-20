import Mathlib

/-! Irreducible finite-dimensional representations of an actual finite
class-two group with the same faithful central character are equivalent.
Neither unitarity, equality of dimensions, nor equality of full characters
is assumed. The cross-character inner product is computed directly. -/

namespace AdditiveDichotomyRebuild.NativeNormalPRestrictionCharacter

noncomputable section
open Representation
open scoped BigOperators commutatorElement MonoidAlgebra
set_option maxHeartbeats 1000000

variable {P V W : Type*} [Group P]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

/-- The character on the actual center is its scalar character times the
dimension, by the literal trace of a scalar linear map. -/
theorem character_center (τ : Representation ℂ P V)
    (χ : Subgroup.center P →* ℂˣ)
    (hτ : ∀ z : Subgroup.center P, τ z.val = (χ z : ℂ) • 1)
    (z : Subgroup.center P) :
    τ.character z.val = (χ z : ℂ) * Module.finrank ℂ V := by
  simp only [Representation.character, hτ z, map_smul, LinearMap.trace_one, smul_eq_mul]

omit [FiniteDimensional ℂ V] in
/-- A faithful central character forces the trace off the center to vanish
in actual class two, even without irreducibility or unitarity. -/
theorem character_eq_zero_of_not_mem_center (τ : Representation ℂ P V)
    (χ : Subgroup.center P →* ℂˣ) (hχ : Function.Injective χ)
    (hτ : ∀ z : Subgroup.center P, τ z.val = (χ z : ℂ) • 1)
    (hclass2 : ∀ a b : P, ⁅a,b⁆ ∈ Subgroup.center P)
    {a : P} (ha : a ∉ Subgroup.center P) : τ.character a = 0 := by
  classical
  obtain ⟨b,hb⟩ : ∃ b : P, b*a ≠ a*b := by
    simpa only [Subgroup.mem_center_iff, not_forall] using ha
  let z : Subgroup.center P := ⟨⁅b,a⁆,hclass2 b a⟩
  have hz : z ≠ 1 := by
    intro h
    apply hb
    exact commutatorElement_eq_one_iff_mul_comm.mp (congrArg Subtype.val h)
  have hc : (χ z : ℂ) ≠ 1 := by
    intro h
    apply hz
    apply hχ
    apply Units.ext
    simpa using h
  have hconj : τ (b*a*b⁻¹) = (χ z : ℂ) • τ a := by
    have he : b*a*b⁻¹ = z.val*a := by dsimp [z, commutatorElement_def]; group
    rw [he, map_mul, hτ z, smul_mul_assoc, one_mul]
  have he := τ.char_conj a b
  unfold Representation.character at he
  rw [hconj, map_smul] at he
  change (χ z : ℂ) * τ.character a = τ.character a at he
  exact (mul_eq_zero.mp (show ((χ z : ℂ) - 1) * τ.character a = 0 by
    linear_combination he)).resolve_left (sub_ne_zero.mpr hc)

/-- The unnormalized cross-character sum is a nonzero positive integer:
only central elements contribute, and their scalar factors cancel. -/
theorem sum_character_mul_character_inv [Fintype P]
    (τ : Representation ℂ P V) (σ : Representation ℂ P W)
    (χ : Subgroup.center P →* ℂˣ) (hχ : Function.Injective χ)
    (hτ : ∀ z : Subgroup.center P, τ z.val = (χ z : ℂ) • 1)
    (hσ : ∀ z : Subgroup.center P, σ z.val = (χ z : ℂ) • 1)
    (hclass2 : ∀ a b : P, ⁅a,b⁆ ∈ Subgroup.center P) :
    (∑ g : P, σ.character g * τ.character g⁻¹) =
      (Nat.card (Subgroup.center P) : ℂ) * Module.finrank ℂ W * Module.finrank ℂ V := by
  classical
  have hcentral (z : Subgroup.center P) :
      σ.character z.val * τ.character z.val⁻¹ =
        (Module.finrank ℂ W : ℂ) * Module.finrank ℂ V := by
    change σ.character z.val * τ.character (z⁻¹).val = _
    rw [character_center σ χ hσ z, character_center τ χ hτ z⁻¹]
    simp only [map_inv, Units.val_inv_eq_inv_val]
    calc
      _ = ((χ z : ℂ) * (χ z : ℂ)⁻¹) *
          ((Module.finrank ℂ W : ℂ) * Module.finrank ℂ V) := by ring
      _ = _ := by rw [mul_inv_cancel₀ (Units.ne_zero _), one_mul]
  have hsetcard : Nat.card (Subgroup.center P : Set P) = Nat.card (Subgroup.center P) := by
    exact Nat.card_congr
      { toFun := fun z => ⟨z.val,z.property⟩
        invFun := fun z => ⟨z.val,z.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Fintype.card_eq_nat_card, hsetcard, mul_assoc] using
    Finset.sum_congr_set (Subgroup.center P : Set P)
      (fun g => σ.character g * τ.character g⁻¹)
      (fun _ => (Module.finrank ℂ W : ℂ) * Module.finrank ℂ V)
      (fun g hg => hcentral ⟨g,hg⟩)
      (fun g hg => by rw [character_eq_zero_of_not_mem_center σ χ hχ hσ hclass2 hg,
        zero_mul])

/-- The faithful central character determines the irreducible representation
of the actual finite class-two group. -/
theorem equiv_of_faithful_central_character [Fintype P]
    (τ : Representation ℂ P V) (σ : Representation ℂ P W)
    [Representation.IsIrreducible τ] [Representation.IsIrreducible σ]
    (χ : Subgroup.center P →* ℂˣ) (hχ : Function.Injective χ)
    (hτ : ∀ z : Subgroup.center P, τ z.val = (χ z : ℂ) • 1)
    (hσ : ∀ z : Subgroup.center P, σ z.val = (χ z : ℂ) • 1)
    (hclass2 : ∀ a b : P, ⁅a,b⁆ ∈ Subgroup.center P) :
    Nonempty (Representation.Equiv τ σ) := by
  classical
  have : Nontrivial τ.asModule := IsSimpleModule.nontrivial (MonoidAlgebra ℂ P) τ.asModule
  have : Nontrivial V := τ.asModuleEquiv.symm.toEquiv.nontrivial
  have : Nontrivial σ.asModule := IsSimpleModule.nontrivial (MonoidAlgebra ℂ P) σ.asModule
  have : Nontrivial W := σ.asModuleEquiv.symm.toEquiv.nontrivial
  have hp : (Nat.card P : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.card_pos : 0 < Nat.card P).ne'
  have hz : (Nat.card (Subgroup.center P) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.card_pos : 0 < Nat.card (Subgroup.center P)).ne'
  have hv : (Module.finrank ℂ V : ℂ) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos : 0 < Module.finrank ℂ V).ne'
  have hw : (Module.finrank ℂ W : ℂ) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos : 0 < Module.finrank ℂ W).ne'
  let : Invertible (Nat.card P : ℂ) := invertibleOfNonzero hp
  by_contra hn
  have horth := Representation.char_orthonormal σ τ
  rw [ite_eq_right hn, sum_character_mul_character_inv τ σ χ hχ hτ hσ hclass2] at horth
  exact (mul_ne_zero (inv_ne_zero hp) (mul_ne_zero (mul_ne_zero hz hw) hv)) horth

end
end AdditiveDichotomyRebuild.NativeNormalPRestrictionCharacter
