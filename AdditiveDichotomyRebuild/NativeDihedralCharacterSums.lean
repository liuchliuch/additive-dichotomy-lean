import AdditiveDichotomyRebuild.NativeDihedralPhysicalCharacter
import Mathlib.GroupTheory.Perm.Cycle.Type

/-! The original binary lift's character average over the six literal
permutations, with the scalar fibres eliminated by an actual bijection. -/
namespace AdditiveDichotomyRebuild.NativeDihedralSocleExtraction

open GateSemantics FiniteCharacterAsymptotics FiniteCharacterMultiplicity
open Representation
open scoped BigOperators

noncomputable section

set_option backward.isDefEq.respectTransparency false

private theorem average_through_surjection {A B : Type} [Group A] [Group B]
    [Fintype A] [Fintype B] (q : A →* B) (hq : Function.Surjective q) (w : B → ℂ) :
    (Fintype.card A : ℂ)⁻¹ * ∑ a : A, w (q a) =
      (Fintype.card B : ℂ)⁻¹ * ∑ b : B, w b := by
  classical
  let s (b : B) := (hq b).choose
  have hs (b : B) : q (s b) = b := (hq b).choose_spec
  let e : A ≃ B × q.ker :=
    { toFun := fun a => (q a, ⟨(s (q a))⁻¹ * a, by simp [MonoidHom.mem_ker, hs]⟩)
      invFun := fun b => s b.1 * b.2.val
      left_inv := fun a => by simp
      right_inv := by
        rintro ⟨b, a⟩
        have hb : q (s b * a.val) = b := by
          rw [q.map_mul, hs, MonoidHom.mem_ker.mp a.property, mul_one]
        apply Prod.ext
        · exact hb
        · apply Subtype.ext
          change (s (q (s b * a.val)))⁻¹ * (s b * a.val) = a.val
          rw [hb, inv_mul_cancel_left] }
  have hB : (Fintype.card B : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  have hQ : (Fintype.card q.ker : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  have he : Fintype.card A = Fintype.card B * Fintype.card q.ker :=
    (Fintype.card_congr e).trans (Fintype.card_prod _ _)
  have hsum : (∑ a : A, w (q a)) = ∑ x : B × q.ker, w x.1 :=
    Fintype.sum_equiv e _ _ (fun _ => rfl)
  rw [he, hsum, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  push_cast
  field_simp

abbrev D3Perm := Equiv.Perm (Fin 3)

private theorem perm_sq_or_cube : ∀ p : D3Perm, p ^ 2 = 1 ∨ p ^ 3 = 1 := by decide

private theorem perm_cycle_count :
    ((Finset.univ : Finset D3Perm).filter (fun p => p ≠ 1 ∧ p ^ 3 = 1)).card = 2 := by decide

variable {L : Subgroup U2} [Fintype L]

/-- The actual character of the physical space, transported to the
projective permutation group at an even nonzero width. -/
theorem physical_character_of_dihedral_projective
    (e : projectiveImage L ≃* D3Perm) (hdet : ∀ a : L, (matrix a.val).det = 1)
    {n : ℕ} (hn : 0 < n) (he : Even n) (a : L) :
    let p := e ((projectiveMap L).rangeRestrict a)
    (physicalRepresentation L n).character a =
      if p = 1 then (2 : ℂ) ^ n else if p ^ 3 = 1 then 1 else 0 := by
  let p := e ((projectiveMap L).rangeRestrict a)
  change _ = if p = 1 then _ else if p ^ 3 = 1 then _ else _
  have hor (i : ℕ) : p ^ i = 1 ↔ (projectiveMap L a) ^ i = 1 := by
    change (e ((projectiveMap L).rangeRestrict a)) ^ i = 1 ↔ _
    rw [← map_pow, map_eq_one_iff _ e.injective]
    exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext (by
      simpa only [Subgroup.coe_pow, Subgroup.coe_one, MonoidHom.coe_rangeRestrict] using h)⟩
  have heq : p = 1 ↔ projectiveMap L a = 1 := by simpa using hor 1
  by_cases h1 : p = 1
  · rw [ite_eq_left h1]
    exact physical_character_of_scalar hdet a he (heq.mp h1)
  · rw [ite_eq_right h1]
    have hpr : projectiveMap L a ≠ 1 := fun h => h1 (heq.mpr h)
    by_cases h3 : p ^ 3 = 1
    · rw [ite_eq_left h3]
      exact physical_character_of_projective_three hdet a he hpr ((hor 3).mp h3)
    · rw [ite_eq_right h3]
      exact physical_character_of_projective_two hdet a hn hpr
        ((hor 2).mp ((perm_sq_or_cube p).resolve_right h3))

/-- The actual multiplicity degree follows from its ordinary dihedral
character's value at the two nontrivial rotations. -/
theorem dihedral_multiplicity_formula
    {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (σ : Representation ℂ D3Perm V) (e : projectiveImage L ≃* D3Perm)
    (hdet : ∀ a : L, (matrix a.val).det = 1)
    {n : ℕ} (hn : 0 < n) (he : Even n) (c : ℂ)
    (hc : ∀ p : D3Perm, p ≠ 1 → p ^ 3 = 1 → σ.character p⁻¹ = c) :
    let q := e.toMonoidHom.comp (projectiveMap L).rangeRestrict
    (Module.finrank ℂ (multiplicitySpace
      (show Representation ℂ L V from σ.comp q) n) : ℂ) =
      ((Module.finrank ℂ V : ℂ) * (2 : ℂ) ^ n + 2 * c) / 6 := by
  classical
  let q := e.toMonoidHom.comp (projectiveMap L).rangeRestrict
  let τ : Representation ℂ L V := σ.comp q
  let w (p : D3Perm) := σ.character p⁻¹ *
    (if p = 1 then (2 : ℂ) ^ n else if p ^ 3 = 1 then 1 else 0)
  change (Module.finrank ℂ (multiplicitySpace τ n) : ℂ) = _
  rw [← inverseCharacterAverage_eq_multiplicity]
  unfold inverseCharacterAverage
  have hsum : (∑ a : L, τ.character a⁻¹ * Matrix.trace (matrix a.val) ^ n) =
      ∑ a : L, w (q a) := by
    apply Finset.sum_congr rfl
    intro a _
    rw [← physicalRepresentation_character, physical_character_of_dihedral_projective e hdet hn he a]
    change σ.character (q a⁻¹) * _ = σ.character (q a)⁻¹ * _
    rw [map_inv]
    rfl
  rw [hsum, average_through_surjection q
    (e.surjective.comp (projectiveMap L).rangeRestrict_surjective) w]
  have hcard : Fintype.card D3Perm = 6 := by decide
  rw [hcard]
  have hterm (p : D3Perm) : w p =
      (if p = 1 then (Module.finrank ℂ V : ℂ) * (2 : ℂ) ^ n else 0) +
        (if p ≠ 1 ∧ p ^ 3 = 1 then c else 0) := by
    by_cases hp : p = 1
    · subst p
      simp [w, char_one]
    · by_cases hp' : p ^ 3 = 1 <;> simp [w, hp, hp', hc]
  simp_rw [hterm]
  have hcount : (∑ x : D3Perm, if x ≠ 1 ∧ x ^ 3 = 1 then c else 0) = 2 * c := by
    rw [← Finset.sum_filter, Finset.sum_const, perm_cycle_count]
    simp [nsmul_eq_mul]
  rw [Finset.sum_add_distrib, hcount]
  simp [div_eq_mul_inv, mul_comm]

end

end AdditiveDichotomyRebuild.NativeDihedralSocleExtraction
