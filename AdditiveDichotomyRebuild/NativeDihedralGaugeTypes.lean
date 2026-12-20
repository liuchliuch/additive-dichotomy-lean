import AdditiveDichotomyRebuild.NativeDihedralCharacterSums
import AdditiveDichotomyRebuild.NativeDihedralWidthSectorKernel
import TauCeti.RepresentationTheory.Symmetric.Standard

/-! The three ordinary dihedral gauge representations are the trivial,
sign, and standard representations of the literal permutation group. -/
namespace AdditiveDichotomyRebuild.NativeDihedralSocleExtraction

open Representation TauCeti
open scoped BigOperators

noncomputable section

set_option backward.isDefEq.respectTransparency false

abbrev dihedralTrivial := Representation.trivial ℂ D3Perm ℂ

/-- The literal sign action, cast from the integer sign. -/
def dihedralSign : Representation ℂ D3Perm ℂ :=
  (algebraMap ℂ (Module.End ℂ ℂ)).toMonoidHom.comp
    ((Int.castRingHom ℂ).toMonoidHom.comp ((Units.coeHom ℤ).comp Equiv.Perm.sign))

abbrev dihedralStandard := TauCeti.standardRepresentation ℂ (Fin 3)

/-- The ordered list of the three types used in the source: first
trivial, second sign, third standard. -/
def dihedralType : Fin 3 → Rep ℂ D3Perm :=
  Fin.cases (Rep.of dihedralTrivial)
    (Fin.cases (Rep.of dihedralSign) fun _ => Rep.of dihedralStandard)

instance dihedral_type_finite (i : Fin 3) : FiniteDimensional ℂ (dihedralType i).V := by
  fin_cases i
  · change FiniteDimensional ℂ ℂ
    infer_instance
  · change FiniteDimensional ℂ ℂ
    infer_instance
  · change FiniteDimensional ℂ (TauCeti.augmentationSubrepresentation ℂ D3Perm (Fin 3)).toSubmodule
    infer_instance

instance dihedral_type_irreducible (i : Fin 3) : (dihedralType i).ρ.IsIrreducible := by
  fin_cases i
  · exact isIrreducible_of_finrank_eq_one _ (Module.finrank_self ℂ)
  · exact isIrreducible_of_finrank_eq_one _ (Module.finrank_self ℂ)
  · exact TauCeti.isIrreducible_standardRepresentation (k := ℂ) (α := Fin 3) (by simp) (Or.inr (by norm_num))

@[simp]
theorem dihedralTrivial_character (p : D3Perm) : dihedralTrivial.character p = 1 := by
  change LinearMap.trace ℂ ℂ (LinearMap.id : Module.End ℂ ℂ) = _
  simp [LinearMap.trace_id]

@[simp]
theorem dihedralSign_character (p : D3Perm) :
    dihedralSign.character p = ((Equiv.Perm.sign p : ℤ) : ℂ) := by
  change LinearMap.trace ℂ ℂ
    (algebraMap ℂ (Module.End ℂ ℂ) ((Equiv.Perm.sign p : ℤ) : ℂ)) = _
  rw [Algebra.algebraMap_eq_smul_one, map_smul, Module.End.one_eq_id, LinearMap.trace_id]
  simp [Module.finrank_self]

theorem dihedralStandard_character (p : D3Perm) :
    dihedralStandard.character p =
      (Fintype.card {i : Fin 3 // p i = i} : ℂ) - 1 := by
  rw [TauCeti.char_standardRepresentation]
  have h : (Representation.ofMulAction ℂ D3Perm (Fin 3)).character p =
      (Fintype.card {i : Fin 3 // p i = i} : ℂ) := by
    classical
    rw [Representation.character,
      LinearMap.trace_eq_matrix_trace ℂ (MonoidAlgebra.basis (Fin 3) ℂ), Matrix.trace]
    simp [LinearMap.toMatrix_apply, MonoidAlgebra.basis, Finsupp.single_apply,
      Fintype.card_subtype, Equiv.Perm.smul_def]
  rw [h]

private theorem dihedral_regular_character_calc :
    ∀ p : D3Perm, (Equiv.Perm.sign p : ℤ) +
      2 * (Fintype.card {i : Fin 3 // p i = i} : ℤ) = (if p = 1 then 7 else 1) := by
  decide

theorem dihedral_regular_character_sum (p : D3Perm) :
    dihedralTrivial.character p + dihedralSign.character p +
      2 * dihedralStandard.character p = if p = 1 then 6 else 0 := by
  rw [dihedralTrivial_character, dihedralSign_character, dihedralStandard_character]
  have h := dihedral_regular_character_calc p
  by_cases hp : p = 1
  · rw [ite_eq_left hp] at h ⊢
    have h' : ((Equiv.Perm.sign p : ℤ) : ℂ) +
        2 * (Fintype.card {i : Fin 3 // p i = i} : ℂ) = 7 := by exact_mod_cast h
    linear_combination h'
  · rw [ite_eq_right hp] at h ⊢
    have h' : ((Equiv.Perm.sign p : ℤ) : ℂ) +
        2 * (Fintype.card {i : Fin 3 // p i = i} : ℂ) = 1 := by exact_mod_cast h
    linear_combination h'

/-- These actual three representations exhaust the irreducibles. The
weighted sum of their characters is the literal regular character. -/
theorem dihedral_type_complete {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (σ : Representation ℂ D3Perm V) [σ.IsIrreducible] :
    ∃ i : Fin 3, Nonempty (Representation.Equiv σ (dihedralType i).ρ) := by
  classical
  by_contra hn
  let : Invertible (Nat.card D3Perm : ℂ) := invertibleOfNonzero (by
    exact_mod_cast (Nat.card_pos (α := D3Perm)).ne')
  have hpair (i : Fin 3) : (∑ x : D3Perm, (dihedralType i).ρ.character x * σ.character x⁻¹) = 0 := by
    have hh := Representation.char_orthonormal (dihedralType i).ρ σ
    have hn' : ¬ Nonempty (Representation.Equiv σ (dihedralType i).ρ) :=
      fun h => hn ⟨i, h⟩
    rw [ite_eq_right hn'] at hh
    exact (mul_eq_zero.mp hh).resolve_left (inv_ne_zero (Invertible.ne_zero _))
  have h0 : (∑ x : D3Perm, dihedralTrivial.character x * σ.character x⁻¹) = 0 :=
    hpair 0
  have h1 : (∑ x : D3Perm, dihedralSign.character x * σ.character x⁻¹) = 0 :=
    hpair 1
  have h2 : (∑ x : D3Perm, dihedralStandard.character x * σ.character x⁻¹) = 0 :=
    hpair 2
  have hc : (6 : ℂ) * σ.character 1 = 0 := by
    calc
      _ = ∑ p : D3Perm, (if p = 1 then (6 : ℂ) else 0) * σ.character p⁻¹ := by
        simp [ite_mul]
      _ = ∑ p : D3Perm, (dihedralTrivial.character p + dihedralSign.character p +
          2 * dihedralStandard.character p) * σ.character p⁻¹ := by
        simp_rw [dihedral_regular_character_sum]
      _ = 0 := by
        simp only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum, h0, h1, h2,
          mul_zero, add_zero]
  have hd : 0 < Module.finrank ℂ V := Representation.IsIrreducible.finrank_pos (ρ := σ) inferInstance
  rw [Representation.char_one] at hc
  exact (mul_ne_zero (by norm_num) (by exact_mod_cast hd.ne')) hc

/-- The codimension-one ordinary standard carrier has dimension two. -/
theorem dihedralStandard_finrank :
    Module.finrank ℂ (TauCeti.augmentationSubrepresentation ℂ D3Perm (Fin 3)).toSubmodule = 2 := by
  rw [TauCeti.finrank_augmentationSubrepresentation]
  simp

private theorem nontriv_rotation_data :
    ∀ p : D3Perm, p ≠ 1 → p ^ 3 = 1 →
      (Equiv.Perm.sign p⁻¹ : ℤ) = 1 ∧
      Fintype.card {i : Fin 3 // p⁻¹ i = i} = 0 := by decide

/-- The second and third rows of the ordinary character table on
nontrivial rotations. -/
theorem dihedral_rotation_characters (p : D3Perm) (hp : p ≠ 1) (h3 : p ^ 3 = 1) :
    dihedralSign.character p⁻¹ = 1 ∧ dihedralStandard.character p⁻¹ = -1 := by
  obtain ⟨hs, hc⟩ := nontriv_rotation_data p hp h3
  rw [dihedralSign_character, dihedralStandard_character, hs, hc]
  norm_num

end

end AdditiveDichotomyRebuild.NativeDihedralSocleExtraction
