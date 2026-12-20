import AdditiveDichotomyRebuild.NativeAlternatingDefiningDimension
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-! An injective defining action gives a faithful action of the central
quotient on the linear span of its defining operators. -/
namespace AdditiveDichotomyRebuild.NativePauliTransitiveCore

open Module

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {H K V : Type*} [Group H] [Field K] [AddCommGroup V] [Module K V]
variable (u : H →* (End K V)ˣ)

/-- The linear span of the actual image in the defining endomorphisms. -/
def definingGroupSpan : Submodule K (End K V) :=
  Submodule.span K (Set.range fun h : H => (u h).val)

theorem mem_definingGroupSpan (h : H) : (u h).val ∈ definingGroupSpan u :=
  Submodule.subset_span (Set.mem_range_self h)

private def ambientConjugation (g : H) : End K (End K V) where
  toFun T := (u g).val * T * (u g⁻¹).val
  map_add' _ _ := by simp [mul_add, add_mul]
  map_smul' _ _ := by simp [mul_smul_comm, smul_mul_assoc]

private theorem ambientConjugation_on_generator (g x : H) :
    ambientConjugation u g (u x).val = (u (g*x*g⁻¹)).val := by
  change (u g).val * (u x).val * (u g⁻¹).val = _
  simp only [map_mul, Units.val_mul]

private theorem ambientConjugation_mem (g : H) (T : End K V)
    (hT : T ∈ definingGroupSpan u) : ambientConjugation u g T ∈ definingGroupSpan u := by
  have hle : definingGroupSpan u ≤ (definingGroupSpan u).comap (ambientConjugation u g) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    change ambientConjugation u g (u x).val ∈ definingGroupSpan u
    rw [ambientConjugation_on_generator]
    exact mem_definingGroupSpan u _
  exact hle hT

/-- Actual conjugation on the represented operator span. -/
def definingGroupConjugation : H →* End K (definingGroupSpan u) where
  toFun g := (ambientConjugation u g).restrict (ambientConjugation_mem u g)
  map_one' := by
    apply LinearMap.ext
    intro T
    apply Subtype.ext
    change (u 1).val * T.val * (u ((1 : H)⁻¹)).val = T.val
    simp only [inv_one, map_one, Units.val_one, one_mul, mul_one]
  map_mul' g h := by
    apply LinearMap.ext
    intro T
    apply Subtype.ext
    change (u (g*h)).val * T.val * (u ((g*h)⁻¹)).val =
      (u g).val * ((u h).val * T.val * (u h⁻¹).val) * (u g⁻¹).val
    simp only [_root_.mul_inv_rev, map_mul, Units.val_mul, mul_assoc]

/-- Faithfulness of the defining action identifies the exact kernel of
conjugation as the center of the original group. -/
theorem definingGroupConjugation_ker (hu : Function.Injective u) :
    (definingGroupConjugation u).ker = Subgroup.center H := by
  ext g
  constructor
  · intro hg
    have hg₁ := MonoidHom.mem_ker.mp hg
    apply Subgroup.mem_center_iff.mpr
    intro x
    let X : definingGroupSpan u := ⟨(u x).val, mem_definingGroupSpan u x⟩
    have hx := congrArg (fun T : End K (definingGroupSpan u) => (T X).val) hg₁
    change ambientConjugation u g (u x).val = (u x).val at hx
    rw [ambientConjugation_on_generator] at hx
    have hconj : g*x*g⁻¹ = x := hu (Units.ext hx)
    exact (mul_inv_eq_iff_eq_mul.mp hconj).symm
  · intro hg
    have hz := Subgroup.mem_center_iff.mp hg
    have hle : definingGroupSpan u ≤ LinearMap.ker (ambientConjugation u g - 1) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨x,rfl⟩
      change (u x).val ∈ LinearMap.ker (ambientConjugation u g - 1)
      apply LinearMap.mem_ker.mpr
      change ambientConjugation u g (u x).val - (u x).val = 0
      apply sub_eq_zero.mpr
      rw [ambientConjugation_on_generator, ← hz x, mul_assoc, mul_inv_cancel, mul_one]
    apply MonoidHom.mem_ker.mpr
    apply LinearMap.ext
    intro T
    apply Subtype.ext
    change ambientConjugation u g T.val = T.val
    simpa only [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero]
      using hle T.property

/-- Faithful conjugation representation of the exact central quotient. -/
def definingGroupCentralQuotientAction (hu : Function.Injective u) :
    (H ⧸ Subgroup.center H) →* End K (definingGroupSpan u) :=
  QuotientGroup.lift (Subgroup.center H) (definingGroupConjugation u)
    (le_of_eq (definingGroupConjugation_ker u hu).symm)

theorem definingGroupCentralQuotientAction_injective (hu : Function.Injective u) :
    Function.Injective (definingGroupCentralQuotientAction u hu) := by
  intro a b
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center H) a
  obtain ⟨h,rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center H) b
  intro hab
  change definingGroupConjugation u g = definingGroupConjugation u h at hab
  change (g : H ⧸ Subgroup.center H) = h
  apply QuotientGroup.eq.mpr
  rw [← definingGroupConjugation_ker u hu, MonoidHom.mem_ker]
  rw [map_mul, ← hab, ← map_mul, inv_mul_cancel, map_one]

theorem definingGroupSpan_finrank_le [FiniteDimensional K V] :
    finrank K (definingGroupSpan u) ≤ (finrank K V)^2 := by
  calc
    _ ≤ finrank K (End K V) := Submodule.finrank_le _
    _ = (finrank K V)^2 := by
      change finrank K (V →ₗ[K] V) = _
      rw [Module.finrank_linearMap, pow_two]

/-- A central quotient of a faithful defining group of degree at most
`248` cannot contain the specified alternating wire subgroup. -/
theorem no_big_alternating_in_small_central_quotient {H : Type} [Group H]
    (a : alternatingGroup (Fin (2^19)) →* (H ⧸ Subgroup.center H))
    (ha : Function.Injective a) {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (u : H →* (End K V)ˣ) (hu : Function.Injective u)
    (hd : finrank K V ≤ 248) : False :=
  no_big_alternating_in_small_defining_degree a ha
    (definingGroupCentralQuotientAction u hu) (definingGroupCentralQuotientAction_injective u hu)
    ((definingGroupSpan_finrank_le u).trans (Nat.pow_le_pow_left hd 2))

end
end AdditiveDichotomyRebuild.NativePauliTransitiveCore
