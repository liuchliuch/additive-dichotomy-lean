import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimpleDegree
import Mathlib.GroupTheory.Index

/-! An invariant subspace of an irreducible representation at index at
most two spans the whole representation or one of two equal translates. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open Representation Module
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

private def translateSubmodule (ρ : Representation ℂ G V) (g : G)
    (S : Submodule ℂ V) : Submodule ℂ V := S.map (ρ g)

private theorem translate_apply_mul (ρ : Representation ℂ G V)
    (g h : G) (S : Submodule ℂ V) :
    translateSubmodule ρ (g*h) S = translateSubmodule ρ g (translateSubmodule ρ h S) := by
  change S.map (ρ (g*h)) = (S.map (ρ h)).map (ρ g)
  rw [ρ.map_mul]
  exact Submodule.map_comp (ρ h) (ρ g) S

private theorem translate_id (ρ : Representation ℂ G V) (S : Submodule ℂ V) :
    translateSubmodule ρ 1 S = S := by
  simp [translateSubmodule,Module.End.one_eq_id]

private theorem translate_injective_map (ρ : Representation ℂ G V) (g : G) :
    Function.Injective (ρ g) := by
  intro x y h
  have he := LinearMap.congr_fun (ρ.map_mul g⁻¹ g) x
  have hf := LinearMap.congr_fun (ρ.map_mul g⁻¹ g) y
  rw [inv_mul_cancel,map_one,Module.End.one_eq_id,LinearMap.id_apply,Module.End.mul_apply,h] at he
  rw [inv_mul_cancel,map_one,Module.End.one_eq_id,LinearMap.id_apply,Module.End.mul_apply] at hf
  exact he.trans hf.symm

private theorem translate_subgroup_invariant (ρ : Representation ℂ G V)
    (H : Subgroup G) (S : Submodule ℂ V)
    (hS : ∀ h ∈ H, ∀ x ∈ S, ρ h x ∈ S) {g : G} (hg : g ∈ H) :
    translateSubmodule ρ g S = S := by
  apply le_antisymm
  · rintro y ⟨x,hx,rfl⟩
    exact hS g hg x hx
  · intro x hx
    refine ⟨ρ g⁻¹ x,hS g⁻¹ (H.inv_mem hg) x hx,?_⟩
    show (ρ g * ρ g⁻¹) x = x
    rw [←map_mul,mul_inv_cancel,map_one,Module.End.one_eq_id,LinearMap.id_apply]

/-- Multiplicity of the actual invariant span at index dividing two.
In particular, the conclusion applies to a single point orbit for the
type-preserving subgroup of the original action. -/
theorem finrank_eq_one_or_two_mul_invariant_at_index_two
    (ρ : Representation ℂ G V) [IsIrreducible ρ]
    (H : Subgroup G) [H.Normal] (hI : H.index ∣ 2)
    (S : Submodule ℂ V) (hne : S ≠ ⊥)
    (hS : ∀ h ∈ H, ∀ x ∈ S, ρ h x ∈ S) :
    finrank ℂ V = finrank ℂ S ∨ finrank ℂ V = 2 * finrank ℂ S := by
  classical
  by_cases htop : S = ⊤
  · left
    rw [htop,finrank_top]
  obtain ⟨t,ht⟩ := Subgroup.index_dvd_two_iff.mp hI
  have hnot : t ∉ H := by
    intro he
    have hall (g : G) : g ∈ H := (ht g).elim
      (fun h => by simpa using H.mul_mem h (H.inv_mem he)) id
    let T : Subrepresentation ρ := ⟨S,fun g x hx => hS g (hall g) x hx⟩
    have ht' : T ≠ ⊥ := fun h => hne (congrArg Subrepresentation.toSubmodule h)
    exact htop (congrArg Subrepresentation.toSubmodule ((eq_bot_or_eq_top T).resolve_left ht'))
  have htt : t*t ∈ H := (ht t).resolve_right hnot
  let T := translateSubmodule ρ t S
  have hts : translateSubmodule ρ t T = S := by
    dsimp only [T]
    rw [←translate_apply_mul]
    exact translate_subgroup_invariant ρ H S hS htt
  have hT : ∀ h ∈ H, ∀ x ∈ T, ρ h x ∈ T := by
    rintro g hg _ ⟨x,hx,rfl⟩
    have hconj : t⁻¹*g*t ∈ H := by
      simpa only [inv_inv] using (inferInstance : H.Normal).conj_mem g hg t⁻¹
    refine ⟨ρ (t⁻¹*g*t) x,hS _ hconj x hx,?_⟩
    change (ρ t * ρ (t⁻¹*g*t)) x = (ρ g * ρ t) x
    rw [←map_mul,←map_mul]
    congr 2
    group
  have hUnion (g : G) : translateSubmodule ρ g (S ⊔ T) = S ⊔ T := by
    rcases ht g with hg | hg
    · have he : g = (g*t)*t⁻¹ := by group
      have hi : translateSubmodule ρ t⁻¹ S = T := by
        rw [←hts,←translate_apply_mul,inv_mul_cancel,translate_id]
      have hj : translateSubmodule ρ t⁻¹ T = S := by
        dsimp only [T]
        rw [←translate_apply_mul,inv_mul_cancel,translate_id]
      have hU : translateSubmodule ρ t⁻¹ (S⊔T) = S⊔T := by
        simp only [translateSubmodule,Submodule.map_sup] at hi hj ⊢
        rw [hi,hj,sup_comm]
      rw [he,translate_apply_mul,hU]
      have h₁ := translate_subgroup_invariant ρ H S hS hg
      have h₂ := translate_subgroup_invariant ρ H T hT hg
      simp only [translateSubmodule,Submodule.map_sup] at h₁ h₂ ⊢
      rw [h₁,h₂]
    · have h₁ := translate_subgroup_invariant ρ H S hS hg
      have h₂ := translate_subgroup_invariant ρ H T hT hg
      simp only [translateSubmodule,Submodule.map_sup] at h₁ h₂ ⊢
      rw [h₁,h₂]
  have hInter (g : G) : translateSubmodule ρ g (S ⊓ T) = S ⊓ T := by
    rcases ht g with hg | hg
    · have he : g = (g*t)*t⁻¹ := by group
      have hi : translateSubmodule ρ t⁻¹ S = T := by
        rw [←hts,←translate_apply_mul,inv_mul_cancel,translate_id]
      have hj : translateSubmodule ρ t⁻¹ T = S := by
        dsimp only [T]
        rw [←translate_apply_mul,inv_mul_cancel,translate_id]
      have hU : translateSubmodule ρ t⁻¹ (S⊓T) = S⊓T := by
        simp only [translateSubmodule,Submodule.map_inf _ (translate_injective_map ρ _)] at hi hj ⊢
        rw [hi,hj,inf_comm]
      rw [he,translate_apply_mul,hU]
      have h₁ := translate_subgroup_invariant ρ H S hS hg
      have h₂ := translate_subgroup_invariant ρ H T hT hg
      simp only [translateSubmodule,Submodule.map_inf _ (translate_injective_map ρ _)] at h₁ h₂ ⊢
      rw [h₁,h₂]
    · have h₁ := translate_subgroup_invariant ρ H S hS hg
      have h₂ := translate_subgroup_invariant ρ H T hT hg
      simp only [translateSubmodule,Submodule.map_inf _ (translate_injective_map ρ _)] at h₁ h₂ ⊢
      rw [h₁,h₂]
  let U : Subrepresentation ρ := ⟨S ⊔ T,fun g x hx => by
    rw [←hUnion g]
    exact ⟨x,hx,rfl⟩⟩
  let I : Subrepresentation ρ := ⟨S ⊓ T,fun g x hx => by
    rw [←hInter g]
    exact ⟨x,hx,rfl⟩⟩
  have hUb : U ≠ ⊥ := by
    intro h
    have he := congrArg Subrepresentation.toSubmodule h
    change S ⊔ T = ⊥ at he
    exact hne (le_bot_iff.mp (he ▸ le_sup_left))
  have hIt : I ≠ ⊤ := by
    intro h
    have he := congrArg Subrepresentation.toSubmodule h
    change S ⊓ T = ⊤ at he
    exact htop (eq_top_iff.mpr (he ▸ inf_le_left))
  have hU : S ⊔ T = ⊤ :=
    congrArg Subrepresentation.toSubmodule ((eq_bot_or_eq_top U).resolve_left hUb)
  have hI' : S ⊓ T = ⊥ :=
    congrArg Subrepresentation.toSubmodule ((eq_bot_or_eq_top I).resolve_right hIt)
  have hdim : finrank ℂ T = finrank ℂ S :=
    (Submodule.equivMapOfInjective (ρ t) (translate_injective_map ρ t) S).finrank_eq.symm
  have h := Submodule.finrank_sup_add_finrank_inf_eq S T
  rw [hU,hI',finrank_top,finrank_bot,add_zero,hdim] at h
  exact Or.inr (by omega)

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
